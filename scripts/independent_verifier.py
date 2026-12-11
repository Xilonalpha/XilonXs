#!/usr/bin/env python3
"""
XILONAI Independent External Verifier (Python 3.11)
Completely separate implementation from TypeScript for differential cross-verification:
1. verify_sat: checks strict consistency, uniqueness, completeness, and clause satisfaction.
2. verify_rup: checks Reverse Unit Propagation (RUP) steps + optional 'd' deletions.
3. verify_farkas: checks exact rational Q primal witness or Farkas dual certificate via fractions.Fraction.
"""

import json
import sys
from fractions import Fraction
from typing import Dict, List, Set, Tuple


def parse_dimacs(text: str) -> Tuple[int, List[List[int]]]:
    declared_vars = 0
    max_var = 0
    clauses: List[List[int]] = []
    cur: List[int] = []
    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("p"):
            parts = line.split()
            if len(parts) >= 4 and parts[1] == "cnf":
                declared_vars = max(0, int(parts[2]))
            continue
        for tok in line.split():
            lit = int(tok)
            if lit == 0:
                clauses.append(cur)
                cur = []
            else:
                max_var = max(max_var, abs(lit))
                cur.append(lit)
    if cur:
        clauses.append(cur)
    return max(declared_vars, max_var), clauses


def verify_sat(num_vars: int, clauses: List[List[int]], model: List[int]) -> Dict:
    assignment: Dict[int, bool] = {}
    for lit in model:
        if not isinstance(lit, int) or isinstance(lit, bool) or lit == 0:
            return {"valid": False, "reason": f"Invalid literal {lit}"}
        v = abs(lit)
        if v > num_vars:
            return {"valid": False, "reason": f"Variable x_{v} > num_vars ({num_vars})"}
        val = lit > 0
        if v in assignment:
            if assignment[v] != val:
                return {"valid": False, "reason": f"Contradictory literal for x_{v}"}
            return {"valid": False, "reason": f"Duplicate variable x_{v}"}
        assignment[v] = val

    for v in range(1, num_vars + 1):
        if v not in assignment:
            return {"valid": False, "reason": f"Incomplete model: missing x_{v}"}

    for idx, cl in enumerate(clauses):
        if len(cl) == 0:
            return {"valid": False, "reason": f"Empty clause at #{idx + 1}"}
        if not any(assignment[abs(l)] == (l > 0) for l in cl):
            return {"valid": False, "reason": f"Clause #{idx + 1} unsatisfied"}

    return {"valid": True, "reason": "Python independent SAT verifier: VALID"}


def normalize_clause(cl: List[int]) -> Tuple[bool, List[int]]:
    seen: Set[int] = set()
    for l in cl:
        if -l in seen:
            return True, []
        seen.add(l)
    return False, list(seen)


def is_rup(clauses: List[List[int]], candidate: List[int]) -> bool:
    taut, norm_cand = normalize_clause(candidate)
    if taut:
        return True
    val: Dict[int, bool] = {}
    for l in norm_cand:
        v = abs(l)
        b = l < 0  # negate candidate literal
        if v in val:
            if val[v] != b:
                return True
        else:
            val[v] = b

    changed = True
    while changed:
        changed = False
        for cl in clauses:
            if len(cl) == 0:
                return True
            sat = False
            unassigned = 0
            unassigned_count = 0
            for l in cl:
                v = abs(l)
                if v in val:
                    if val[v] == (l > 0):
                        sat = True
                        break
                else:
                    unassigned = l
                    unassigned_count += 1
            if sat:
                continue
            if unassigned_count == 0:
                return True
            if unassigned_count == 1:
                v = abs(unassigned)
                b = unassigned > 0
                if v in val:
                    if val[v] != b:
                        return True
                else:
                    val[v] = b
                    changed = True
    return False


def is_rat(clauses: List[List[int]], candidate: List[int]) -> bool:
    taut, norm_cand = normalize_clause(candidate)
    if taut:
        return True
    if not norm_cand:
        return False
    pivot = candidate[0]
    for d in clauses:
        if -pivot not in d:
            continue
        resolvent = list(norm_cand) + [l for l in d if l != -pivot]
        if not is_rup(clauses, resolvent):
            return False
    return True


def verify_drat(clauses: List[List[int]], drat_text: str) -> Dict:
    active: List[List[int]] = []
    for cl in clauses:
        taut, norm = normalize_clause(cl)
        if not taut:
            active.append(norm)

    steps = 0
    rup_cnt = 0
    rat_cnt = 0
    del_cnt = 0
    for raw in drat_text.splitlines():
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("d "):
            toks = line[2:].strip().split()
            if not toks or toks[-1] != "0":
                return {"verified": False, "reason": "Invalid deletion line"}
            del_set = {int(t) for t in toks[:-1]}
            for i, c in enumerate(active):
                if set(c) == del_set and len(c) == len(del_set):
                    active.pop(i)
                    break
            del_cnt += 1
            continue

        toks = line[2:].strip().split() if line.startswith("a ") else line.split()
        if not toks or toks[-1] != "0":
            return {"verified": False, "reason": "DRAT line missing 0 terminator"}
        cl = [int(t) for t in toks[:-1]]
        steps += 1
        if is_rup(active, cl):
            rup_cnt += 1
        elif is_rat(active, cl):
            rat_cnt += 1
        else:
            return {"verified": False, "reason": f"Step {steps} failed both RUP and RAT"}
        if len(cl) == 0:
            return {
                "verified": True,
                "rupSteps": rup_cnt,
                "ratSteps": rat_cnt,
                "delSteps": del_cnt,
                "reason": f"Python independent DRAT verifier: VALID ({rup_cnt} RUP, {rat_cnt} RAT, {del_cnt} del)",
            }
        taut, norm = normalize_clause(cl)
        if not taut:
            active.append(norm)

    return {"verified": False, "reason": "DRAT proof ended without empty clause"}


def verify_lrat(clauses: List[List[int]], lrat_text: str) -> Dict:
    clause_map: Dict[int, List[int]] = {}
    for idx, cl in enumerate(clauses):
        taut, norm = normalize_clause(cl)
        clause_map[idx + 1] = cl if taut else norm

    def check_rup_hints(cand: List[int], hints: List[int]) -> bool:
        taut, norm = normalize_clause(cand)
        if taut:
            return True
        val: Dict[int, bool] = {}
        for l in norm:
            v = abs(l)
            b = l < 0
            if v in val:
                if val[v] != b:
                    return True
            else:
                val[v] = b
        for hid in hints:
            cl = clause_map.get(hid)
            if cl is None:
                return False
            sat = False
            unassigned = 0
            ucnt = 0
            for l in cl:
                v = abs(l)
                if v in val:
                    if val[v] == (l > 0):
                        sat = True
                        break
                else:
                    unassigned = l
                    ucnt += 1
            if sat:
                continue
            if ucnt == 0:
                return True
            if ucnt == 1:
                val[abs(unassigned)] = unassigned > 0
            else:
                return False
        return False

    rup_cnt = 0
    rat_cnt = 0
    del_cnt = 0
    for raw in lrat_text.splitlines():
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        toks = line.split()
        step_id = int(toks[0])
        if toks[1] == "d":
            for t in toks[2:-1]:
                clause_map.pop(int(t), None)
            del_cnt += 1
            continue
        z1 = toks.index("0", 1)
        z2 = toks.index("0", z1 + 1)
        cl = [int(t) for t in toks[1:z1]]
        hints = [int(t) for t in toks[z1 + 1 : z2]]
        if not any(h < 0 for h in hints):
            if len(hints) == 0 and len(cl) > 0:
                if check_rup_hints(cl, []):
                    rup_cnt += 1
                else:
                    pivot = cl[0]
                    if any(-pivot in d for d in clause_map.values()):
                        return {"verified": False, "reason": f"LRAT step {step_id} empty hints but {-pivot} is active"}
                    rat_cnt += 1
            elif not check_rup_hints(cl, hints):
                return {"verified": False, "reason": f"LRAT step {step_id} failed RUP hints"}
            else:
                rup_cnt += 1
        else:
            if not cl:
                return {"verified": False, "reason": "Empty clause cannot use RAT"}
            pivot = cl[0]
            blocks: Dict[int, List[int]] = {}
            cur_neg = None
            for h in hints:
                if h < 0:
                    cur_neg = -h
                    blocks[cur_neg] = []
                elif cur_neg is not None:
                    blocks[cur_neg].append(h)
                else:
                    return {"verified": False, "reason": f"Malformed RAT hints at {step_id}"}
            for cid, d in clause_map.items():
                if -pivot not in d:
                    continue
                if cid not in blocks:
                    return {"verified": False, "reason": f"LRAT RAT step {step_id} missing clause {cid}"}
                resolvent = list(cl) + [l for l in d if l != -pivot]
                if not check_rup_hints(resolvent, blocks[cid]):
                    return {"verified": False, "reason": f"LRAT RAT step {step_id} failed clause {cid}"}
            rat_cnt += 1
        if len(cl) == 0:
            return {
                "verified": True,
                "rupSteps": rup_cnt,
                "ratSteps": rat_cnt,
                "delSteps": del_cnt,
                "reason": f"Python independent LRAT verifier: VALID ({rup_cnt} RUP, {rat_cnt} RAT)",
            }
        taut, norm = normalize_clause(cl)
        if not taut:
            clause_map[step_id] = norm

    return {"verified": False, "reason": "LRAT proof ended without empty clause"}


def verify_rup(clauses: List[List[int]], rup_text: str) -> Dict:
    return verify_drat(clauses, rup_text)


def verify_farkas(payload: Dict) -> Dict:
    num_vars = payload["numVars"]
    constraints = payload["constraints"]
    mode = payload["mode"]

    if mode == "FEASIBLE":
        x = [Fraction(s) for s in payload["witnessX"]]
        if len(x) != num_vars or any(xi < 0 for xi in x):
            return {"verified": False, "reason": "Primal x invalid or negative"}
        for idx, c in enumerate(constraints):
            lhs = sum(Fraction(str(c["coeffs"][j])) * x[j] for j in range(num_vars))
            rhs = Fraction(str(c["rhs"]))
            if lhs > rhs:
                return {"verified": False, "reason": f"Constraint {idx + 1} violated"}
        return {"verified": True, "reason": "Python Fractions primal verifier: VALID"}

    y = [Fraction(s) for s in payload["farkasMultiplierY"]]
    if len(y) != len(constraints) or any(yi < 0 for yi in y):
        return {"verified": False, "reason": "Farkas y invalid or negative"}
    yTA = [
        sum(y[i] * Fraction(str(constraints[i]["coeffs"][j])) for i in range(len(constraints)))
        for j in range(num_vars)
    ]
    yTb = sum(y[i] * Fraction(str(constraints[i]["rhs"])) for i in range(len(constraints)))
    if any(v < 0 for v in yTA) or not (yTb < 0):
        return {"verified": False, "reason": "Farkas dual conditions failed"}
    return {"verified": True, "reason": f"Python Fractions Farkas verifier: VALID (y^T b = {yTb})"}


def main():
    payload = json.loads(sys.stdin.read())
    kind = payload["kind"]
    if kind == "sat":
        n, clauses = parse_dimacs(payload["dimacs"])
        out = verify_sat(n, clauses, payload["model"])
    elif kind in ("rup", "drat"):
        _, clauses = parse_dimacs(payload["dimacs"])
        out = verify_drat(clauses, payload.get("dratText") or payload.get("rupText", ""))
    elif kind == "lrat":
        _, clauses = parse_dimacs(payload["dimacs"])
        out = verify_lrat(clauses, payload["lratText"])
    elif kind == "farkas":
        out = verify_farkas(payload)
    else:
        out = {"error": f"Unknown kind {kind}"}
    print(json.dumps(out))


if __name__ == "__main__":
    main()

