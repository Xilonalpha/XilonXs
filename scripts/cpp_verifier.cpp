// Independent C++17 External Verifier for DIMACS SAT Models, DRAT (RUP+RAT), and LRAT.
// Compiled natively with g++ -O2 as a genuinely separate implementation from TypeScript and Python.
// Etapa 9 hardening: strict canonical integer/literal parsing (rejects "00", "-0", overflow),
// strict LRAT ID uniqueness, strict DIMACS validation, and full syntax validation after empty clause.
#include <algorithm>
#include <cctype>
#include <climits>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

struct ClauseNorm {
  bool tautology = false;
  std::vector<int> lits;
};

static bool is_strict_zero(const std::string& tok) {
  return tok == "0";
}

static bool parse_strict_nonzero_int(const std::string& tok, int& out) {
  if (tok.empty()) return false;
  size_t pos = 0;
  bool neg = false;
  if (tok[0] == '-') {
    neg = true;
    pos = 1;
  }
  if (pos >= tok.size()) return false;
  if (tok[pos] == '0') return false; // rejects "0", "00", "-0", "01"
  long long acc = 0;
  for (size_t i = pos; i < tok.size(); i++) {
    if (!std::isdigit(static_cast<unsigned char>(tok[i]))) return false;
    acc = acc * 10 + (tok[i] - '0');
    if ((!neg && acc > INT_MAX) || (neg && acc > (long long)INT_MAX + 1LL)) return false;
  }
  long long val = neg ? -acc : acc;
  if (val == 0 || val < INT_MIN || val > INT_MAX) return false;
  out = static_cast<int>(val);
  return true;
}

static bool parse_strict_pos_int(const std::string& tok, int& out) {
  if (tok.empty() || tok[0] == '-') return false;
  return parse_strict_nonzero_int(tok, out) && out > 0;
}

static bool parse_strict_nonneg_int(const std::string& tok, int& out) {
  if (is_strict_zero(tok)) { out = 0; return true; }
  return parse_strict_pos_int(tok, out);
}

static ClauseNorm normalize_clause(const std::vector<int>& raw) {
  ClauseNorm res;
  std::unordered_set<int> seen;
  for (int l : raw) {
    if (seen.count(-l)) {
      res.tautology = true;
      res.lits.clear();
      return res;
    }
    if (!seen.count(l)) {
      seen.insert(l);
      res.lits.push_back(l);
    }
  }
  return res;
}

static bool parse_dimacs(const std::string& path, int& num_vars, std::vector<std::vector<int>>& clauses) {
  std::ifstream in(path);
  if (!in) return false;
  std::string line;
  std::vector<int> cur;
  bool has_header = false;
  int declared_vars = 0, declared_clauses = 0;
  while (std::getline(in, line)) {
    std::istringstream iss(line);
    std::string tok;
    if (!(iss >> tok)) continue;
    if (tok == "c") continue;
    if (tok == "p") {
      if (has_header) return false;
      std::string fmt, nv_s, nc_s, extra;
      if (!(iss >> fmt >> nv_s >> nc_s) || (iss >> extra) || fmt != "cnf") return false;
      if (!parse_strict_nonneg_int(nv_s, declared_vars) || !parse_strict_nonneg_int(nc_s, declared_clauses)) return false;
      has_header = true;
      continue;
    }
    if (!has_header) return false;
    do {
      if (is_strict_zero(tok)) {
        clauses.push_back(cur);
        cur.clear();
      } else {
        int lit = 0;
        if (!parse_strict_nonzero_int(tok, lit)) return false;
        if (std::abs(lit) > declared_vars) return false;
        cur.push_back(lit);
      }
    } while (iss >> tok);
  }
  if (!has_header || !cur.empty() || (int)clauses.size() != declared_clauses) return false;
  num_vars = declared_vars;
  return true;
}

static bool is_rup(const std::vector<std::vector<int>>& clauses, const std::vector<int>& cand) {
  ClauseNorm norm = normalize_clause(cand);
  if (norm.tautology) return true;
  std::unordered_map<int, bool> val;
  for (int l : norm.lits) {
    int v = std::abs(l);
    bool b = (l < 0);
    auto it = val.find(v);
    if (it != val.end()) {
      if (it->second != b) return true;
    } else {
      val[v] = b;
    }
  }
  bool changed = true;
  while (changed) {
    changed = false;
    for (const auto& cl : clauses) {
      if (cl.empty()) return true;
      bool sat = false;
      int unassigned = 0, ucnt = 0;
      for (int l : cl) {
        int v = std::abs(l);
        auto it = val.find(v);
        if (it != val.end()) {
          if (it->second == (l > 0)) { sat = true; break; }
        } else {
          unassigned = l;
          ucnt++;
        }
      }
      if (sat) continue;
      if (ucnt == 0) return true;
      if (ucnt == 1) {
        int v = std::abs(unassigned);
        bool b = (unassigned > 0);
        auto it = val.find(v);
        if (it != val.end()) {
          if (it->second != b) return true;
        } else {
          val[v] = b;
          changed = true;
        }
      }
    }
  }
  return false;
}

static bool is_rat(const std::vector<std::vector<int>>& clauses, const std::vector<int>& cand) {
  ClauseNorm norm = normalize_clause(cand);
  if (norm.tautology) return true;
  if (norm.lits.empty()) return false;
  int pivot = cand[0];
  for (const auto& d : clauses) {
    bool has_neg = false;
    for (int l : d) if (l == -pivot) { has_neg = true; break; }
    if (!has_neg) continue;
    std::vector<int> resolvent = norm.lits;
    for (int l : d) if (l != -pivot) resolvent.push_back(l);
    if (!is_rup(clauses, resolvent)) return false;
  }
  return true;
}

int main(int argc, char** argv) {
  if (argc < 4) {
    std::cerr << "Usage: cpp_verifier <sat|drat|lrat> <cnf_path> <proof_or_model_path>\n";
    return 2;
  }
  std::string mode = argv[1];
  int num_vars = 0;
  std::vector<std::vector<int>> raw_clauses;
  if (!parse_dimacs(argv[2], num_vars, raw_clauses)) {
    std::cout << "{\"verified\":false,\"reason\":\"Invalid or unreadable DIMACS CNF\"}\n";
    return 0;
  }

  if (mode == "sat") {
    std::ifstream min(argv[3]);
    std::unordered_map<int, bool> assign;
    std::string tok;
    while (min >> tok) {
      int lit = 0;
      if (!parse_strict_nonzero_int(tok, lit) || std::abs(lit) > num_vars) {
        std::cout << "{\"verified\":false,\"reason\":\"Invalid literal in model\"}\n";
        return 0;
      }
      int v = std::abs(lit);
      bool b = (lit > 0);
      if (assign.count(v)) {
        std::cout << "{\"verified\":false,\"reason\":\"Contradictory or duplicate variable\"}\n";
        return 0;
      }
      assign[v] = b;
    }
    if ((int)assign.size() != num_vars) {
      std::cout << "{\"verified\":false,\"reason\":\"Incomplete model\"}\n";
      return 0;
    }
    for (const auto& cl : raw_clauses) {
      if (cl.empty()) {
        std::cout << "{\"verified\":false,\"reason\":\"Empty clause\"}\n";
        return 0;
      }
      bool ok = false;
      for (int l : cl) if (assign[std::abs(l)] == (l > 0)) { ok = true; break; }
      if (!ok) {
        std::cout << "{\"verified\":false,\"reason\":\"Unsatisfied clause\"}\n";
        return 0;
      }
    }
    std::cout << "{\"verified\":true,\"reason\":\"C++17 native SAT verifier: VALID\"}\n";
    return 0;
  }

  if (mode == "drat") {
    std::vector<std::vector<int>> active;
    for (const auto& rc : raw_clauses) {
      ClauseNorm n = normalize_clause(rc);
      if (!n.tautology) active.push_back(n.lits);
    }
    std::ifstream pin(argv[3]);
    std::string line;
    int rup_cnt = 0, rat_cnt = 0, del_cnt = 0;
    bool derived_empty = false;
    while (std::getline(pin, line)) {
      std::istringstream iss(line);
      std::vector<std::string> toks;
      std::string t;
      while (iss >> t) toks.push_back(t);
      if (toks.empty() || toks[0] == "c") continue;

      if (toks[0] == "d") {
        if (toks.size() < 2 || !is_strict_zero(toks.back())) {
          std::cout << "{\"verified\":false,\"reason\":\"Malformed DRAT deletion line\"}\n";
          return 0;
        }
        std::unordered_set<int> ds;
        for (size_t i = 1; i + 1 < toks.size(); i++) {
          int x = 0;
          if (!parse_strict_nonzero_int(toks[i], x)) {
            std::cout << "{\"verified\":false,\"reason\":\"Invalid literal in DRAT deletion\"}\n";
            return 0;
          }
          ds.insert(x);
        }
        if (!derived_empty) {
          for (size_t i = 0; i < active.size(); i++) {
            if (active[i].size() == ds.size()) {
              bool all = true;
              for (int l : active[i]) if (!ds.count(l)) { all = false; break; }
              if (all) { active.erase(active.begin() + i); break; }
            }
          }
          del_cnt++;
        }
        continue;
      }

      size_t start_idx = (toks[0] == "a") ? 1 : 0;
      if (toks.size() <= start_idx || !is_strict_zero(toks.back())) {
        std::cout << "{\"verified\":false,\"reason\":\"Missing strict 0 terminator\"}\n";
        return 0;
      }
      std::vector<int> cl;
      for (size_t i = start_idx; i + 1 < toks.size(); i++) {
        int x = 0;
        if (!parse_strict_nonzero_int(toks[i], x)) {
          std::cout << "{\"verified\":false,\"reason\":\"Invalid literal in DRAT clause\"}\n";
          return 0;
        }
        cl.push_back(x);
      }

      if (derived_empty) continue; // Full trailing syntax validated above!

      if (is_rup(active, cl)) {
        rup_cnt++;
      } else if (is_rat(active, cl)) {
        rat_cnt++;
      } else {
        std::cout << "{\"verified\":false,\"reason\":\"Step is neither RUP nor RAT\"}\n";
        return 0;
      }
      if (cl.empty()) {
        derived_empty = true;
        continue;
      }
      ClauseNorm n = normalize_clause(cl);
      if (!n.tautology) active.push_back(n.lits);
    }
    if (derived_empty) {
      std::cout << "{\"verified\":true,\"rupSteps\":" << rup_cnt
                << ",\"ratSteps\":" << rat_cnt
                << ",\"delSteps\":" << del_cnt
                << ",\"reason\":\"C++17 native DRAT verifier: VALID (full syntax validated)\"}\n";
      return 0;
    }
    std::cout << "{\"verified\":false,\"reason\":\"Proof ended without empty clause\"}\n";
    return 0;
  }

  if (mode == "lrat") {
    std::unordered_map<int, std::vector<int>> cmap;
    std::unordered_set<int> used_ids;
    for (size_t i = 0; i < raw_clauses.size(); i++) {
      ClauseNorm n = normalize_clause(raw_clauses[i]);
      cmap[(int)i + 1] = n.tautology ? raw_clauses[i] : n.lits;
      used_ids.insert((int)i + 1);
    }

    auto check_rup_hints = [&](const std::vector<int>& cand, const std::vector<int>& hints) -> bool {
      ClauseNorm norm = normalize_clause(cand);
      if (norm.tautology) return true;
      std::unordered_map<int, bool> val;
      for (int l : norm.lits) {
        int v = std::abs(l);
        bool b = (l < 0);
        auto it = val.find(v);
        if (it != val.end()) {
          if (it->second != b) return true;
        } else {
          val[v] = b;
        }
      }
      for (int hid : hints) {
        auto cit = cmap.find(hid);
        if (cit == cmap.end()) return false;
        bool sat = false;
        int unassigned = 0, ucnt = 0;
        for (int l : cit->second) {
          int v = std::abs(l);
          auto it = val.find(v);
          if (it != val.end()) {
            if (it->second == (l > 0)) { sat = true; break; }
          } else {
            unassigned = l;
            ucnt++;
          }
        }
        if (sat) continue;
        if (ucnt == 0) return true;
        if (ucnt == 1) val[std::abs(unassigned)] = (unassigned > 0);
        else return false;
      }
      return false;
    };

    std::ifstream pin(argv[3]);
    std::string line;
    int rup_cnt = 0, rat_cnt = 0, del_cnt = 0;
    bool derived_empty = false;
    while (std::getline(pin, line)) {
      std::istringstream iss(line);
      std::vector<std::string> toks;
      std::string t;
      while (iss >> t) toks.push_back(t);
      if (toks.empty() || toks[0] == "c") continue;

      int step_id = 0;
      if (toks.size() < 3 || !parse_strict_pos_int(toks[0], step_id)) {
        std::cout << "{\"verified\":false,\"reason\":\"Malformed LRAT line or invalid ID\"}\n";
        return 0;
      }
      if (toks[1] == "d") {
        if (!is_strict_zero(toks.back())) {
          std::cout << "{\"verified\":false,\"reason\":\"LRAT deletion missing strict 0\"}\n";
          return 0;
        }
        for (size_t i = 2; i + 1 < toks.size(); i++) {
          int did = 0;
          if (!parse_strict_pos_int(toks[i], did)) {
            std::cout << "{\"verified\":false,\"reason\":\"Invalid LRAT deletion ID\"}\n";
            return 0;
          }
          if (!derived_empty) cmap.erase(did);
        }
        if (!derived_empty) del_cnt++;
        continue;
      }

      if (used_ids.count(step_id)) {
        std::cout << "{\"verified\":false,\"reason\":\"Duplicate LRAT clause ID\"}\n";
        return 0;
      }
      used_ids.insert(step_id);

      size_t first_zero = toks.size(), second_zero = toks.size();
      for (size_t i = 1; i < toks.size(); i++) {
        if (is_strict_zero(toks[i])) { first_zero = i; break; }
      }
      if (first_zero < toks.size()) {
        for (size_t i = first_zero + 1; i < toks.size(); i++) {
          if (is_strict_zero(toks[i])) { second_zero = i; break; }
        }
      }
      if (first_zero == toks.size() || second_zero != toks.size() - 1) {
        std::cout << "{\"verified\":false,\"reason\":\"LRAT requires exactly two strict 0 terminators\"}\n";
        return 0;
      }

      std::vector<int> cl, hints;
      for (size_t i = 1; i < first_zero; i++) {
        int lit = 0;
        if (!parse_strict_nonzero_int(toks[i], lit)) {
          std::cout << "{\"verified\":false,\"reason\":\"Invalid literal in LRAT clause\"}\n";
          return 0;
        }
        cl.push_back(lit);
      }
      for (size_t i = first_zero + 1; i < second_zero; i++) {
        int h = 0;
        if (!parse_strict_nonzero_int(toks[i], h)) {
          std::cout << "{\"verified\":false,\"reason\":\"Invalid hint ID in LRAT\"}\n";
          return 0;
        }
        hints.push_back(h);
      }

      if (derived_empty) continue; // Full trailing syntax & ID uniqueness validated above!

      bool has_neg = false;
      for (int hh : hints) if (hh < 0) { has_neg = true; break; }
      if (!has_neg) {
        if (hints.empty() && !cl.empty()) {
          if (check_rup_hints(cl, {})) {
            rup_cnt++;
          } else {
            int pivot = cl[0];
            bool found_neg_piv = false;
            for (const auto& kv : cmap) {
              for (int l : kv.second) if (l == -pivot) { found_neg_piv = true; break; }
              if (found_neg_piv) break;
            }
            if (found_neg_piv) {
              std::cout << "{\"verified\":false,\"reason\":\"LRAT empty hints with active -pivot\"}\n";
              return 0;
            }
            rat_cnt++;
          }
        } else if (!check_rup_hints(cl, hints)) {
          std::cout << "{\"verified\":false,\"reason\":\"LRAT RUP hint failure\"}\n";
          return 0;
        } else {
          rup_cnt++;
        }
      } else {
        if (cl.empty()) {
          std::cout << "{\"verified\":false,\"reason\":\"Empty clause cannot use RAT\"}\n";
          return 0;
        }
        int pivot = cl[0];
        std::unordered_map<int, std::vector<int>> blocks;
        int cur_neg = -1;
        for (int hh : hints) {
          if (hh < 0) { cur_neg = -hh; blocks[cur_neg] = {}; }
          else if (cur_neg > 0) blocks[cur_neg].push_back(hh);
          else {
            std::cout << "{\"verified\":false,\"reason\":\"Positive hint before RAT id\"}\n";
            return 0;
          }
        }
        for (const auto& kv : cmap) {
          bool has_np = false;
          for (int l : kv.second) if (l == -pivot) { has_np = true; break; }
          if (!has_np) continue;
          auto bit = blocks.find(kv.first);
          if (bit == blocks.end()) {
            std::cout << "{\"verified\":false,\"reason\":\"LRAT RAT missing active clause\"}\n";
            return 0;
          }
          std::vector<int> resolvent = cl;
          for (int l : kv.second) if (l != -pivot) resolvent.push_back(l);
          if (!check_rup_hints(resolvent, bit->second)) {
            std::cout << "{\"verified\":false,\"reason\":\"LRAT RAT resolvent hint failure\"}\n";
            return 0;
          }
        }
        rat_cnt++;
      }

      if (cl.empty()) {
        derived_empty = true;
        continue;
      }
      ClauseNorm n = normalize_clause(cl);
      if (!n.tautology) cmap[step_id] = n.lits;
    }
    if (derived_empty) {
      std::cout << "{\"verified\":true,\"rupSteps\":" << rup_cnt
                << ",\"ratSteps\":" << rat_cnt
                << ",\"delSteps\":" << del_cnt
                << ",\"reason\":\"C++17 native LRAT verifier: VALID (unique IDs & full syntax validated)\"}\n";
      return 0;
    }
    std::cout << "{\"verified\":false,\"reason\":\"LRAT ended without empty clause\"}\n";
    return 0;
  }

  return 2;
}
