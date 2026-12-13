import copy,itertools,json,random,unittest
from pathlib import Path
from unittest.mock import patch
from unified.engines import perform
from unified import rule_diff
import schedule

H="rule,lhs,rhs,max_gap\n"
def project(before,after):
    return {"before_csv":H+before,"after_csv":H+after}
def term(b):
    return f"max,x,y,{b}\nreverse,y,x,2\n"

class RuleDiff(unittest.TestCase):
    def assert_kind(self,z,k):
        r=rule_diff.make(z)
        self.assertEqual(r["verdict"],k)
        c=r["certificate"]
        with patch.object(schedule,"solve",side_effect=AssertionError("replay may not search")):
            self.assertEqual(rule_diff.check(z,c)["verdict"],k)
        return r

    def test_outcomes_and_vacuity(self):
        for b,a,k in [(1,1,"UNCHANGED"),(1,0,"TIGHTER"),(1,2,"LOOSER"),(1,-3,"AFTER_INFEASIBLE"),(-3,1,"BEFORE_INFEASIBLE"),(-3,-4,"BOTH_INFEASIBLE")]:
            self.assert_kind(project(term(b),term(a)),k)

    def test_new_variables_and_renaming(self):
        r=self.assert_kind(project("old,x,y,0\n","new,x,y,0\n"),"UNCHANGED")
        self.assertEqual(r["added_rules"],["new"])
        del r
        self.assert_kind(project("old,x,y,0\n","new,x,y,0\nlimit,z,y,0\n"),"TIGHTER")

    def test_mixed_and_tamper(self):
        z=json.loads(Path("examples/rule-diff.json").read_bytes());r=self.assert_kind(z,"MIXED")
        self.assertEqual(r["old_only_witnesses"][0]["values"]["delivery"],13)
        self.assertEqual(r["new_only_witnesses"][0]["values"]["delivery"],11)
        for f in (lambda c:c["before_to_after"].pop(),lambda c:c["before_to_after"].reverse(),
                  lambda c:c["before_to_after"][0]["certificate"]["values"].update(delivery=12),
                  lambda c:c.update(scope_sha256="0"*64)):
            q=copy.deepcopy(r["certificate"]);f(q)
            with self.assertRaises((ValueError,TypeError,KeyError)):rule_diff.check(z,q)
        raw=json.dumps(dict(problem=z,certificate=r["certificate"])).encode()
        self.assertEqual(perform("rule-diff-replay",raw)["evidence"]["verdict"],"MIXED")

    def test_generated_id_collision(self):
        z=project("__xilon_neg_0,x,y,1\n__xilon_neg_0_,y,x,2\n","a,x,y,0\nb,y,x,2\n")
        self.assert_kind(z,"TIGHTER")

    def test_against_finite_oracle(self):
        rng=random.Random(65271)
        immutable=[("xa","x","a",2),("ax","a","x",2),("ya","y","a",2),("ay","a","y",2)]
        anchors=list(itertools.product(range(-2,3),repeat=2))
        def body(rows):return "".join(",".join(map(str,row))+"\n" for row in rows)
        def allowed(rows):
            out=set()
            for x,y in anchors:
                p=dict(a=0,x=x,y=y)
                if all(p[u]-p[v]<=b for _,u,v,b in rows):out.add((x,y))
            return out
        def random_rows():
            return immutable+[(f"e{i}",rng.choice("axy"),rng.choice("axy"),rng.randrange(-3,4)) for i in range(5)]
        for _ in range(180):
            a,b=random_rows(),random_rows()
            A,B=allowed(a),allowed(b)
            expected=("BOTH_INFEASIBLE" if not A and not B else "BEFORE_INFEASIBLE" if not A else
                      "AFTER_INFEASIBLE" if not B else "UNCHANGED" if A==B else
                      "TIGHTER" if B<A else "LOOSER" if A<B else "MIXED")
            self.assertEqual(rule_diff.make(project(body(a),body(b)))["verdict"],expected)
