import copy,itertools,json,random,unittest
from unittest.mock import patch
from pathlib import Path
from unified import rewind
import schedule

H="rule,lhs,rhs,max_gap\n"
def sample():
    return json.loads((Path(__file__).parent/"examples"/"rewind.json").read_text())
def csv(rows):return H+"\n".join(",".join(map(str,row)) for row in rows)+"\n"

class Rewind(unittest.TestCase):
    def test_combine_and_proof(self):
        p=sample();c,e=rewind.solve(p)
        self.assertEqual((e["effects"],e["minimum_tests"]),(4,2))
        self.assertTrue(any(len(x["violated_rules"])==3 for x in e["cases"]))
        with patch("schedule.solve",side_effect=AssertionError("replay searched")):
            self.assertEqual(rewind.verify(p,c)["minimum_tests"],2)

    def test_mutation(self):
        p=sample();c,e=rewind.solve(p); k=rewind.DIRECTIONS[0]
        for edit in [lambda x:x["directions"][k]["subsets"].pop(),
                     lambda x:x["directions"][k]["selected"].clear(),
                     lambda x:x["directions"][k]["selected"].__setitem__(0,True),
                     lambda x:x["diff"].__setitem__("scope_sha256","f"*64)]:
            v=copy.deepcopy(c);edit(v)
            with self.assertRaises(ValueError):rewind.verify(p,v)
        with self.assertRaises(ValueError):rewind.verify(dict(p,after_csv=p["before_csv"]),c)

    def test_cap(self):
        with patch.object(rewind,"MAX_EFFECTS",3):
            c,e=rewind.solve(sample())
            self.assertIsNone(c);self.assertNotIn("minimum_tests",e)

    def test_random_ground_truth(self):
        rng=random.Random(582)
        bounds=[("loA","Z","A",0),("hiA","A","Z",3),("loB","Z","B",0),("hiB","B","Z",3)]
        all_points=[dict(A=a,B=b,Z=0) for a,b in itertools.product(range(4),repeat=2)]
        for t in range(90):
            def rows():
                preds=[("q"+str(i),*rng.sample("ABZ",2),rng.randrange(-2,4)) for i in range(3)]
                return bounds+preds
            a,b=rows(),rows()
            def direct(src,tgt):
                masks=set()
                for v in all_points:
                    if all(v[x]-v[y]<=c for _,x,y,c in src):
                        masks.add(frozenset(r for r,x,y,c in tgt if v[x]-v[y]>c))
                universe=frozenset().union(*masks)
                return len(universe),next(n for n in range(len(universe)+1) if any(frozenset().union(*parts)==universe for parts in itertools.combinations(masks,n)))
            x,y=direct(a,b),direct(b,a)
            _,e=rewind.solve(dict(before_csv=csv(a),after_csv=csv(b)))
            self.assertEqual((e["effects"],e["minimum_tests"]),(x[0]+y[0],x[1]+y[1]))

    def test_lower_bound_encoding(self):
        rr=random.Random(1320)
        for t in range(35):
            n=3; cover={1,2,4}
            cover.update(j for j in (3,5,6) if rr.choice((True,False)))
            if cover==set(range(1,7)) and rr.choice((True,False)):cover.add(7)
            goal=len(rewind.optimum(n,cover))
            for k in range(1,4):
                cnf=rewind.cover_lower_cnf(n,cover,k)
                sat=any(all(any(v[abs(l)-1]==(l>0) for l in cl) for cl in cnf["clauses"]) for v in itertools.product((False,True),repeat=n*k))
                self.assertEqual(sat,k>=goal)
