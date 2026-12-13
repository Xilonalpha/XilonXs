import copy, itertools, json, random, unittest
from pathlib import Path
from unittest.mock import patch
from unified import domains as d
from unified.engines import perform

def read(n):
    return json.loads((Path(__file__).parent/"examples"/f"domain-{n}.json").read_text())

class Domains(unittest.TestCase):
    def cert(self, mode, p):
        s,e=d.solve(mode,p)
        self.assertIn(s,("OPTIMAL","CERTIFIED_INFEASIBLE"))
        with patch("solver.solve",side_effect=AssertionError("replay searched")):
            self.assertEqual(d.verify(mode,p,e["replay_input"]["certificate"]),s)
        return s,e

    def test_examples(self):
        for mode, value in [("cover",(12,3)),("budget",(131,930)),("assign",(265,4))]:
            s,r=self.cert(mode,read(mode))
            self.assertEqual(s,"OPTIMAL")
            if mode=="cover": actual=r["cost"],r["count"]
            elif mode=="budget": actual=r["points"],r["cost"]
            else: actual=r["cost"],len(r["assignments"])
            self.assertEqual(actual,value)

    def test_small_random_models(self):
        rng=random.Random(9347)
        for _ in range(40):
            names=list("abc")
            options=[dict(id=str(j),cost=rng.randrange(9),covers=rng.sample(names,rng.randrange(1,4))) for j in range(5)]
            subsets=[[x for j,x in enumerate(options) if k>>j&1] for k in range(32)]
            feasible=[(sum(x["cost"] for x in sel),len(sel)) for sel in subsets if set(y for x in sel for y in x["covers"])==set(names)]
            s,r=self.cert("cover",dict(required=names,options=options))
            if feasible: self.assertEqual((r["cost"],r["count"]),min(feasible))
            else: self.assertEqual(s,"CERTIFIED_INFEASIBLE")
            opts=[dict(id=x["id"],cost=x["cost"],points=rng.randrange(14)) for x in options]
            budget=rng.randrange(20)
            totals=[(sum(opts[int(x["id"])]["points"] for x in sel),-sum(x["cost"] for x in sel)) for sel in subsets if sum(x["cost"] for x in sel)<=budget]
            _,r=self.cert("budget",dict(budget=budget,options=opts))
            self.assertEqual((r["points"],-r["cost"]),max(totals))
            costs=[[None if rng.randrange(3)==0 else rng.randrange(30) for _ in range(3)] for i in range(4)]
            costs_brute=[sum(costs[i][j] for j,i in enumerate(a)) for a in itertools.permutations(range(4),3) if all(costs[i][j] is not None for j,i in enumerate(a))]
            s,r=self.cert("assign",dict(resources=list("pqrs"),tasks=names,costs=costs))
            if costs_brute: self.assertEqual(r["cost"],min(costs_brute))
            else: self.assertEqual(s,"CERTIFIED_INFEASIBLE")

    def test_tampering(self):
        p=read("cover")
        _,ev=self.cert("cover",p)
        data=ev["replay_input"]
        for mutation in (lambda r:r["input"]["required"].reverse(),lambda r:r["certificate"]["math"]["values"].__setitem__(0,11),lambda r:r["certificate"]["math"]["proofs"][0].__setitem__("tree",[]),lambda r:r["certificate"]["math"]["values"].__setitem__(1,True)):
            altered=copy.deepcopy(data);mutation(altered)
            with self.assertRaises((ValueError,TypeError)):
                perform("domain-replay",d.can(altered))
        self.assertEqual(perform("domain-replay",d.can(data))["status"],"CERTIFIED")

    def test_exhausted_does_not_certify(self):
        with patch.object(d,"LIMIT",1):
            s,e=d.solve("cover",read("cover"))
        self.assertEqual(s,"UNRESOLVED")
        self.assertNotIn("replay_input",e)

    def test_invalid_input(self):
        p=read("budget");p["budget"]=True
        with self.assertRaises(ValueError):d.solve("budget",p)
        p=read("assign");p["costs"][0].pop()
        with self.assertRaises(ValueError):d.solve("assign",p)
        p=read("cover");p["options"][0]["covers"]=["necunoscut"]
        with self.assertRaises(ValueError):d.solve("cover",p)
