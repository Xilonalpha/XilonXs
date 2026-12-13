"""Known input shape, read-only local exact engine with independent replay entry."""
import json,sys
import linear
z=json.load(sys.stdin)
n=z["dimension"]
rows=[(r[:-1],r[-1]) for r in z["rows"]]
try:
    p=linear.solve(rows,n,budget=4000)
except linear.BudgetExceeded:
    print('{"status":"UNRESOLVED"}')
else:
    point=linear.replay(rows,n,p)
    print(json.dumps({"status":"CERTIFIED","claim":"infeasible" if point is None else "feasible",
                      "witness":point,"proof":p}))
