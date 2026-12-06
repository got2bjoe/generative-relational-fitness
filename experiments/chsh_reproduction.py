import itertools, json, numpy as np
from scipy.optimize import linprog
# no-signalling isotropic CHSH box indexed context (x,y) and local outcomes (a,b) +-1
ctx=list(itertools.product(range(2), repeat=2)); outs=list(itertools.product((-1,1),repeat=2))
assign=list(itertools.product((-1,1),repeat=4)) # a0,a1,b0,b1
A=[]
for x,y in ctx:
 for a,b in outs:
  A.append([int(s[x]==a and s[2+y]==b) for s in assign])
A=np.array(A,float)
def run(v):
 p=np.array([(1+a*b*((-1)**(x*y))*v)/4 for x,y in ctx for a,b in outs]);
 sol=linprog(-np.ones(16), A_ub=A,b_ub=p,bounds=(0,None),method='highs')
 assert sol.success, sol.message
 cf=1+sol.fun
 S=4*v
 return {'visibility':v,'CHSH':S,'contextual_fraction_LP':round(cf,10),'contextual_fraction_formula':round(max(0,2*v-1),10),'prob_min':float(p.min()),'normalization':float(sum(p)/4)}
results=[run(v) for v in [0,0.25,0.5,1/np.sqrt(2),0.8,1.0]]
for r in results: print(r)
with open('/mnt/data/grf_foundations/experiment_results.json','w') as f:json.dump(results,f,indent=2)
