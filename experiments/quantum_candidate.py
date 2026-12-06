"""Reproducible CHSH/Gram compatibility calculations for GRF candidate framework.
Only reproduces established quantum-correlation results; no claimed new physics.
Requires Python 3.9+, numpy.
"""
import json, math
from pathlib import Path
import numpy as np
OUT = Path(__file__).resolve().parent
s2 = math.sqrt(2)
u0 = np.array([1.,0.,0.,0.]);u1 = np.array([0.,1.,0.,0.])
def presentation(v):
    assert 0 <= v <= 1/s2+1e-12
    t = math.sqrt(max(0.,1-2*v*v))
    v0=np.array([v,v,t,0.]);v1=np.array([v,-v,0.,t])
    vec=np.array([u0,u1,v0,v1]); G=vec@vec.T
    Es=np.array([G[0,2],G[0,3],G[1,2],G[1,3]])
    return G,Es
values={}
for label,v in [('white_noise',0),('classical_CHSH_boundary',.5),('quantum_Tsirelson',1/s2)]:
    G,E=presentation(v)
    vals=np.linalg.eigvalsh(G)
    values[label]={'visibility':float(v),'E00_E01_E10_E11':E.tolist(), 'CHSH':float(E@np.array([1,1,1,-1])), 'gram_min_eigenvalue':float(vals[0]), 'gram_diagonal':np.diag(G).tolist()}
    assert vals[0] > -1e-10 and np.allclose(np.diag(G),1.)
    assert np.allclose(E,np.array([v,v,v,-v]),atol=1e-12)
PR={'visibility':1.,'E00_E01_E10_E11':[1.,1.,1.,-1.],'CHSH':4., 'gram_possible':False, 'reason':'CHSH 4 exceeds 2 sqrt(2) Gram bound'}
values['PR_nonsignalling']=PR
values['benchmark_bound']=2*s2
values['quantum_excess_over_classical']=2*s2-2
values['PR_excess_over_quantum']=4-2*s2
assert abs(values['quantum_Tsirelson']['CHSH']-2*s2)<1e-12
assert values['PR_nonsignalling']['CHSH'] > values['benchmark_bound']
(OUT/'quantum_candidate_results.json').write_text(json.dumps(values,indent=2)+'\n')
print(json.dumps(values,indent=2))
