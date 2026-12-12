import csv, json, collections, re, os, hashlib
from pathlib import Path
import sys
sys.setrecursionlimit(100000)
def paths(g,source,dest=None):
 q=collections.deque([source])
 parent={source:None}
 while q:
  u=q.popleft()
  if dest==u:
   path=[]
   while u!=None:
    path.append(u)
    u=parent[u]
   return path[::-1]
  for v in g[u]:
   if v not in parent:
    parent[v]=u
    q.append(v)
 if dest: raise ValueError('unreachable')
 return set(parent)-{source}
def components(g):
 n,low,st,inst={}, {}, [], set()
 def visit(v):
  n[v]=low[v]=len(n)
  st.append(v);inst.add(v)
  for w in g[v]:
   if w not in n:
    yield from visit(w)
    low[v]=min(low[v],low[w])
   elif w in inst:
    low[v]=min(low[v],n[w])
  if low[v]==n[v]:
   group=set()
   while True:
    u=st.pop();inst.remove(u);group.add(u)
    if u==v:break
   yield group
 for v in g:
  if v not in n: yield from visit(v)
from collections import Counter
rows=[r.split('\t') for r in Path(sys.argv[1]).read_text().splitlines()]
g={n:deps for t,n,*deps in rows}
k={n:t for t,n,*deps in rows}
assert all(y in g for d in g.values() for y in d)
assert len(rows)==len(k)==len(g) and set(g)==set(k)
print('Kinds',Counter(k.values()))
print('Other',[n for n,t in k.items() if t in ('other','opaque')])
print('Axioms',[n for n,t in k.items() if t in ('axiom','unsafe','partial')])
for key in ['Verification.finalValues','Verification.machineBounds','QP.Cost.returned','GuardLanguage.uniformFO','QP.finite_boundary','QP.unary_boundary','Illustrations.intermediate','Illustrations.extremes']:
 a=paths(g,key)
 print(key,len(a),[n for n in sorted(a) if n in ['Verification.transfer','DescriptiveComplexity.setSplitting_NP_complete','DescriptiveComplexity.mem_NP_iff_le_ntmAccept','DescriptiveComplexity.mem_PTIME_iff_le_dtmAccept','QP.Cost.solve_cost','QP.fixed_pair','QP.Small.obstruction','QP.Game.negative','intermediate_value_uIcc','IsCompact.exists_isMaxOn','IsCompact.exists_isMinOn']])
print(paths(g,'Verification.finalValues','DescriptiveComplexity.setSplitting_NP_complete'))
scc=[s for s in components(g) if len(s)>1 or next(iter(s)) in g[next(iter(s))]]
print('SCC',len(scc),Counter(k[n] for s in scc for n in s))
print('Cycles with theorems',[(len(s),[n for n in s if k[n]=='thm'][:3]) for s in scc if any(k[n]=='thm' for n in s)][:14])
names={e['declaration'] for e in csv.DictReader(open('audit/names.tsv'),delimiter='\t')}
assert len(names)==737 and all(k[x]=='thm' for x in names)
print('Named theorems in cycle',set.union(*scc)&names)

assert not any(k[n]=='thm' for s in scc for n in s)
assert not any(t in ('unsafe','partial') for t in k.values())
assert set(n for n,t in k.items() if t=='axiom')=={'propext','Quot.sound','Classical.choice'}
main='ClassicalTM.theorem11'
closure=paths(g,main)
assert 'DescriptiveComplexity.setSplitting_NP_complete' not in closure
assert not any(n.startswith('DescriptiveComplexity.') for n in closure)
print(main, len(closure), 'dependencies. No external complexity result in its proof.')
for u,v in [
 ('QP.RAM.packed','QP.RAM.proposition10'),
 ('QP.RAM.packed','QP.RAM.width'),
 ('QP.RAM.packed','QP.RAM.instruction_bound'),
 ('QP.RAM.packed','QP.RAM.simulate'),
 ('QP.RAM.packed','QP.RAM.emit_ok'),
 ('QP.RAM.packed','QP.RAM.tick'),
 ('QP.RAM.packed','QP.RAM.program'),
 ('QP.RAM.packed','QP.RAM.passes'),
 ('QP.RAM.packed','QP.RAM.upward'),
 ('QP.RAM.packed','QP.RAM.downward'),
 ('QP.RAM.packed','QP.RAM.row_ok'),
 ('QP.RAM.packed','QP.Cost.returned'),
 ('QP.RAM.packed','QP.Cost.solve_cost'),
 *((main,x) for x in ['Physical.finite_control','Physical.two_steps','Physical.Walk.sim','Physical.compute',
    'Physical.decide','Physical.verifier','Physical.Poly.scan','Physical.spit_ok',
    'ClassicalTM.clauses_of_NP','ClassicalTM.Spec.bounded','ClassicalTM.Machine.encode',
    'ClassicalTM.Machine.decode','ClassicalTM.Machine.localFast','ClassicalTM.Machine.rowFast',
    'BitModel.split_complete','BitModel.binary_upper','BitModel.split_reduce','QP.hard_tree','QP.Gadget.one_dead']),
 ('ClassicalTM.representations','Physical.compute'),
 ('ClassicalTM.representations','BitModel.Graph.validity_bits'),
 ('ClassicalTM.splitting_complete','ClassicalTM.verifier_equivalence'),
 ('ClassicalTM.lengths_equivalent','ClassicalTM.clauses_of_NP'),
 ('ClassicalTM.lengths_equivalent','Physical.verifier'),
 ('ClassicalTM.tape_reduction','BitModel.Tape.decode_run'),
 ('ClassicalTM.tape_reduction','Physical.compute'),
 ('BitModel.binary_theorem','BitModel.Tape.cook'),
 ('BitModel.binary_theorem','BitModel.Tape.tableau_fast'),
 ('BitModel.binary_theorem','BitModel.binary_upper'),
 ('BitModel.binary_theorem','BitModel.uniform_upper'),
 ('BitModel.binary_theorem','BitModel.reduce_clauses'),
 ('BitModel.binary_theorem','BitModel.easy_binary'),
 ('BitModel.binary_theorem','QP.hard_tree'),
 ('BitModel.binary_theorem','QP.Gadget.one_dead'),
 ('BitModel.from_tape','BitModel.Tape.decode_run'),
 ('BitModel.from_tape','BitModel.Tape.encode_run'),
 ('BitModel.from_tape','BitModel.split_reduce'),
 ('BitModel.from_tape','BitModel.reduction_bound'),
 ('BitModel.Graph.tree_to_structure','BitModel.Graph.validity_bits'),
 ('Sharing.shared_formulas','Sharing.space_bound'),
 ('Sharing.shared_formulas','Sharing.exact_syntax'),
 ('Deletion.delete_unused','FirstOrder.Language.BoundedFormula.realize_restrictFreeVar')]:
 print(' -> '.join(paths(g,u,v)))
print('Checked',len(g),'reachable names from 740 results.')
