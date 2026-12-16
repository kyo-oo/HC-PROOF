#!/usr/bin/env python3
"""Lexical import connectivity; no claim that import implies theorem use."""
from pathlib import Path
import collections,csv,json,re
o=Path(__file__).parent
def read(n):return list(csv.DictReader((o/n).open(),delimiter='\t'))
def write(n,h,rs):
 with (o/n).open('w',newline='') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(h);w.writerows(rs)
ms=read('modules.tsv'); routes=read('routes.tsv'); flags=read('lexical-flags.tsv')
by_path={m['path']:m for m in ms}
ids=collections.defaultdict(set)
for p in by_path:
 ids[p[:-5].replace('/','.')].add(p)
 # nested vendored package roots
 if p.startswith('HamSandwich/'):ids[p.removeprefix('HamSandwich/')[:-5].replace('/','.')].add(p)
 if '/Mathlib/' in p: ids['Mathlib.'+p.split('/Mathlib/',1)[1][:-5].replace('/','.')].add(p)
edges=[]; adj=collections.defaultdict(set); rev=collections.defaultdict(set); unresolved=collections.Counter()
for p,m in by_path.items():
 for imp in m['imports'].split():
  cand=ids.get(imp,set())
  if len(cand)==1:
   q=next(iter(cand));edges.append([p,imp,q,'tracked local match']);adj[p].add(q);rev[q].add(p)
  else:
   status='ambiguous tracked module name' if cand else 'external or unresolved lexical name'
   edges.append([p,imp,','.join(sorted(cand)),status]);unresolved[imp]+=1
def closure(p):
 seen=set(); stack=list(adj[p])
 while stack:
  q=stack.pop()
  if q in seen:continue
  seen.add(q);stack.extend(adj[q]-seen)
 return seen
cl={p:closure(p) for p in by_path}
flag_paths={r['path'] for r in flags if r['token']=='sorry'}
rr=[]
for p,m in by_path.items():
 dep=cl[p]
 rr.append([p,m['existing_role'],len(adj[p]),len(rev[p]),len(dep),len(dep&flag_paths),','.join(sorted(dep&flag_paths)),','.join(sorted(dep))])
write('import-edges.tsv',['module','import_token','resolved_tracked_path','status'],edges)
write('module-import-closure.tsv',['module','role','direct_local_import_count','local_reverse_import_count','transitive_local_count','transitive_lexical_sorry_module_count','transitive_lexical_sorry_modules','transitive_tracked_paths'],rr)
path_by_stem={Path(p).stem:p for p in by_path}; key=list(routes[0])[4]
route_rows=[]
for r in routes:
 direct={path_by_stem[s] for s in r[key].split(',')}
 deps=set.union(direct,*(cl[p] for p in direct))
 route_rows.append([r['ID'],r['Priority'],len(direct),len(deps),sum(by_path[p]['existing_role']=='active' for p in deps),sum(by_path[p]['existing_role']=='research/archive' for p in deps),','.join(sorted(deps&flag_paths)),','.join(sorted(deps))])
write('route-import-closure.tsv',['route','priority','direct_inputs','tracked_closure_count','active_in_closure','archive_in_closure','lexical_sorry_modules_in_closure','tracked_closure_paths'],route_rows)
landing='GSTHodgeProofSpine.lean'; c=cl[landing]|{landing}
write('exact-landing-closure.tsv',['path','role','direct_imports','lexical_flags'],[[p,by_path[p]['existing_role'],by_path[p]['imports'],by_path[p]['lexical_flags']] for p in sorted(c)])
summary={'tracked_import_edges':sum(1 for e in edges if e[3]=='tracked local match'),'unresolved_or_external_edges':sum(unresolved.values()),'landing_tracked_modules':len(c),'landing_lexical_sorry_modules':sorted(c&flag_paths),'top_direct_local_import_targets':sorted([(p,len(rev[p])) for p in by_path],key=lambda x:(-x[1],x[0]))[:30]}
(o/'import-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
