#!/usr/bin/env python3
"""Build route cross-indexes; exact source locations, heuristic relevance only."""
import csv, re, collections, itertools, pathlib, json
o=pathlib.Path(__file__).parent
def read(n, sep='\t'): return list(csv.DictReader((o/n).open(),delimiter=sep))
def write(n,h,rows):
 with (o/n).open('w',newline='') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(h);w.writerows(rows)
rs=read('routes.psv','|'); cs=read('classical-toolbox.psv','|'); ms=read('modules.tsv'); ds=read('declarations.tsv')
m_by_stem={pathlib.Path(m['path']).stem:m for m in ms}
c_by_id={c['ID']:c for c in cs}; route_keys=list(rs[0]); pathskey=route_keys[4]; idskey=route_keys[5]; lawkey=route_keys[6]; testkey=route_keys[7]; newkey=route_keys[8]
assert len(ms)==1074 and len(rs)==180 and len(cs)==270
assert len({r['ID'] for r in rs})==len(rs) and len(c_by_id)==len(cs)
assert len({r[newkey] for r in rs})==len(rs)
by_path=collections.defaultdict(list)
for d in ds:
 if d['kind'] in ('theorem','lemma','def','structure','class','abbrev'): by_path[d['path']].append(d)
def tokens(s):
 s=re.sub(r'([a-z])([A-Z])',r'\1 \2',s)
 return {x for x in re.findall(r'[a-z0-9]+',s.lower()) if len(x)>2 and x not in {'the','and','for','with','from','gst','hodge','actual','class','source','theorem','law','def','lemma','data','one','all','via','new','proof','native','into','that','must','map'}}
manual={'R001':{'GSTHodgeProofSpine':['GSTHypothesis','closeFamily','stage2G_of_GST']}}
anchor_rows=[]; direct=collections.defaultdict(set); tag_routes=collections.defaultdict(set); tag_cs=collections.defaultdict(set)
markdown=['# Route catalogue — 180 concrete research attacks and construction tasks','',
'P0 = landing/reduction; P1 = research source attack; P2 = formalization/experiments; P3 = special-family benchmark. An open-source row is a work proposal, not a proved theorem. Existing-conditional and proved-reduction labels refer to the existing branch arguments within their premises; not independent kernel verification.','',
'Each row names exact source files and classical tool IDs. Suggested declaration anchors are lexical retrieval hints, not assertions that the declaration proves the proposed law.','']
for priority in ('P0','P1','P2','P3'):
 markdown += [f'## {priority}', '']
 for r in rs:
  if r['Priority']!=priority:continue
  ids=r[idskey].split(','); assert all(i in c_by_id for i in ids),(r['ID'],ids)
  stems=r[pathskey].split(','); assert all(st in m_by_stem for st in stems),(r['ID'],stems)
  links=[]; hints=[]
  tok=tokens(r['Route']+' '+r[lawkey]+' '+r[testkey])
  for st in stems:
   m=m_by_stem[st]; p=m['path']; direct[p].add(r['ID'])
   for t in m['research_tags'].split('; '):
    tag_routes[t].add(r['ID']);tag_cs[t].update(ids)
   links.append(f'[{st}](../../../{p})')
   candidates=by_path[p]
   def score(d):
    return (len(tok & tokens(d['local_name']))*4+len(tok & tokens(d['source_excerpt']))+(2 if d['kind'] in ('theorem','lemma') else 0))
   explicit=manual.get(r['ID'],{}).get(st,[])
   ranked=sorted(candidates,key=lambda d:(d['local_name'] in explicit,score(d),-int(d['line'])),reverse=True)[:3 if explicit else 2]
   for d in ranked:
    anchor_rows.append([r['ID'],p,d['line'],d['kind'],d['local_name'],score(d),d['existing_role'],d['source_excerpt']])
    hints.append(f'[{d["local_name"]}](../../../{p}#L{d["line"]})')
  markdown.extend([f'### {r["ID"]} — {r["Route"]}',f'**Status:** {r["Status"]}. **New module candidate:** {r[newkey]}.lean.','',
    '**Inputs:** '+', '.join(links)+'.','**Declaration hints:** '+', '.join(hints)+'.','**Classical tools:** '+', '.join(ids)+'.','',
    '**Proposed law / composition:** '+r[lawkey]+'.','**Decisive test:** '+r[testkey]+'.',''])
write('routes.tsv',route_keys,[[r[k] for k in route_keys] for r in rs])
write('route-anchors.tsv',['route','path','line','kind','local_name','lexical_relevance_score','existing_role','source_excerpt'],anchor_rows)
(o/'route-catalog.md').write_text('\n'.join(markdown)+'\n')
rows=[]
for m in ms:
 p=m['path']; tags=m['research_tags'].split('; '); rr=set().union(*(tag_routes[t] for t in tags)); cc=set().union(*(tag_cs[t] for t in tags))
 if not rr:rr={'R159'}
 if not cc:cc={'C199'}
 rows.append([p,m['existing_role'],m['research_tags'],','.join(sorted(direct[p])),','.join(sorted(rr-direct[p])),','.join(sorted(cc)),'family and name match only; inspect typed premises'])
write('module-combinations.tsv',['module','role','tags','direct_route_ids','related_route_ids','candidate_classical_ids','qualification'],rows)
lines=['# Classical toolbox — 270 theorem and technique entries','',
'Known theorems are stated with their scope; conjectures and open principles remain hypotheses. This is a research inventory compiled from established mathematical knowledge and repository context, not a fresh literature verification.','']
for domain,group in itertools.groupby(cs,key=lambda c:c['Domain']):
 lines += [f'## {domain}','','| ID | Theorem / technique | Usable payload | Boundary |','|---|---|---|---|']
 for c in group: lines.append('| '+' | '.join(c[k].replace('|','\\|') for k in list(c)[0:1]+list(c)[2:])+' |')
 lines.append('')
(o/'classical-toolbox.md').write_text('\n'.join(lines)+'\n')
print(json.dumps({'routes':len(rs),'tools':len(cs),'anchored_declarations':len(anchor_rows),'directly_cited_modules':sum(bool(v) for v in direct.values()),'module_combination_rows':len(rows)},indent=2))
