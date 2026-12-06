#!/usr/bin/env python3
"""Validate atlas structure, source anchors and exact Git baseline. No proof audit."""
from pathlib import Path
import collections,csv,hashlib,json,re,subprocess
o=Path(__file__).resolve().parent; root=o.parents[2]
def read(n):return list(csv.DictReader((o/n).open(),delimiter='\t'))
s=json.loads((o/'inventory-summary.json').read_text()); rev=s['revision']
raw=subprocess.check_output(['git','ls-tree','-rz',rev],cwd=root)
blobs={}
for rec in raw.split(b'\0'):
 if rec:
  m,p=rec.split(b'\t',1)
  if p.endswith(b'.lean'):blobs[p.decode()]=m.split()[2].decode()
mods=read('modules.tsv'); assert {m['path'] for m in mods}==set(blobs)
assert all(m['git_blob_sha1']==blobs[m['path']] for m in mods)
ds=read('declarations.tsv'); assert len(ds)==s['declarations']
assert sum(d['kind'] in ('theorem','lemma') for d in ds)==s['theorems_and_lemmas']
decl_index={(d['path'],d['line'],d['local_name']) for d in ds}
routes=read('routes.tsv'); tools=read('classical-toolbox.tsv')
rid={r['ID'] for r in routes}; cid={c['ID'] for c in tools}
assert len(rid)==len(routes)==180; assert len(cid)==len(tools)==270
assert set.union(*(set(r['Classical IDs'].split(',')) for r in routes))==cid
stems={Path(p).stem for p in blobs}
for route in routes:
 assert set(route['GST files (exact basenames)'].split(','))<=stems
anchors=read('route-anchors.tsv')
assert all(a['route'] in rid and (a['path'],a['line'],a['local_name']) in decl_index for a in anchors)
combo=read('module-combinations.tsv');assert len(combo)==len(mods)
assert {c['module'] for c in combo}==set(blobs)
for c in combo:
 assert set(filter(None,c['direct_route_ids'].split(',')))<=rid
 assert set(filter(None,c['related_route_ids'].split(',')))<=rid
 assert set(filter(None,c['candidate_classical_ids'].split(',')))<=cid
matrix=read('interface-matrix.tsv');assert len(matrix)==105
assert len({(m['interface_A'],m['interface_B']) for m in matrix})==105
landing=read('exact-landing-closure.tsv')
assert len(landing)==213 and all('sorry' not in r['lexical_flags'] for r in landing)
# Verify all local Markdown link targets exist in checked-out source/atlas.
broken=[]
for f in o.glob('*.md'):
 for link in re.findall(r'\]\(([^)]+)\)',f.read_text()):
  if '://' in link:continue
  p=link.split('#',1)[0]
  if p and ('.' in p or '/' in p) and not (f.parent/p).exists():broken.append((f.name,p))
assert not broken,broken[:20]
print(json.dumps({'pinned_revision':rev,'source_paths_and_blob_hashes_checked':len(mods),'declaration_headers':len(ds),'theorem_lemma_headers':s['theorems_and_lemmas'],'classical_tools_all_crossreferenced':len(cid),'route_records':len(rid),'route_anchor_references':len(anchors),'module_crossreferences':len(combo),'interface_pairs':len(matrix),'landing_tracked_modules':len(landing),'broken_local_links':len(broken),'scope':'structural index validation, not Lean/math proof validation'},indent=2))
