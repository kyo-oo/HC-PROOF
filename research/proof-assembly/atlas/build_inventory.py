#!/usr/bin/env python3
"""Reproducible lexical inventory. No Lean elaboration or proof-validity claim."""
import argparse, collections, csv, hashlib, json, re
from pathlib import Path
parser=argparse.ArgumentParser()
parser.add_argument('source',type=Path)
parser.add_argument('output',type=Path)
parser.add_argument('--revision',required=True)
args=parser.parse_args()
root=args.source.resolve(); out=args.output; out.mkdir(parents=True,exist_ok=True)
# Preserve exact source line numbers while excluding nested comments and strings.
def mask(s):
    o=list(s); i=0; n=len(s)
    def blank(j):
        if o[j]!='\n':o[j]=' '
    while i<n:
        if s.startswith('/-',i):
            depth=1; blank(i);blank(i+1);i+=2
            while i<n and depth:
                if s.startswith('/-',i): depth+=1;blank(i);blank(i+1);i+=2
                elif s.startswith('-/',i): depth-=1;blank(i);blank(i+1);i+=2
                else:blank(i);i+=1
        elif s.startswith('--',i):
            while i<n and s[i]!='\n':blank(i);i+=1
        elif s[i]=='"':
            blank(i);i+=1
            while i<n:
                c=s[i];blank(i);i+=1
                if c=='\\' and i<n:blank(i);i+=1
                elif c=='"':break
        else:i+=1
    return ''.join(o)
# Named declaration headers, including definitions, axioms and typeclasses.
# "instance" without a name remains a location entry rather than invented symbol.
DECL=re.compile(r'^\s*(?:(?:@\[[^\n]*?\]\s*)|(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped|nonrec|mutual)\s+))*(theorem|lemma|def|abbrev|structure|class|inductive|coinductive|axiom|opaque|instance|example)\b(?:\s+([^\s(:={\[;]+))?')
# Only lexical flags; do not imply no hidden axioms or a successful elaboration.
FLAG=re.compile(r'\b(sorry|admit|sorryAx|axiom|unsafe|by_contra!)\b')
tags={
'canonical-data':r'Canonical|Analytif|Betti|HodgeData|GeometricRealization|CycleClass|PointGeometry|ProjectiveOverC|Stage2|SingularCohomology|ProofScope',
'actual-correspondence':r'Correspondence|NativeOperator|NativeFold|GraphRealized|GraphOrbit|GeometricSpine|Naturality|FiniteDominant|CarrierAlgebra|FiniteClosed|StrictCollision',
'cyclic-word-algebra':r'Krylov|Cyclic|Orbit|MatrixUnit|Triangular|Hankel|Spectral|Projector|Arsenal|RankFree|Basis|Span|Invariant|Separator',
'primitive-polarization':r'Primitive|Polariz|HodgeStar|Lefschetz|Residual|Pairing|Annihilat|Defect|Complement|Duality|Poincare',
'chow-hilbert-k-theory':r'Chow|Hilbert|KTheory|K0|Chern|Todd|Gersten|Euler|Fitting|Degeneracy|VectorBundle|Sheaf|AlgebraicCycle|CycleClass',
'cut-blowup-incidence':r'Cut|Hyperplane|Thimble|Nodal|Incidence|Blowup|Pencil|BaseLocus|Resolution|LocalExcess|Divisorial|Fibration|Conormal|Ramification',
'deformation-period':r'Period|Deform|Monodromy|HodgeLocus|Specializ|Variation|TwistedConstant|Infinitesimal|HodgeFamily|GaussManin',
'currents-calibration':r'Current|Calibrat|Concentrat|IntegralBoundary|Mass|Tangent|Analytic|Harmonic|Energy|Surgery',
'CM-Weil-K3-motives':r'CM|Weil|K3|Kuga|Abelian|Motive|Tate|Galois|HodgeGroup|Endomorphism|Quadratic|Clifford|Isogeny|Rosati',
'fold-graph-curvature':r'GraphV2|Fold|Curvature|Cosmolog|Causal|Navigation|Holonomy|Wave|Resonan|ImageThree|WorldRecoordination|Vortex|GeneralSpace|Crossing',
'cardinal-N-infinity':r'Cardinal|AllN|AllDegree|AllDimension|Infinite|Infinity|Limitless|Transfinite|World|NCoho|NShape|Tower|FiniteWindow',
'number-arithmetic':r'FourPower|Ternary|Carry|Radix|NumberManipulation|Collatz|Worldtrace|Zeta|Adic|Mahler|LTE|Prefix|Arithmetic|Prime|Diophant',
'quadric-finite-models':r'Quadric|FiniteLine|Twelve(Point|Cell)|OneLine|FinitePoint|Sphere|FiniteWorld|Hamsandwich|HamSandwich',
'foundational-topology':r'HamSandwich|Homolog|Topology|Topolog|MayerVietoris|Chain|Simplex|TopCat|Sphere|ExactSequence|Torsion|Cohomology|Kunneth',
'legacy-law-stack':r'LawStack|Research|HypothesisComplete|TheAct|Monolith|Boundary|Scratch|Comparator|Repair|ProofTransport',
'vendored-mathlib':r'research/pin/|Backports/',
}
tagrx={k:re.compile(v,re.I) for k,v in tags.items()}
role={}
inventory=root/'research/proof-assembly/module-inventory.md'
for line in inventory.read_text().splitlines():
    m=re.match(r'\| \[(.*?)\]\((.*?)\) \| (.*?) \| (.*?) \|',line)
    if m:role[m[2].removeprefix('../../')]=(m[3],m[4])
def write_tsv(name, headers, rows):
    with (out/name).open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(headers);w.writerows(rows)
files=[]; all_decls=[]; mod_rows=[]; index={}; flag_rows=[]
for p in sorted(root.rglob('*.lean')):
    rel=p.relative_to(root).as_posix()
    raw=p.read_bytes(); s=raw.decode('utf8'); masked=mask(s)
    lines=masked.splitlines(); orig=s.splitlines()
    ds=[]; imports=[]
    for k,line in enumerate(lines,1):
        if line.lstrip().startswith('import '):imports += line.strip()[7:].split()
        m=DECL.match(line)
        if m:
            typ,name=m.groups();name=name or '(anonymous)'
            if name in ('where','extends','by',':='):name='(anonymous)'
            # Excerpt is from the original source, not an inferred theorem statement.
            ex=orig[k-1].strip()
            if len(ex)<100 and k<len(orig) and orig[k].startswith((' ','\t')):
                ex+=' '+orig[k].strip()
            ds.append([k,typ,name,ex[:240]])
    ff=collections.Counter(FLAG.findall(masked)); tt=[k for k,rx in tagrx.items() if rx.search(rel)]
    # fallback context labels from actual headers when filename alone uninformative
    if not tt:
        header=' '.join(d[2] for d in ds)
        tt=[k for k,rx in tagrx.items() if rx.search(header)]
    if not tt:tt=['other-foundations']
    rr,ll=role.get(rel,('unclassified by existing inventory','—'))
    counts=collections.Counter(d[1] for d in ds)
    blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    for k, line in enumerate(lines,1):
        for hit in FLAG.finditer(line): flag_rows.append([rel,k,hit.group(),rr,orig[k-1].strip()[:300]])
    row={'path':rel,'blob':blob,'lines':len(orig),'bytes':len(s.encode()),'role':rr,'lanes':ll,'tags':tt,'imports':imports,'flags':dict(ff),'decls':ds}
    files.append(row); index[rel]=row
    mod_rows.append([rel,blob,len(orig),len(s.encode()),rr,ll,'; '.join(tt),len(ds),counts['theorem']+counts['lemma'],json.dumps(dict(ff),sort_keys=True),' '.join(imports)])
    for k,typ,name,ex in ds:all_decls.append([rel,k,typ,name,ex,rr,'; '.join(tt)])
write_tsv('modules.tsv',['path','git_blob_sha1','lines','utf8_bytes','existing_role','historical_lanes','research_tags','lexical_declarations','theorems_and_lemmas','lexical_flags','imports'],mod_rows)
write_tsv('declarations.tsv',['path','line','kind','local_name','source_excerpt','existing_role','research_tags'],all_decls)
write_tsv('lexical-flags.tsv',['path','line','token','existing_role','source_excerpt'],flag_rows)
# All research records, derivations, and assembly notes, including nontext artifacts.
records=[]
for p in sorted((root/'research').rglob('*')):
    if not p.is_file() or p.suffix=='.lean':continue
    rel=p.relative_to(root).as_posix()
    txt=''
    if p.suffix.lower() in ('.md','.tex','.txt','.wl','.py','.json'):
        try: txt=p.read_text(encoding='utf8')
        except UnicodeDecodeError:pass
    heads=[]
    if txt:
        heads=[l.strip()[:180] for l in txt.splitlines() if l.startswith('# ') or l.startswith('## ') or l.startswith('\\section{') or l.startswith('\\subsection{')]
    tt=[k for k,rx in tagrx.items() if rx.search(rel+' '+' '.join(heads[:15]))]
    records.append([rel,p.suffix,p.stat().st_size,'; '.join(tt) or 'other',' | '.join(heads[:12])])
write_tsv('research-records.tsv',['path','extension','bytes','research_tags','first_headings'],records)
# compact index with declaration source lines only; TSV retains source excerpts
summary={'schema':'gst-source-atlas-lexical-v2','revision':args.revision,'scope':'Every tracked Lean source in pinned archive; lexical index, not elaboration, fully qualified names or proof audit.','modules':len(files),'lines':sum(f['lines'] for f in files),'bytes':sum(f['bytes'] for f in files),'declarations':len(all_decls),'theorems_and_lemmas':sum(d[2] in ('theorem','lemma') for d in all_decls),'roles':dict(collections.Counter(f['role'] for f in files)),'kinds':dict(collections.Counter(d[2] for d in all_decls)),'flags':dict(sum((collections.Counter(f['flags']) for f in files),collections.Counter())),'research_records':len(records),'tags':dict(collections.Counter(t for f in files for t in f['tags']))}
(out/'inventory-summary.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2)+'\n')
(out/'source-index.json').write_text(json.dumps({'summary':summary,'files':[{**f,'decls':[d[:3] for d in f['decls']]} for f in files]},ensure_ascii=False,separators=(',',':'))+'\n')
# Family map: every module appears at least once; multiple tags intentionally overlap.
md=['# Complete module family map','',f"Pinned revision `{args.revision}`; {len(files)} Lean files.",'','Tags are searchable route hints, not proof assessments. Every module appears at least once. Read source and hypotheses before importing. Exact declarations are in declarations.tsv.','']
for t in list(tags)+['other-foundations']:
    group=[f for f in files if t in f['tags']]
    if not group:continue
    md += [f'## {t} ({len(group)} modules)','', '| Source | Lane | Declarations | Local theorem/lemma examples |','|---|---|---:|---|']
    for f in group:
        examples=', '.join('`'+d[2]+'`' for d in f['decls'] if d[1] in ('theorem','lemma')) .split(', ')[:3]
        md.append(f"| [{f['path']}](../../../{f['path']}) | {f['role']} | {len(f['decls'])} | {', '.join(examples)} |")
    md.append('')
(out/'module-family-map.md').write_text('\n'.join(md)+'\n')
print(json.dumps(summary,ensure_ascii=False,indent=2))
