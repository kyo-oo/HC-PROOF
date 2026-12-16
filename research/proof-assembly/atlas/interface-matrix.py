#!/usr/bin/env python3
"""Finite composition atlas over 14 typed mathematical research interfaces."""
from pathlib import Path
import itertools,csv
o=Path(__file__).parent
# Each row: family, input, output, non-negotiable bridge, route groups.
groups=[
('Canonical data','Smooth projective complex X','actual rational Hodge/cycle comparison','same actual Betti Hodge data and cycle map throughout','R001–R006,R075–R078,R141–R148,R159'),
('Primitive descent','nonzero rational Hodge residual alpha','middle primitive residual or lower-codimension return','prove sign, type, dimension and exceptional correction without algebraic Lefschetz inverse','R003–R005,R027,R074,R120'),
('Native GST words','actual algebraic cycles and certified operators','one cyclic actual native operator orbit','no abstract operator or chosen inverse; prove each generator realized and exact cycle-class square','R007–R009,R063–R073,R154'),
('Moving fibers / base ideals','rational maps and blowup centers','actual same-X moving Chow fiber classes','prove dominant map, correct exceptional power and nonzero original residual pairing','R010–R015,R079,R089,R098,R111,R156'),
('Singular cuts / support','algebraic divisors or singular fibers','actual nonzero coniveau or resolution readout','p>=2 for integral nodal cut; no localization from global affine monodromy alone','R016–R030,R084–R097'),
('Deformation / periods','marked Hodge direction and geometric family','actual relative cycle or special-fiber period','Hodge locus is not Chow locus; prove component existence, spread and specialization','R019–R020,R033–R034,R081–R084,R112–R114,R151'),
('Chow / Hilbert / bounds','candidate effective algebraic cycles','rational Chow numerator with exact pairing','use actual cycles at bounded degree/denominator or prove exact limiting algebraicity','R031–R036,R099–R101,R113,R146–R149,R157'),
('K0 / holomorphic sheaves','algebraic or integrable bundle/sheaf','Chern / Todd Chow source on X','GAGA needs actual holomorphic sheaf; topological K or formal Chern data insufficient','R040–R048,R104–R111,R145,R152–R153'),
('Currents / calibration','closed integral currents with target homology','actual effective analytic component and Chow image','prove algebraic component and nonzero pairing; calibration defect alone not enough','R037–R039,R102–R103,R150'),
('GST graph / curvature / waves','typed GST worlds and transport laws','actual native correspondence or independently born algebraic source','curvature in invariant algebraic span cannot supply missing direction; furnish geometric realization','R049–R059,R154'),
('Cardinal / Worldtrace','finite windows and arithmetic exact certificates','dimension-independent finite certificate / obstruction','quantified finite termination + actual geometric realization, not numerical analogy','R053–R059,R095,R149,R155'),
('Covers / motives / arithmetic','actual morphisms/correspondences and known submotives','same-X pushforward or algebraic contraction','nonzero target overlap; avoid unproved standard/Tate/absolute-algebraicity assumptions','R060–R062,R114–R120'),
('Special models','quadric/Weil/CM/K3/cellular known geometry','computed algebraic source in specified model','do not transport to arbitrary X without actual dominant map or deformation theorem','R087–R088,R121–R140'),
('Formalization / verification','precise classical and GST mathematical lemmas','kernel-checked exact native certificate','not a new source mechanism; hypotheses cannot be renamed as solved','R063–R080,R141–R160')
]
rows=[]
md=['# Typed combination matrix — 105 interface pairs','',
'The 180 routes are specific ideas; this companion enumerates every unordered pair (including self-composition) of the 14 declared research interfaces. These are integration questions, not 105 new theorems or a claim to exhaust all mathematics. For A+B, test both output-to-input orders when defined, or a joint construction if neither order type-checks. A usable pair must discharge both interfaces\' conditions and yield an actual nonzero geometric readout.','']
for i,(a,ai,ao,ag,ar) in enumerate(groups,1):
 md += [f'## I{i:02d} — {a}',f'Input: {ai}. Output: {ao}. Gate: {ag}. Routes: {ar}.','']
md+=['## Pair list','']
for n,((i,(a,ai,ao,ag,ar)),(j,(b,bi,bo,bg,br))) in enumerate(itertools.combinations_with_replacement(enumerate(groups,1),2),1):
 id=f'M{n:03d}'
 candidate=(f'Compose {ao} with another {ai} construction, or combine independent outputs while preserving both witnesses' if i==j else f'Feed {ao} into {bi} when typed; reverse by feeding {bo} into {ai}; otherwise construct a joint witness')
 gate=ag if i==j else ag+'; '+bg
 working=('validate interface; not source birth' if 1 in (i,j) or 14 in (i,j) else 'research composition; source test required')
 rows.append([id,f'I{i:02d}',f'I{j:02d}',a,b,candidate,gate,ar,br,working])
 md += [f'### {id}: {a} × {b}',f'**Construction question:** {candidate}.',f'**Mandatory conditions:** {gate}.',f'**Route groups:** {ar}; {br}. **Status:** {working}.','']
with (o/'interface-matrix.tsv').open('w',newline='') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['id','interface_A','interface_B','family_A','family_B','construction_question','mandatory_conditions','routes_A','routes_B','status']);w.writerows(rows)
(o/'interface-matrix.md').write_text('\n'.join(md)+'\n')
print(len(rows))
