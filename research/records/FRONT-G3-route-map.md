# FRONT-G3 ROUTE MAP — the honest homology of the quadric space (2026-12-04)

The deep front: `QuadricLiveHomology m` (∀ p, 0 < p → p ≤ 2m → p ≠ m →
`Nontrivial ((singularChainsOf (quadricSpace m)).homology (2*p))`) and
`QuadricMiddleHomology m` (two middle 2m-cycles with the pair non-boundary law,
`GSTQuadricMiddlePair.lean:84-92`).

## THE TOOL INVENTORY (kernel-stamped, the corpus's own)

* **`SphereOddDegree.sphereTopHomologyIso_unconditional_Q n (hn : 1 ≤ n)` :
  `H_n(S^n; ℚ) ≅ ℚ`** at EVERY degree
  (`HamSandwich/SphereOddDegree/AlgebraicTopology/SphereSuspensionTowerFromMVQ.lean:47-49`).
* **THE SUSPENSION TOWER IS BUILT FROM MAYER-VIETORIS**: the corpus has
  `sphereTopHomologyIsoQ_one` (the MV base case) + `sphereTopHomologyQ_step_MV`
  (the MV recursive step for S^{n+1} = C⁺ ∪ C⁻ over S^n) — an MV ENGINE EXISTS.
* **ML-2** (`GSTNonzeroCohomologyOfHomology.lean`): nontrivial homology →
  nonzero cohomology at ANY space and ANY degree (the consumption side — G3 is
  the supply side).
* **ML-3 parts 1+2** (GREEN): the separator pair + the middle pair α β with
  LinearIndependent — ALL conditional on `QuadricMiddleHomology m`.

## THE QUADRIC'S STRUCTURE (the design analysis)

* **The two rulings are the head/tail projective spaces**: the head-supported
  cone-lines form ℙ^m_A ⊂ QuadricSpace m (`u` head-supported ⟹ always
  isotropic — `quadIsHead`, the twin of the GREEN `quadIsTail` from the G2
  file); same for the tail-ℙ^m_B.  Both ≅ ℂP^m.
* **The stratification**: Q_{2m} = U ⊔ B with U := {head ≠ 0} an affine-m-plane
  bundle over the head-ℙ^m (the tail lives in the kernel of the pairing
  functional; solution spaces are m-dim — the projection U → ℙ^m has fiber ℂ^m
  once the head-representative is normalized); U retracts to ℂP^m; B =
  the tail-ruling ℂP^m is closed.
* **The affine-chart split**: Q_{2m} = D₊(X_0) ⊔ {X_0 = 0}∩Q; the chart ≅ ℂ^{2m}
  (`quadChartEquiv`, GREEN); the complement = the PROJECTIVE CONE over Q_{2m-2}
  (the form on X_1..X_{2m+1} is hyperbolic on X_1..X_{2m} with X_{2m+1} the
  cone vertex) — CONE = CONTRACTIBLE.
* **The sub-quadric tower** (GREEN algebraically, the truncation tower):
  Q_{2p} ⊂ Q_{2m} as the linear section keeping coordinates
  {0..p} ∪ {2m+1-p..2m+1} (the restricted form IS the hyperbolic form).
* **The link identification**: QuadricSpace m = L/S¹ (the ℂ*-quotient =
  radial-quotient then the free S¹-phase action) with
  L = {|x| = 1} ∩ cone = T¹S^{2m+1} ≅ S^{2m+1} × S^{2m} (the ODD-sphere
  parallelization — the standard A₁-link fact).
* **The cell structure**: complex cells 0,1,…,m−1 (one each), m (TWO), m+1,…,2m
  (one each) — Euler 2m+2, middle rank 2 ✓.

## THE NAMED ROUTES (with blockers)

1. **ROUTE MV-TWO-CHARTS** (the corpus-engine transplant): cover Q by two
   contractible-ish opens with known intersection.  BLOCKER: no 2-chart open
   cover exists (D₊(X_0) ∪ D₊(X_{2m+1}) misses the middle sub-quadric); the
   honest cover is all 2m+2 charts (Čech-style, not the corpus's 2-set MV).
2. **ROUTE MV-STRATIFIED**: U_A ∪ U_B (head/tail-nonzero opens, both ≃ ℂP^m via
   the affine-bundle retractions) with the mixed locus U_A ∩ U_B.  BLOCKER: the
   mixed locus's homotopy type (a link-type space — the same S¹-quotient
   difficulty).
3. **ROUTE SPHERE-FIBRATION**: Q = (S^{2m+1} × S^{2m})/S¹-geodesic.  BLOCKER: no
   Gysin/S¹-bundle machinery in Mathlib; the parallelization homeomorphism is
   itself a construction; the Betti numbers would follow from the Gysin
   sequence of this "Hopf-like" quotient.
4. **ROUTE DIRECT-CYCLES**: the ℂP^p-ruling linear subspaces as cycles + the
   intersection-pairing witnesses.  BLOCKER: no cup product/diagonal in
   Mathlib; the singular fundamental cycles of ℂP^p need explicit
   triangulation-level chains.
5. **ROUTE SUB-QUADRIC-INDUCTION** (Lefschetz-style): from the affine-chart
   split Q = ℂ^{2m} ⊔ C(Q_{2m-2}), induct.  BLOCKER: no Lefschetz
   hyperplane theorem in Mathlib; the attachment analysis (how the cone's
   boundary wraps) is the classical hard step.

## THE RECOMMENDED STRIKE ORDER

* FIRST: read the corpus's own `sphereTopHomologyQ_step_MV` implementation —
  if the MV step is an ALGEBRAIC tool on the chain complexes (LES from an open
  cover), the transplant route for the quadric's STRATIFIED cover (U_A ∪
  a-tubular-neighborhood-of-B) becomes viable.
* The m=1 case first: Q_2 ≅ ℙ¹ × ℙ¹ via [x] ↦ (head-line, tail-line) — an
  EXPLICIT homeomorphism (the pairing equation determines the tail-line from
  the head-line when m = 1) — the m=1 homology via the product structure if a
  Künneth-type argument exists in the corpus (unlikely — the MAP-B verdict:
  the cup/Künneth sector is ABSTRACT ONLY).
* The middle gate `QuadricMiddleHomology` may be strictly easier than the full
  G3: two cycles + independence.  The ruling cycles (the head/tail ℂP^m's)
  with witnesses from... still the pairing problem.

**VERDICT**: the front is a multi-strike campaign piece; the tools to close it
do not yet exist in the corpus; the next strike is the MV-step source read +
the m=1 explicit model.
