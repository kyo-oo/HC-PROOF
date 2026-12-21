import Mathlib
import GSTQuadricRing
import GSTQuadricAnalytification
import GSTQuadricPathJoined
import GSTSingularCohomologyMaps
import GSTNonzeroCohomologyOfHomology
import GSTQuadricFinalAssembly

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# G3-5 — THE LIVE-WEIGHT HOMOLOGY OF THE QUADRIC SPACE (the stratified strike)

THE TARGET (the frozen gate `QuadricLiveHomology m`, `GSTQuadricFinalAssembly.lean:108`):
at every live weight `0 < p ≤ 2m`, `p ≠ m`, the degree-`2p` rational singular
homology of the cone-quotient space `quadricSpace m` is nontrivial — the
hκne supply side of the closure (the ML-2 engine
`exists_nonzero_cohomology_of_nontrivial_homology` consumes exactly this).

THE ROUTE (the stratified architecture — the council map executed):

* **§1 THE PROJECTIVE m-LAYER** — the boss's ℙⁿ layer, CONSTRUCTED: the
  ℂ*-quotient of `{u : Fin (m+1) → ℂ // u ≠ 0}` (the zero-form twin of the
  quadric cone-quotient — the head coordinates carry no equation, so the
  quotient IS the complex projective m-space in the corpus's own
  cone-quotient discipline).  This is the layer the two rulings retract to.
* **§2 THE RULING SECTIONS** — the two layers INSIDE the quadric: the head
  and tail embeddings descend to the quotients (pure heads and pure tails
  are always isotropic — `quadIsHead`, the `quadIsTail` twin), continuous
  through the corpus's own descent lemma `Continuous.quotient_lift`; the
  two ruling images are DISJOINT (a head-supported vector is never a
  tail-supported one).
* **§3 THE TWO-OPEN COVER** — `quadHeadOpen ⊔ quadTailOpen = ⊤` over the
  quadric space (head-nonzero / tail-nonzero), both open through the
  SCALING-INVARIANT RATIO maps (the norm-square mass ratio: a continuous
  descent whose positivity locus IS the open piece) — the cover the
  vendored Mayer–Vietoris engine consumes (`mvShortComplex_shortExact`
  instantiated: the MV readiness receipts).
* **§4 THE SLIDES** — the per-point deformation data of the head
  neighborhood onto the head ruling: the tail-scaling segment stays in the
  cone (the polarized identity at the head/tail split), never hits zero
  (the head coordinates persist), and lands exactly on the ruling section
  — the G2 cone-path recipe (`quadConeSegPath`, `Path.map`), packaged as
  the pointwise evidence of the deformation retraction.
* **§5 THE GATES + THE REDUCTION** — the live weights split by the weight
  trichotomy: the LOW half reduces to the SURVIVAL gate
  (`QuadricRulingSurvival`: one nonzero class of the head open piece whose
  image in the quadric survives — the Lefschetz-hyperplane content), whose
  candidate half is reduced one level further by the LAYER gate (the ℂP^m
  MV ladder) through the NEIGHBORHOOD-ISO gate (the slide's homotopy
  upgrade); the TOP row is the FUNDAMENTAL-CLASS gate; the strictly-high
  rows are the DUALITY-CELL gate.  The ledger theorem
  `quadricLiveHomology_of_gates` assembles the frozen gate from the three.

HONESTY LEDGER.  Zero placeholders, zero new axioms, zero
kernel-bridging tactics.  The gates enter ONLY as named hypotheses with
their construction routes; every construction below them is proved.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld
open GSTQuadricAnalytification
open GSTQuadricPathJoined
open GSTSingularCohomologyMaps
open GSTNonzeroCohomologyOfHomology
open SphereOddDegree
open MvPolynomial
open unitInterval

namespace GSTQuadricLiveHomology

/-! ## §1 The projective m-layer (the boss's ℙⁿ layer, constructed) -/

/-- **THE PROJECTIVE CONE** — the nonzero head-coordinate functions (the
zero-form twin of the isotropic cone: no equation lives here). -/
def QuadricProjectiveCone (m : ℕ) : Type :=
  {u : Fin (m + 1) → ℂ // u ≠ 0}

/-- **THE PROJECTIVE SCALING** — the ℂ*-line relation on the projective
cone (pure group algebra, no form input). -/
def quadProjectiveScaling (m : ℕ) (x y : QuadricProjectiveCone m) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ y.val = c • x.val

/-- **THE PROJECTIVE CONE SETOID** — the ℂ*-line equivalence (the
`quadricConeSetoid` discipline, `GSTQuadricAnalytification.lean:130-143`). -/
instance quadProjectiveConeSetoid (m : ℕ) : Setoid (QuadricProjectiveCone m) where
  r := quadProjectiveScaling m
  iseqv := by
    constructor
    · intro x
      exact ⟨1, one_ne_zero, (one_smul ℂ x.val).symm⟩
    · intro x y ⟨c, hc, hy⟩
      have hinv : c⁻¹ • y.val = x.val := by
        rw [hy]
        exact inv_smul_smul₀ hc x.val
      exact ⟨c⁻¹, inv_ne_zero hc, hinv.symm⟩
    · intro x y z ⟨c₁, hc₁, hy⟩ ⟨c₂, hc₂, hz⟩
      refine ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, ?_⟩
      rw [hz, hy, smul_smul]

/-- **THE PROJECTIVE m-SPACE** — the ℂ*-lines of the projective cone (the
complex projective m-space in the corpus's cone-quotient discipline). -/
def QuadricProjectiveSpace (m : ℕ) : Type :=
  Quotient (quadProjectiveConeSetoid m)

/-- **THE PROJECTIVE CONE'S TOPOLOGY** — the subspace topology from the
ambient product `Fin (m+1) → ℂ` over the finite coordinate cube (the
`quadricCone_topologicalSpace` twin, `GSTQuadricAnalytification.lean:153-155`;
the `projectiveCone_topologicalSpace` sibling receipt,
`GSTG0GateDischargeGAGA.lean:193-195`). -/
instance quadProjectiveCone_topologicalSpace (m : ℕ) :
    TopologicalSpace (QuadricProjectiveCone m) :=
  instTopologicalSpaceSubtype

/-- **THE LAYER'S CLASSICAL TOPOLOGY** — the quotient topology (coinduced
along the class map, the `quadricSpace_topologicalSpace` twin,
`GSTQuadricAnalytification.lean:160-163`). -/
instance quadProjectiveSpace_topologicalSpace (m : ℕ) :
    TopologicalSpace (QuadricProjectiveSpace m) :=
  TopologicalSpace.coinduced (Quotient.mk (quadProjectiveConeSetoid m))
    inferInstance

/-- **THE LAYER'S CATEGORICAL SPACE** — the projective m-space packaged as a
`TopCat` (the `quadricSpace` twin, `GSTQuadricAnalytification.lean:168`). -/
def quadProjectiveSpace (m : ℕ) : TopCat :=
  TopCat.of (QuadricProjectiveSpace m)

/-- The underlying type of the layer's space is definitionally the
cone-quotient (the `quadricSpace_coe` twin receipt). -/
theorem quadProjectiveSpace_coe (m : ℕ) :
    ↥(quadProjectiveSpace m) = QuadricProjectiveSpace m := rfl

/-- **THE ONE-FUNCTION WITNESS** — the constant-one head function is a
genuine projective cone point. -/
def quadProjectiveOne (m : ℕ) : QuadricProjectiveCone m :=
  ⟨fun _ => (1 : ℂ), by
    intro hzero
    have hread : (1 : ℂ) = (0 : ℂ) := by
      have : (fun _ : Fin (m + 1) => (1 : ℂ)) 0 = (0 : ℂ) :=
        congrFun (show (fun _ : Fin (m + 1) => (1 : ℂ)) =
          (0 : Fin (m + 1) → ℂ) from hzero) 0
      simpa using this
    exact zero_ne_one hread.symm⟩

/-- **THE LAYER IS NONEMPTY** — the one-function descends to the quotient. -/
theorem quadProjectiveSpace_nonempty (m : ℕ) :
    Nonempty (QuadricProjectiveSpace m) :=
  ⟨Quotient.mk (quadProjectiveConeSetoid m) (quadProjectiveOne m)⟩

/-- **THE LAYER-HOMOLOGY GATE** — the ℂP^m MV ladder content, isolated: the
layer's rational singular homology is nontrivial at every positive even
degree `2p ≤ 2m`.  (Classically TRUE: `H_{2p}(ℙ^m; ℚ) ≅ ℚ` for `0 ≤ p ≤ m`.)
ROUTE: the vendored Mayer–Vietoris engine at the layer's own two-set cover
(the affine chart `{u₀ ≠ 0} ≅ ℂ^m`, contractible, plus the complementary
piece retracting to the `(m-1)`-layer through the class-preserving slide
`[t • u₀ : u₁ : … : u_m]`), consuming `mvHomologyIso_succ` +
`subspaceHomologyIsoQ` + `singularHomologyQ_isoOfHomotopyEquivSpace`
(unconditional homotopy invariance at ℚ,
`HamSandwich/SphereOddDegree/AlgebraicTopology/SingularHomologyQ.lean:134`),
with the base case `m = 1` through the corpus's own
`GSTProjectiveLineSphereBridge` transfer (the transferred degree-2 class at
the projective line).  The slide homotopy rides the same
`Continuous.quotient_lift` descent discipline as §2 below. -/
def QuadricProjectiveLayerHomology (m : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → p ≤ m →
    Nontrivial ((singularChainsOf (quadProjectiveSpace m)).homology (2 * p))

/-! ## §2 The ruling sections (the two layers inside the quadric) -/

/-- **THE HEAD PADDING** — a head-coordinate function placed on the head
coordinates of the ambient cube (the zero pad on the tail). -/
def quadHeadPad (m : ℕ) (u : Fin (m + 1) → ℂ) : Fin (2 * m + 2) → ℂ :=
  fun j => if h : (j : ℕ) ≤ m then u ⟨(j : ℕ), by omega⟩ else 0

/-- **THE TAIL PADDING** — the mirror: a tail-coordinate function placed on
the tail coordinates. -/
def quadTailPad (m : ℕ) (u : Fin (m + 1) → ℂ) : Fin (2 * m + 2) → ℂ :=
  fun j => if m < (j : ℕ) then u ⟨(j : ℕ) - (m + 1), by omega⟩ else 0

/-- The head padding is head-supported. -/
theorem quadHeadPad_supported (m : ℕ) (u : Fin (m + 1) → ℂ) :
    QuadHeadSupported m (quadHeadPad m u) := by
  intro j hj
  show (if h : (j : ℕ) ≤ m then u ⟨(j : ℕ), by omega⟩ else 0) = 0
  rw [dif_neg (by omega)]

/-- The tail padding is tail-supported. -/
theorem quadTailPad_supported (m : ℕ) (u : Fin (m + 1) → ℂ) :
    QuadTailSupported m (quadTailPad m u) := by
  intro j hj
  show (if m < (j : ℕ) then u ⟨(j : ℕ) - (m + 1), by omega⟩ else 0) = 0
  rw [if_neg (by omega)]

/-- **PURE HEADS ARE ALWAYS ISOTROPIC** — the form vanishes on every
head-supported function: each term `X_{head i} · X_{partner i}` reads its
partner factor as zero (the partner index is a tail coordinate).  (The
`quadIsTail` twin, `GSTQuadricPathJoined.lean:158`; the per-term recipe of
`quadricCone_eval_e_zero`, `GSTQuadricAnalytification.lean:87-99`.) -/
theorem quadIsHead (m : ℕ) {u : Fin (2 * m + 2) → ℂ}
    (hu : QuadHeadSupported m u) :
    MvPolynomial.aeval u (quadricForm m) = 0 := by
  have hterm : ∀ i : Fin (m + 1),
      MvPolynomial.aeval u ((X (quadHead m i) : quadRing m) * X (quadPartner m i)) = 0 := by
    intro i
    rw [map_mul (MvPolynomial.aeval u : quadRing m →ₐ[ℂ] ℂ),
      MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      hu (quadPartner m i) (quadPartner_gt m i), mul_zero]
  rw [quadricForm_eq m,
    map_sum (MvPolynomial.aeval u : quadRing m →ₐ[ℂ] ℂ)]
  exact Finset.sum_eq_zero fun i _ => hterm i

/-- **THE HEAD PADDING READS BACK** — at a head coordinate the padding
reads the function's value. -/
theorem quadHeadPad_head (m : ℕ) (u : Fin (m + 1) → ℂ) (i : Fin (m + 1)) :
    quadHeadPad m u (quadHead m i) = u i := by
  show (if h : ((quadHead m i : ℕ)) ≤ m then u ⟨((quadHead m i : ℕ)), by omega⟩ else 0) = u i
  rw [dif_pos (quadHead_le m i)]
  -- W31-R9 (:223 kill): the second rewrite asked kabstract to abstract
  -- `↑(quadHead m i)` under the membership proof's dependent type — the
  -- documented cure is closing by the Fin equality OUTSIDE the rewrite:
  -- `Fin.val_inj.mpr (quadHead_val m i) : quadHead m i = i` and the goal
  -- `u ⟨↑(quadHead m i), ⋯⟩ = u i` is closed by congrArg through Fin.eta.
  exact congrArg u (Fin.val_inj.mpr (quadHead_val m i))

/-- The head padding is nonzero for a nonzero function. -/
theorem quadHeadPad_ne_zero (m : ℕ) {u : Fin (m + 1) → ℂ} (hu : u ≠ 0) :
    quadHeadPad m u ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  intro hzero
  have hread : quadHeadPad m u (quadHead m i) = (0 : ℂ) := by
    rw [show quadHeadPad m u = (0 : Fin (2 * m + 2) → ℂ) from hzero]; rfl
  rw [quadHeadPad_head m u i] at hread
  exact hi hread

/-- The tail padding reads back at the tail index. -/
theorem quadTailPad_index (m : ℕ) (u : Fin (m + 1) → ℂ) (i : Fin (m + 1)) :
    quadTailPad m u (Fin.mk ((m + 1) + (i : ℕ)) (by omega)) = u i := by
  show (if m < ((m + 1) + (i : ℕ)) then
      u ⟨((m + 1) + (i : ℕ)) - (m + 1), by omega⟩ else 0) = u i
  rw [if_pos (by omega)]
  refine congrArg u (Fin.val_inj.mp ?_)
  show ((m + 1) + (i : ℕ)) - (m + 1) = (i : ℕ)
  omega

/-- The tail padding is nonzero for a nonzero function. -/
theorem quadTailPad_ne_zero (m : ℕ) {u : Fin (m + 1) → ℂ} (hu : u ≠ 0) :
    quadTailPad m u ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  intro hzero
  have hread : quadTailPad m u (Fin.mk ((m + 1) + (i : ℕ)) (by omega)) = (0 : ℂ) := by
    rw [show quadTailPad m u = (0 : Fin (2 * m + 2) → ℂ) from hzero]; rfl
  rw [quadTailPad_index m u i] at hread
  exact hi hread

/-- **THE PADDINGS COMMUTE WITH SCALING** — the ℂ*-action passes through. -/
theorem quadHeadPad_smul (m : ℕ) (c : ℂ) (u : Fin (m + 1) → ℂ) :
    quadHeadPad m (c • u) = c • quadHeadPad m u := by
  funext j
  by_cases hj : (j : ℕ) ≤ m
  · show (if h : (j : ℕ) ≤ m then (c • u) ⟨(j : ℕ), by omega⟩ else 0)
        = c • (if h : (j : ℕ) ≤ m then u ⟨(j : ℕ), by omega⟩ else 0)
    rw [dif_pos hj, dif_pos hj]
    show c * u ⟨(j : ℕ), by omega⟩ = c * u ⟨(j : ℕ), by omega⟩
    rfl
  · show (if h : (j : ℕ) ≤ m then (c • u) ⟨(j : ℕ), by omega⟩ else 0)
        = c • (if h : (j : ℕ) ≤ m then u ⟨(j : ℕ), by omega⟩ else 0)
    rw [dif_neg hj, dif_neg hj, smul_zero]

/-- The tail padding commutes with scaling. -/
theorem quadTailPad_smul (m : ℕ) (c : ℂ) (u : Fin (m + 1) → ℂ) :
    quadTailPad m (c • u) = c • quadTailPad m u := by
  funext j
  by_cases hj : m < (j : ℕ)
  · show (if m < (j : ℕ) then (c • u) ⟨(j : ℕ) - (m + 1), by omega⟩ else 0)
        = c • (if m < (j : ℕ) then u ⟨(j : ℕ) - (m + 1), by omega⟩ else 0)
    rw [if_pos hj, if_pos hj]
    show c * u ⟨(j : ℕ) - (m + 1), by omega⟩
        = c * u ⟨(j : ℕ) - (m + 1), by omega⟩
    rfl
  · show (if m < (j : ℕ) then (c • u) ⟨(j : ℕ) - (m + 1), by omega⟩ else 0)
        = c • (if m < (j : ℕ) then u ⟨(j : ℕ) - (m + 1), by omega⟩ else 0)
    rw [if_neg hj, if_neg hj, smul_zero]

/-- **THE A-RULING SECTION POINT** — the head padding of a projective cone
point is a genuine quadric cone point (pure heads are isotropic). -/
def quadRulingASectionPt (m : ℕ) (u : QuadricProjectiveCone m) : quadricCone m :=
  ⟨quadHeadPad m u.val, quadIsHead m (quadHeadPad_supported m u.val),
    quadHeadPad_ne_zero m u.property⟩

/-- **THE B-RULING SECTION POINT** — the mirror (pure tails are isotropic,
`quadIsTail`). -/
def quadRulingBSectionPt (m : ℕ) (u : QuadricProjectiveCone m) : quadricCone m :=
  ⟨quadTailPad m u.val, quadIsTail m (quadTailPad_supported m u.val),
    quadTailPad_ne_zero m u.property⟩

/-- **THE A-SECTION RESPECTS THE SETOIDS** — projective scaling induces
quadric scaling of the padded points. -/
theorem quadRulingASectionPt_respect (m : ℕ) (x y : QuadricProjectiveCone m)
    (hxy : quadProjectiveScaling m x y) :
    quadricScaling m (quadRulingASectionPt m x) (quadRulingASectionPt m y) := by
  obtain ⟨c, hc, hy⟩ := hxy
  refine ⟨c, hc, ?_⟩
  show quadHeadPad m y.val = c • quadHeadPad m x.val
  have h1 : quadHeadPad m y.val = quadHeadPad m (c • x.val) := by rw [hy]
  rw [h1, quadHeadPad_smul m c x.val]

/-- **THE B-SECTION RESPECTS THE SETOIDS** — the mirror. -/
theorem quadRulingBSectionPt_respect (m : ℕ) (x y : QuadricProjectiveCone m)
    (hxy : quadProjectiveScaling m x y) :
    quadricScaling m (quadRulingBSectionPt m x) (quadRulingBSectionPt m y) := by
  obtain ⟨c, hc, hy⟩ := hxy
  refine ⟨c, hc, ?_⟩
  show quadTailPad m y.val = c • quadTailPad m x.val
  have h1 : quadTailPad m y.val = quadTailPad m (c • x.val) := by rw [hy]
  rw [h1, quadTailPad_smul m c x.val]

/-- **THE PADDED POINTS ARE CONTINUOUS IN THE FUNCTION** — per-coordinate:
each read is either a coordinate of `u` or the constant zero. -/
theorem quadRulingASectionPt_continuous (m : ℕ) :
    Continuous (quadRulingASectionPt m) := by
  have hpad : Continuous (fun u : QuadricProjectiveCone m => quadHeadPad m u.val) := by
    refine continuous_pi fun j => ?_
    by_cases hj : (j : ℕ) ≤ m
    · show Continuous (fun u : QuadricProjectiveCone m =>
        (if h : (j : ℕ) ≤ m then u.val ⟨(j : ℕ), by omega⟩ else 0))
      -- W31-R9 (:327 kill): rw's kabstract cannot abstract the dite under
      -- the dependent membership proof (implicit-transparency ill-typedness,
      -- the CI note's own diagnosis); simp's dependency strategies can.
      simp only [dif_pos hj]
      exact continuous_subtype_val.comp (continuous_apply _)
    · show Continuous (fun u : QuadricProjectiveCone m =>
        (if h : (j : ℕ) ≤ m then u.val ⟨(j : ℕ), by omega⟩ else 0))
      simp only [dif_neg hj]
      exact continuous_const
  exact Continuous.subtype_mk hpad
    (fun u => ⟨quadIsHead m (quadHeadPad_supported m u.val),
      quadHeadPad_ne_zero m u.property⟩)

/-- The B-side continuity — the mirror. -/
theorem quadRulingBSectionPt_continuous (m : ℕ) :
    Continuous (quadRulingBSectionPt m) := by
  have hpad : Continuous (fun u : QuadricProjectiveCone m => quadTailPad m u.val) := by
    refine continuous_pi fun j => ?_
    by_cases hj : m < (j : ℕ)
    · show Continuous (fun u : QuadricProjectiveCone m =>
        (if m < (j : ℕ) then u.val ⟨(j : ℕ) - (m + 1), by omega⟩ else 0))
      simp only [if_pos hj]
      exact continuous_subtype_val.comp (continuous_apply _)
    · show Continuous (fun u : QuadricProjectiveCone m =>
        (if m < (j : ℕ) then u.val ⟨(j : ℕ) - (m + 1), by omega⟩ else 0))
      simp only [if_neg hj]
      exact continuous_const
  exact Continuous.subtype_mk hpad
    (fun u => ⟨quadIsTail m (quadTailPad_supported m u.val),
      quadTailPad_ne_zero m u.property⟩)

/-- **THE A-RULING SECTION** — the descended head embedding of the layer
into the quadric space (the ruling's cone-quotient map). -/
noncomputable def quadRulingASection (m : ℕ) :
    QuadricProjectiveSpace m → QuadricSpace m :=
  Quotient.lift (fun u => Quotient.mk (quadricConeSetoid m) (quadRulingASectionPt m u))
    (fun x y hxy => Quotient.sound (quadRulingASectionPt_respect m x y hxy))

/-- **THE B-RULING SECTION** — the mirror. -/
noncomputable def quadRulingBSection (m : ℕ) :
    QuadricProjectiveSpace m → QuadricSpace m :=
  Quotient.lift (fun u => Quotient.mk (quadricConeSetoid m) (quadRulingBSectionPt m u))
    (fun x y hxy => Quotient.sound (quadRulingBSectionPt_respect m x y hxy))

/-- The A-section computes at the chosen representative. -/
theorem quadRulingASection_mk (m : ℕ) (u : QuadricProjectiveCone m) :
    quadRulingASection m (Quotient.mk (quadProjectiveConeSetoid m) u) =
      Quotient.mk (quadricConeSetoid m) (quadRulingASectionPt m u) :=
  Quotient.lift_mk (fun w => Quotient.mk (quadricConeSetoid m) (quadRulingASectionPt m w))
    (fun x y hxy => Quotient.sound (quadRulingASectionPt_respect m x y hxy)) u

/-- The B-section computes at the chosen representative. -/
theorem quadRulingBSection_mk (m : ℕ) (u : QuadricProjectiveCone m) :
    quadRulingBSection m (Quotient.mk (quadProjectiveConeSetoid m) u) =
      Quotient.mk (quadricConeSetoid m) (quadRulingBSectionPt m u) :=
  Quotient.lift_mk (fun w => Quotient.mk (quadricConeSetoid m) (quadRulingBSectionPt m w))
    (fun x y hxy => Quotient.sound (quadRulingBSectionPt_respect m x y hxy)) u

/-- **THE A-SECTION IS CONTINUOUS** — the corpus's green descent lemma
(`Continuous.quotient_lift`, the `GSTProjectiveLineSphereBridge.lean:542-552`
pattern) at the composite class map. -/
theorem quadRulingASection_continuous (m : ℕ) :
    Continuous (quadRulingASection m) :=
  Continuous.quotient_lift
    ((quadMk_continuous m).comp (quadRulingASectionPt_continuous m))
    (fun x y hxy => Quotient.sound (quadRulingASectionPt_respect m x y hxy))

/-- **THE B-SECTION IS CONTINUOUS** — the mirror. -/
theorem quadRulingBSection_continuous (m : ℕ) :
    Continuous (quadRulingBSection m) :=
  Continuous.quotient_lift
    ((quadMk_continuous m).comp (quadRulingBSectionPt_continuous m))
    (fun x y hxy => Quotient.sound (quadRulingBSectionPt_respect m x y hxy))

/-- **THE A-RULING INCLUSION** — the section as a `TopCat` morphism of the
layer into the quadric space. -/
noncomputable def quadRulingAIncl (m : ℕ) :
    (quadProjectiveSpace m) ⟶ (quadricSpace m) :=
  TopCat.ofHom ⟨quadRulingASection m, quadRulingASection_continuous m⟩

/-- **THE B-RULING INCLUSION** — the mirror. -/
noncomputable def quadRulingBIncl (m : ℕ) :
    (quadProjectiveSpace m) ⟶ (quadricSpace m) :=
  TopCat.ofHom ⟨quadRulingBSection m, quadRulingBSection_continuous m⟩

/-- **THE TWO RULING IMAGES ARE DISJOINT** — a head-supported vector is
never ℂ*-proportional to a tail-supported one: read at the head witness
coordinate (the padding reads the function there, the tail padding reads
zero, and `c ≠ 0`).  The two rulings of the quadric are genuinely two
distinct subspaces — the first input of the middle-pair front. -/
theorem quadRulingASection_ne_quadRulingBSection (m : ℕ)
    (u v : QuadricProjectiveCone m) :
    quadRulingASection m (Quotient.mk (quadProjectiveConeSetoid m) u) ≠
      quadRulingBSection m (Quotient.mk (quadProjectiveConeSetoid m) v) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp u.property
  intro heq
  rw [quadRulingASection_mk m u, quadRulingBSection_mk m v] at heq
  obtain ⟨c, hc, hval⟩ := Quotient.exact heq
  -- read the scaling equation at the head coordinate of the witness
  have hreadL : quadTailPad m v.val (quadHead m i) = (0 : ℂ) := by
    show (if m < ((quadHead m i : ℕ)) then v.val ⟨((quadHead m i : ℕ)) - (m + 1), by omega⟩ else 0) = 0
    rw [if_neg (by have := quadHead_le m i; omega)]
  have hreadR : (c • quadHeadPad m u.val) (quadHead m i) = c * u.val i := by
    show c * quadHeadPad m u.val (quadHead m i) = c * u.val i
    rw [quadHeadPad_head m u.val i]
  have heqread : quadTailPad m v.val (quadHead m i)
      = (c • quadHeadPad m u.val) (quadHead m i) := congrFun hval (quadHead m i)
  have hzero : (0 : ℂ) = c * u.val i :=
    (hreadL.symm.trans heqread).trans hreadR
  have hcu : c * u.val i ≠ 0 := mul_ne_zero hc hi
  exact hcu hzero.symm

/-! ## §3 The two-open cover (the mass-ratio opens) -/

/-- **THE COORDINATE MASS** — the squared-modulus of one coordinate (the
`Complex.normSq` reading, built from the real and imaginary parts). -/
def quadCoordMass (z : ℂ) : ℝ := z.re * z.re + z.im * z.im

theorem quadCoordMass_eq (z : ℂ) : quadCoordMass z = Complex.normSq z := rfl

theorem quadCoordMass_nonneg (z : ℂ) : 0 ≤ quadCoordMass z :=
  add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)

theorem quadCoordMass_eq_zero (z : ℂ) : quadCoordMass z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 : z.re * z.re + z.im * z.im = 0 := h
    have hre : z.re * z.re = 0 := by
      have hnneg1 : 0 ≤ z.re * z.re := mul_self_nonneg z.re
      have hnneg2 : 0 ≤ z.im * z.im := mul_self_nonneg z.im
      linarith
    have him : z.im * z.im = 0 := by
      have hnneg1 : 0 ≤ z.re * z.re := mul_self_nonneg z.re
      have hnneg2 : 0 ≤ z.im * z.im := mul_self_nonneg z.im
      linarith
    rw [← sq] at hre him
    exact Complex.ext (sq_eq_zero_iff.mp hre) (sq_eq_zero_iff.mp him)
  · intro h
    rw [h]
    show (0 : ℂ).re * (0 : ℂ).re + (0 : ℂ).im * (0 : ℂ).im = 0
    norm_num

theorem quadCoordMass_smul (c z : ℂ) :
    quadCoordMass (c * z) = Complex.normSq c * quadCoordMass z := by
  rw [quadCoordMass_eq, quadCoordMass_eq, Complex.normSq_mul]

/-- **THE HEAD MASS** — the squared-modulus of the head coordinates. -/
def quadHeadMass (m : ℕ) (w : Fin (2 * m + 2) → ℂ) : ℝ :=
  ∑ i : Fin (m + 1), quadCoordMass (w (quadHead m i))

/-- **THE TAIL MASS** — the mirror (at the tail indices). -/
def quadTailMass (m : ℕ) (w : Fin (2 * m + 2) → ℂ) : ℝ :=
  ∑ i : Fin (m + 1), quadCoordMass (w (Fin.mk ((m + 1) + (i : ℕ)) (by omega)))

/-- **THE TOTAL MASS** — the squared-modulus of all coordinates. -/
def quadTotalMass (m : ℕ) (w : Fin (2 * m + 2) → ℂ) : ℝ :=
  ∑ j : Fin (2 * m + 2), quadCoordMass (w j)

theorem quadHeadMass_nonneg (m : ℕ) (w : Fin (2 * m + 2) → ℂ) :
    0 ≤ quadHeadMass m w :=
  Finset.sum_nonneg fun i _ => quadCoordMass_nonneg (w (quadHead m i))

theorem quadTailMass_nonneg (m : ℕ) (w : Fin (2 * m + 2) → ℂ) :
    0 ≤ quadTailMass m w :=
  Finset.sum_nonneg fun i _ => quadCoordMass_nonneg _

theorem quadTotalMass_nonneg (m : ℕ) (w : Fin (2 * m + 2) → ℂ) :
    0 ≤ quadTotalMass m w :=
  Finset.sum_nonneg fun j _ => quadCoordMass_nonneg (w j)

/-- **THE TOTAL MASS IS POSITIVE OFF THE ORIGIN** — a nonzero function has a
nonzero coordinate, hence a positive coordinate mass. -/
theorem quadTotalMass_pos (m : ℕ) {w : Fin (2 * m + 2) → ℂ} (hw : w ≠ 0) :
    0 < quadTotalMass m w := by
  by_contra hle
  have h0 : quadTotalMass m w = 0 :=
    le_antisymm (not_lt.mp hle) (quadTotalMass_nonneg m w)
  have hall : ∀ j ∈ Finset.univ, quadCoordMass (w j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => quadCoordMass_nonneg (w j))).mp h0
  have hwzero : w = 0 := by
    funext j
    exact (quadCoordMass_eq_zero _).mp (hall j (Finset.mem_univ j))
  exact hw hwzero

/-- **THE MASSES SCALE BY THE SQUARED MODULUS** — the ℂ*-action multiplies
every mass by `normSq c`. -/
theorem quadHeadMass_smul (m : ℕ) (c : ℂ) (w : Fin (2 * m + 2) → ℂ) :
    quadHeadMass m (c • w) = Complex.normSq c * quadHeadMass m w := by
  unfold quadHeadMass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => quadCoordMass_smul c (w (quadHead m i))

theorem quadTailMass_smul (m : ℕ) (c : ℂ) (w : Fin (2 * m + 2) → ℂ) :
    quadTailMass m (c • w) = Complex.normSq c * quadTailMass m w := by
  unfold quadTailMass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => quadCoordMass_smul c _

theorem quadTotalMass_smul (m : ℕ) (c : ℂ) (w : Fin (2 * m + 2) → ℂ) :
    quadTotalMass m (c • w) = Complex.normSq c * quadTotalMass m w := by
  unfold quadTotalMass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => quadCoordMass_smul c (w j)

/-- **THE HEAD RATIO** — the head-mass share of the total mass (the
scaling-invariant head/tail balance of a cone point). -/
def quadHeadRatio (m : ℕ) (x : quadricCone m) : ℝ :=
  quadHeadMass m x.val / quadTotalMass m x.val

/-- **THE TAIL RATIO** — the mirror. -/
def quadTailRatio (m : ℕ) (x : quadricCone m) : ℝ :=
  quadTailMass m x.val / quadTotalMass m x.val

/-- **THE HEAD RATIO RESPECTS THE SETOID** — the ratio is a ℂ*-line
invariant. -/
theorem quadHeadRatio_respect (m : ℕ) (x y : quadricCone m)
    (hxy : quadricScaling m x y) :
    quadHeadRatio m x = quadHeadRatio m y := by
  obtain ⟨c, hc, hy⟩ := hxy
  have hne : Complex.normSq c ≠ 0 := by
    intro hzero
    exact hc ((quadCoordMass_eq_zero c).mp (hzero ▸ (quadCoordMass_eq c).symm))
  show quadHeadMass m x.val / quadTotalMass m x.val
      = quadHeadMass m y.val / quadTotalMass m y.val
  rw [hy]
  have h1 := quadHeadMass_smul m c x.val
  have h2 := quadTotalMass_smul m c x.val
  rw [h1, h2, mul_div_mul_left _ _ hne]

/-- **THE TAIL RATIO RESPECTS THE SETOID** — the mirror. -/
theorem quadTailRatio_respect (m : ℕ) (x y : quadricCone m)
    (hxy : quadricScaling m x y) :
    quadTailRatio m x = quadTailRatio m y := by
  obtain ⟨c, hc, hy⟩ := hxy
  have hne : Complex.normSq c ≠ 0 := by
    intro hzero
    exact hc ((quadCoordMass_eq_zero c).mp (hzero ▸ (quadCoordMass_eq c).symm))
  show quadTailMass m x.val / quadTotalMass m x.val
      = quadTailMass m y.val / quadTotalMass m y.val
  rw [hy]
  have h1 := quadTailMass_smul m c x.val
  have h2 := quadTotalMass_smul m c x.val
  rw [h1, h2, mul_div_mul_left _ _ hne]

/-- **THE RATIO'S COORDINATE-READ CONTINUITY** — the coordinate mass is
continuous in the cone point. -/
theorem quadCoordMass_read_continuous (m : ℕ) (j : Fin (2 * m + 2)) :
    Continuous (fun x : quadricCone m => quadCoordMass (x.val j)) := by
  have happl : Continuous (fun w : Fin (2 * m + 2) → ℂ => w j) := continuous_apply j
  have hread : Continuous (fun x : quadricCone m => x.val j) :=
    happl.comp continuous_subtype_val
  have hre : Continuous (fun x : quadricCone m => (x.val j).re) :=
    Complex.continuous_re.comp hread
  have him : Continuous (fun x : quadricCone m => (x.val j).im) :=
    Complex.continuous_im.comp hread
  exact (hre.mul hre).add (him.mul him)

/-- **THE HEAD RATIO IS CONTINUOUS** — a quotient of finite sums of
coordinate masses with positive denominator. -/
theorem quadHeadRatio_continuous (m : ℕ) : Continuous (quadHeadRatio m) := by
  have hnum : Continuous (fun x : quadricCone m => quadHeadMass m x.val) :=
    continuous_finset_sum Finset.univ fun i _ =>
      quadCoordMass_read_continuous m (quadHead m i)
  have hden : Continuous (fun x : quadricCone m => quadTotalMass m x.val) :=
    continuous_finset_sum Finset.univ fun j _ => quadCoordMass_read_continuous m j
  exact Continuous.div hnum hden
    (fun x => (quadTotalMass_pos m x.property.2).ne')

/-- **THE TAIL RATIO IS CONTINUOUS** — the mirror. -/
theorem quadTailRatio_continuous (m : ℕ) : Continuous (quadTailRatio m) := by
  have hnum : Continuous (fun x : quadricCone m => quadTailMass m x.val) :=
    continuous_finset_sum Finset.univ fun i _ =>
      quadCoordMass_read_continuous m (Fin.mk ((m + 1) + (i : ℕ)) (by omega))
  have hden : Continuous (fun x : quadricCone m => quadTotalMass m x.val) :=
    continuous_finset_sum Finset.univ fun j _ => quadCoordMass_read_continuous m j
  exact Continuous.div hnum hden
    (fun x => (quadTotalMass_pos m x.property.2).ne')

/-- **THE DESCENDED HEAD RATIO** — the ℂ*-line invariant on the quadric
space. -/
noncomputable def quadHeadRatioQuot (m : ℕ) : QuadricSpace m → ℝ :=
  Quotient.lift (quadHeadRatio m) (quadHeadRatio_respect m)

/-- **THE DESCENDED TAIL RATIO** — the mirror. -/
noncomputable def quadTailRatioQuot (m : ℕ) : QuadricSpace m → ℝ :=
  Quotient.lift (quadTailRatio m) (quadTailRatio_respect m)

/-- The descended head ratio computes at the chosen representative. -/
theorem quadHeadRatioQuot_mk (m : ℕ) (x : quadricCone m) :
    quadHeadRatioQuot m (Quotient.mk (quadricConeSetoid m) x)
      = quadHeadRatio m x :=
  Quotient.lift_mk (quadHeadRatio m) (quadHeadRatio_respect m) x

/-- The descended tail ratio computes at the chosen representative. -/
theorem quadTailRatioQuot_mk (m : ℕ) (x : quadricCone m) :
    quadTailRatioQuot m (Quotient.mk (quadricConeSetoid m) x)
      = quadTailRatio m x :=
  Quotient.lift_mk (quadTailRatio m) (quadTailRatio_respect m) x

/-- **THE DESCENDED HEAD RATIO IS CONTINUOUS** — the green descent lemma at
the cone-level ratio. -/
theorem quadHeadRatioQuot_continuous (m : ℕ) :
    Continuous (quadHeadRatioQuot m) :=
  Continuous.quotient_lift (quadHeadRatio_continuous m) (quadHeadRatio_respect m)

/-- **THE DESCENDED TAIL RATIO IS CONTINUOUS** — the mirror. -/
theorem quadTailRatioQuot_continuous (m : ℕ) :
    Continuous (quadTailRatioQuot m) :=
  Continuous.quotient_lift (quadTailRatio_continuous m) (quadTailRatio_respect m)

/-- **THE HEAD RATIO'S POSITIVITY LOCUS** — positive head mass ⟺ a nonzero
head part. -/
theorem quadHeadRatio_pos_iff (m : ℕ) (x : quadricCone m) :
    0 < quadHeadRatio m x ↔ quadHeadPart m x.val ≠ 0 := by
  constructor
  · intro hpos hzero
    have hmass : quadHeadMass m x.val = 0 := by
      unfold quadHeadMass
      refine (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => quadCoordMass_nonneg _)).mpr fun i _ => ?_
      have hread : x.val (quadHead m i) = 0 := by
        have hif : (quadHeadPart m x.val) (quadHead m i) = x.val (quadHead m i) := by
          show (if (quadHead m i : ℕ) ≤ m then x.val (quadHead m i) else 0)
              = x.val (quadHead m i)
          rw [if_pos (quadHead_le m i)]
        have h := congrFun hzero (quadHead m i)
        rw [hif] at h
        simpa using h
      rw [hread, quadCoordMass_eq_zero]
    have hratio : quadHeadRatio m x = 0 := by
      show quadHeadMass m x.val / quadTotalMass m x.val = 0
      rw [hmass, zero_div]
    linarith
  · intro hne
    have hpos : 0 < quadTotalMass m x.val := quadTotalMass_pos m x.property.2
    have hnneg : 0 ≤ quadHeadMass m x.val := quadHeadMass_nonneg m x.val
    by_contra hle
    have h0 : quadHeadMass m x.val = 0 := by
      have hdiv : quadHeadMass m x.val / quadTotalMass m x.val ≤ 0 :=
        not_lt.mp hle
      -- W31-R9 (:665 kill): `div_le_zero_iff` does not exist at this pin;
      -- the extraction `a / b ≤ 0 → a ≤ 0` (0 < b) by contradiction on the
      -- canonical `div_pos` — zero name-gambling, all stable tokens.
      have hle0 : quadHeadMass m x.val ≤ 0 := by
        by_contra hcontr
        push_neg at hcontr
        exact absurd (div_pos hcontr hpos) (not_lt.2 hdiv)
      exact le_antisymm hle0 hnneg
    -- the head part vanishes
    apply hne
    have hall : ∀ i ∈ Finset.univ, quadCoordMass (x.val (quadHead m i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => quadCoordMass_nonneg _)).mp (by
          show (∑ i : Fin (m + 1), quadCoordMass (x.val (quadHead m i))) = 0
          exact h0)
    have hzero : quadHeadPart m x.val = 0 := by
      funext j
      show (if (j : ℕ) ≤ m then x.val j else 0) = 0
      by_cases hj : (j : ℕ) ≤ m
      · rw [if_pos hj]
        -- W31-R9 (:680 kill): the head index must be INLINE — a `have`
        -- index is opaque, so `Fin.ext (quadHead_val m i)`'s `↑i` cannot
        -- be read back as `↑j`; the inline literal iota-reduces.
        have hjj : (quadHead m (⟨(j : ℕ), hj⟩ : Fin (m + 1)) : Fin (2 * m + 2)) = j :=
          Fin.val_inj.mpr (quadHead_val m ⟨(j : ℕ), hj⟩)
        rw [← hjj]
        exact (quadCoordMass_eq_zero _).mp (hall ⟨(j : ℕ), hj⟩ (Finset.mem_univ _))
      · rw [if_neg hj]
    exact hzero

/-- **THE TAIL RATIO'S POSITIVITY LOCUS** — the mirror. -/
theorem quadTailRatio_pos_iff (m : ℕ) (x : quadricCone m) :
    0 < quadTailRatio m x ↔ quadTailPart m x.val ≠ 0 := by
  constructor
  · intro hpos hzero
    have hmass : quadTailMass m x.val = 0 := by
      unfold quadTailMass
      refine (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => quadCoordMass_nonneg _)).mpr fun i _ => ?_
      -- W31-R9 (:697/:703 kill): the tail index must be INLINE at every
      -- read site — the opaque `have kidx` blocked the delta-beta-iota
      -- defeq checks of both `show`s (the CI's own not-defeq displays).
      have hmem : (m + 1) + (i : ℕ) < 2 * m + 2 := by omega
      have hif : (quadTailPart m x.val)
          (Fin.mk ((m + 1) + (i : ℕ)) hmem) =
          x.val (Fin.mk ((m + 1) + (i : ℕ)) hmem) := by
        show (if m < ((m + 1) + (i : ℕ)) then
            x.val (Fin.mk ((m + 1) + (i : ℕ)) hmem) else 0) =
          x.val (Fin.mk ((m + 1) + (i : ℕ)) hmem)
        rw [if_pos (by omega)]
      have hread : x.val (Fin.mk ((m + 1) + (i : ℕ)) hmem) = 0 := by
        have h := congrFun hzero (Fin.mk ((m + 1) + (i : ℕ)) hmem)
        rw [hif] at h
        simpa using h
      show quadCoordMass (x.val (Fin.mk ((m + 1) + (i : ℕ)) hmem)) = 0
      rw [hread, quadCoordMass_eq_zero]
    have hratio : quadTailRatio m x = 0 := by
      show quadTailMass m x.val / quadTotalMass m x.val = 0
      rw [hmass, zero_div]
    linarith
  · intro hne
    have hpos : 0 < quadTotalMass m x.val := quadTotalMass_pos m x.property.2
    have hnneg : 0 ≤ quadTailMass m x.val := quadTailMass_nonneg m x.val
    by_contra hle
    have h0 : quadTailMass m x.val = 0 := by
      have hdiv : quadTailMass m x.val / quadTotalMass m x.val ≤ 0 :=
        not_lt.mp hle
      have hle0 : quadTailMass m x.val ≤ 0 := by
        by_contra hcontr
        push_neg at hcontr
        exact absurd (div_pos hcontr hpos) (not_lt.2 hdiv)
      exact le_antisymm hle0 hnneg
    apply hne
    have hall : ∀ i : Fin (m + 1),
        quadCoordMass (x.val (Fin.mk ((m + 1) + (i : ℕ)) (by omega))) = 0 := by
      intro i
      have hsum : (∑ i : Fin (m + 1),
          quadCoordMass (x.val (Fin.mk ((m + 1) + (i : ℕ)) (by omega)))) = 0 := h0
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => quadCoordMass_nonneg _)).mp hsum i (Finset.mem_univ i)
    have hzero : quadTailPart m x.val = 0 := by
      funext j
      show (if m < (j : ℕ) then x.val j else 0) = 0
      by_cases hj : m < (j : ℕ)
      · rw [if_pos hj]
        -- W31-R9 (:734/:737 kill): both indices INLINE — the opaque `have`
        -- indices blocked the show's defeq and left a stale membership
        -- application; the inline literals iota-reduce and `hall` takes
        -- its index directly (the pointwise form, no membership arg).
        have hmem : (m + 1) + ((j : ℕ) - (m + 1)) < 2 * m + 2 := by omega
        have hjj : (Fin.mk ((m + 1) + ((j : ℕ) - (m + 1))) hmem : Fin (2 * m + 2)) = j := by
          apply Fin.val_inj.mpr
          show ((m + 1) + ((j : ℕ) - (m + 1))) = (j : ℕ)
          omega
        rw [← hjj]
        exact (quadCoordMass_eq_zero _).mp (hall ⟨(j : ℕ) - (m + 1), by omega⟩)
      · rw [if_neg hj]
    exact hzero

/-- **THE HEAD CARRIER** — the classes with positive head ratio (the
head-nonzero locus of the quadric space). -/
def quadHeadCarrier (m : ℕ) : Set (QuadricSpace m) :=
  quadHeadRatioQuot m ⁻¹' Set.Ioi 0

/-- **THE TAIL CARRIER** — the mirror. -/
def quadTailCarrier (m : ℕ) : Set (QuadricSpace m) :=
  quadTailRatioQuot m ⁻¹' Set.Ioi 0

/-- The head carrier's membership computes at the chosen representative. -/
theorem quadHeadCarrier_mk (m : ℕ) (x : quadricCone m) :
    Quotient.mk (quadricConeSetoid m) x ∈ quadHeadCarrier m ↔
      quadHeadPart m x.val ≠ 0 := by
  show (0 : ℝ) < quadHeadRatioQuot m (Quotient.mk (quadricConeSetoid m) x) ↔ _
  rw [quadHeadRatioQuot_mk m x]
  exact quadHeadRatio_pos_iff m x

/-- The tail carrier's membership computes at the chosen representative. -/
theorem quadTailCarrier_mk (m : ℕ) (x : quadricCone m) :
    Quotient.mk (quadricConeSetoid m) x ∈ quadTailCarrier m ↔
      quadTailPart m x.val ≠ 0 := by
  show (0 : ℝ) < quadTailRatioQuot m (Quotient.mk (quadricConeSetoid m) x) ↔ _
  rw [quadTailRatioQuot_mk m x]
  exact quadTailRatio_pos_iff m x

/-- **THE HEAD CARRIER IS OPEN** — the preimage of the positive-ray open
under the continuous descended ratio. -/
theorem isOpen_quadHeadCarrier (m : ℕ) : IsOpen (quadHeadCarrier m) :=
  (quadHeadRatioQuot_continuous m).isOpen_preimage _ isOpen_Ioi

/-- **THE TAIL CARRIER IS OPEN** — the mirror. -/
theorem isOpen_quadTailCarrier (m : ℕ) : IsOpen (quadTailCarrier m) :=
  (quadTailRatioQuot_continuous m).isOpen_preimage _ isOpen_Ioi

/-- **THE HEAD OPEN PIECE** — the head-nonzero open of the quadric space. -/
def quadHeadOpen (m : ℕ) : TopologicalSpace.Opens (quadricSpace m) :=
  ⟨quadHeadCarrier m, isOpen_quadHeadCarrier m⟩

/-- **THE TAIL OPEN PIECE** — the mirror. -/
def quadTailOpen (m : ℕ) : TopologicalSpace.Opens (quadricSpace m) :=
  ⟨quadTailCarrier m, isOpen_quadTailCarrier m⟩

/-- **THE COVER LEMMA (SET LEVEL)** — every class has a nonzero head part or
a nonzero tail part: a nonzero cone point has a nonzero coordinate, and the
head/tail split partitions the coordinates. -/
theorem quadHeadTail_carriers (m : ℕ) :
    quadHeadCarrier m ∪ quadTailCarrier m = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro q
  refine Quotient.inductionOn q fun x => ?_
  by_cases hh : quadHeadPart m x.val = 0
  · right
    have htail : quadTailPart m x.val ≠ 0 := by
      intro hzero
      have hboth : quadHeadPart m x.val + quadTailPart m x.val = 0 := by
        rw [hh, hzero, add_zero]
      have hsplit : quadHeadPart m x.val + quadTailPart m x.val = x.val :=
        quadHead_add_tail m x.val
      rw [hboth] at hsplit
      exact x.property.2 hsplit.symm
    exact (quadTailCarrier_mk m x).mpr htail
  · left
    exact (quadHeadCarrier_mk m x).mpr hh

/-- **THE TWO-OPEN COVER** — the head and tail opens cover the quadric space
(the vendored `upperOpens_sup_lowerOpens` receipt shape,
`SphereHomologyMVStep.lean:313-315`). -/
theorem quadHeadOpen_sup (m : ℕ) :
    quadHeadOpen m ⊔ quadTailOpen m = ⊤ := by
  have hset : ((quadHeadCarrier m : Set ↥(quadricSpace m))
      ∪ (quadTailCarrier m : Set ↥(quadricSpace m))) = Set.univ :=
    quadHeadTail_carriers m
  apply TopologicalSpace.Opens.ext
  -- W31-R9 (:814 kill): `simpa` unfolded the two sides differently (the
  -- goal kept the Opens-literal coes, the term reached the preimage
  -- forms) — the one-step `show` bridge lands the goal directly on
  -- `hset`'s carrier form (defeq via Opens.sup_coe/top_coe, both rfl).
  show ((quadHeadCarrier m : Set ↥(quadricSpace m))
      ∪ (quadTailCarrier m : Set ↥(quadricSpace m))) = Set.univ
  exact hset

/-- **THE MV-READINESS RECEIPTS** — the vendored Mayer–Vietoris engine
consumes the cover exactly: the small-chain short exact sequence of the
two-open cover is a `ShortComplex` fact at the quadric space, at every
`m`. -/
theorem quadCover_mvShortExact (m : ℕ) :
    (mvShortComplex ℚ (quadHeadOpen m) (quadTailOpen m)
      (quadHeadOpen_sup m)).ShortExact :=
  mvShortComplex_shortExact ℚ (quadHeadOpen m) (quadTailOpen m)
    (quadHeadOpen_sup m)

theorem quadCover_twoSetCover_memU (m : ℕ) :
    ((quadHeadOpen m : Set (quadricSpace m)) ∈
      (twoSetCover (quadHeadOpen m) (quadTailOpen m)
        (quadHeadOpen_sup m)).sets) :=
  twoSetCover_memU (quadHeadOpen m) (quadTailOpen m) (quadHeadOpen_sup m)

theorem quadCover_twoSetCover_memV (m : ℕ) :
    ((quadTailOpen m : Set (quadricSpace m)) ∈
      (twoSetCover (quadHeadOpen m) (quadTailOpen m)
        (quadHeadOpen_sup m)).sets) :=
  twoSetCover_memV (quadHeadOpen m) (quadTailOpen m) (quadHeadOpen_sup m)

/-! ## §4 The slides (the per-point deformation data) -/

/-- **THE HEAD-SIDED POLARIZED IDENTITY** — the twin of `quadPolarized` with
the scalar on the tail factor: for `u` head-supported and `w`
tail-supported, the form reads on `u + t • w` as `t` times the
cross-pairing. -/
theorem quadPolarizedHead (m : ℕ) {u w : Fin (2 * m + 2) → ℂ}
    (hu : QuadHeadSupported m u) (hw : QuadTailSupported m w) (t : ℂ) :
    MvPolynomial.aeval (u + t • w) (quadricForm m)
      = t * quadPair m u w := by
  have hterm : ∀ i : Fin (m + 1),
      MvPolynomial.aeval (u + t • w)
        ((X (quadHead m i) : quadRing m) * X (quadPartner m i))
        = t * (u (quadHead m i) * w (quadPartner m i)) := by
    intro i
    rw [map_mul (MvPolynomial.aeval (u + t • w) : quadRing m →ₐ[ℂ] ℂ),
      MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    have h1 : (u + t • w) (quadHead m i) = u (quadHead m i) := by
      show u (quadHead m i) + t * w (quadHead m i) = u (quadHead m i)
      rw [hw _ (quadHead_le m i), mul_zero, add_zero]
    have h2 : (u + t • w) (quadPartner m i) = t * w (quadPartner m i) := by
      show u (quadPartner m i) + t * w (quadPartner m i) = t * w (quadPartner m i)
      rw [hu _ (quadPartner_gt m i), zero_add]
    rw [h1, h2]
    ring
  calc MvPolynomial.aeval (u + t • w) (quadricForm m)
      = ∑ i : Fin (m + 1), MvPolynomial.aeval (u + t • w)
          ((X (quadHead m i) : quadRing m) * X (quadPartner m i)) := by
        rw [quadricForm_eq m,
          map_sum (MvPolynomial.aeval (u + t • w) : quadRing m →ₐ[ℂ] ℂ)]
    _ = t * quadPair m u w := by
        show ∑ i : Fin (m + 1), MvPolynomial.aeval (u + t • w)
            ((X (quadHead m i) : quadRing m) * X (quadPartner m i))
          = t * ∑ i : Fin (m + 1), u (quadHead m i) * w (quadPartner m i)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => hterm i

/-- **THE CROSS-PAIRING OF A CONE POINT'S SPLIT VANISHES** — the polarized
identity at `t = 1` reads the cone point's own isotropy. -/
theorem quadPair_head_tail_cone (m : ℕ) (x : quadricCone m) :
    quadPair m (quadHeadPart m x.val) (quadTailPart m x.val) = 0 := by
  have hu : QuadHeadSupported m (quadHeadPart m x.val) :=
    quadHeadPart_supported m x.val
  have hw : QuadTailSupported m (quadTailPart m x.val) :=
    quadTailPart_supported m x.val
  have hp := quadPolarized m hu hw (1 : ℂ)
  have hsplit : (1 : ℂ) • quadHeadPart m x.val + quadTailPart m x.val = x.val := by
    rw [one_smul]
    exact quadHead_add_tail m x.val
  rw [hsplit, x.property.1, one_mul] at hp
  exact hp.symm

/-- **THE SEGMENT SCALAR-SUM IDENTITY** — the affine sum of `1` and `t`
(the G2 `habof` receipt, `GSTQuadricPathJoined.lean:655-660`). -/
theorem quadSlide_abof (m : ℕ) (t : I) :
    Complex.ofReal (1 - (t : ℝ)) + Complex.ofReal (t : ℝ) = 1 := by
  rw [← Complex.ofReal_add]
  have hsum1 : (1 - (t : ℝ)) + (t : ℝ) = 1 := by ring
  rw [hsum1, Complex.ofReal_one]

/-- **THE SLIDE SEGMENT** — the tail-scaling segment from the head part to
the cone point (the G2 affine segment at the head/tail split). -/
def quadSlideSeg (m : ℕ) (x : quadricCone m) (t : I) : Fin (2 * m + 2) → ℂ :=
  quadSeg m (quadHeadPart m x.val) x.val t

/-- **THE SLIDE SEGMENT'S SPLIT FORM** — the segment is the head part plus
the `t`-scaled tail part. -/
theorem quadSlideSeg_eq (m : ℕ) (x : quadricCone m) (t : I) :
    quadSlideSeg m x t
      = quadHeadPart m x.val + Complex.ofReal (t : ℝ) • quadTailPart m x.val := by
  funext j
  show Complex.ofReal (1 - (t : ℝ)) * quadHeadPart m x.val j
      + Complex.ofReal (t : ℝ) * x.val j
    = quadHeadPart m x.val j + Complex.ofReal (t : ℝ) * quadTailPart m x.val j
  have hsplit : x.val j = quadHeadPart m x.val j + quadTailPart m x.val j :=
    congrFun (quadHead_add_tail m x.val).symm j
  rw [hsplit]
  linear_combination (quadHeadPart m x.val j) * quadSlide_abof m t

/-- **THE SLIDE STAYS IN THE CONE** — every segment point is isotropic (the
head-sided polarized identity at the split, the cross-pairing zero). -/
theorem quadSlide_isotropic (m : ℕ) (x : quadricCone m) (t : I) :
    MvPolynomial.aeval (quadSlideSeg m x t) (quadricForm m) = 0 := by
  have hu : QuadHeadSupported m (quadHeadPart m x.val) :=
    quadHeadPart_supported m x.val
  -- W31-R9 (:931 kill): the slide's equation carries the tail factor as
  -- `ofReal ↑t • quadTailPart` (a SINGLE smul) — `quadPolarizedHead` must
  -- fire at the PLAIN tail part with the scalar `ofReal ↑t` explicit,
  -- matching the twin `quadPair_head_tail_cone`'s own hu/hw pattern
  -- (:879-882); the smul-tail `hwt` forced the unmatchable double-smul
  -- pattern `?t • ↑↑t • quadTailPart`.
  have hwt : QuadTailSupported m (quadTailPart m x.val) :=
    quadTailPart_supported m x.val
  rw [quadSlideSeg_eq m x t, quadPolarizedHead m hu hwt (Complex.ofReal (t : ℝ)),
    quadPair_head_tail_cone m x, mul_zero]

/-- **THE SLIDE NEVER HITS ZERO** — the head coordinates persist along the
segment (at the head witness coordinate the segment reads the head part's
own value). -/
theorem quadSlide_ne_zero (m : ℕ) (x : quadricCone m)
    (hx : quadHeadPart m x.val ≠ 0) (t : I) :
    quadSlideSeg m x t ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have hjhead : (j : ℕ) ≤ m := by
    by_contra hcon
    exact hj (quadHeadPart_supported m x.val j (by omega))
  have htailzero : quadTailPart m x.val j = 0 := by
    show (if m < (j : ℕ) then x.val j else 0) = 0
    rw [if_neg (by omega)]
  have hread : quadSlideSeg m x t j = quadHeadPart m x.val j := by
    show Complex.ofReal (1 - (t : ℝ)) * quadHeadPart m x.val j
        + Complex.ofReal (t : ℝ) * x.val j
      = quadHeadPart m x.val j
    have hsplit : x.val j = quadHeadPart m x.val j + quadTailPart m x.val j :=
      congrFun (quadHead_add_tail m x.val).symm j
    rw [hsplit, htailzero, add_zero]
    linear_combination (quadHeadPart m x.val j) * quadSlide_abof m t
  intro hzero
  have hzero' : quadSlideSeg m x t j = (0 : ℂ) := by
    rw [show quadSlideSeg m x t = (0 : Fin (2 * m + 2) → ℂ) from hzero]; rfl
  rw [hread] at hzero'
  exact hj hzero'

/-- **THE SLIDE'S HEAD ENDPOINT** — at `t = 0` the segment is the head part
(the `quadSeg_zero` receipt). -/
theorem quadSlideSeg_zero (m : ℕ) (x : quadricCone m) :
    quadSlideSeg m x 0 = quadHeadPart m x.val :=
  quadSeg_zero m (quadHeadPart m x.val) x.val

/-- **THE SLIDE'S OWN ENDPOINT** — at `t = 1` the segment is the cone point
(the `quadSeg_one` receipt). -/
theorem quadSlideSeg_one (m : ℕ) (x : quadricCone m) :
    quadSlideSeg m x 1 = x.val :=
  quadSeg_one m (quadHeadPart m x.val) x.val

/-- **THE HEAD-RESTRICTION** — the head coordinates of an ambient function,
read as a `Fin (m+1)`-function. -/
def quadHeadRestrict (m : ℕ) (w : Fin (2 * m + 2) → ℂ) : Fin (m + 1) → ℂ :=
  fun i => w (quadHead m i)

/-- **THE PAD-RESTRICT ROUNDTRIP** — padding the head restriction of the
head part returns the head part. -/
theorem quadHeadPad_restrict (m : ℕ) (x : quadricCone m) :
    quadHeadPad m (quadHeadRestrict m (quadHeadPart m x.val))
      = quadHeadPart m x.val := by
  funext j
  show (if h : (j : ℕ) ≤ m then quadHeadPart m x.val (quadHead m ⟨(j : ℕ), by omega⟩) else 0)
    = quadHeadPart m x.val j
  by_cases hj : (j : ℕ) ≤ m
  · rw [dif_pos hj]
    -- W31-R9 (:990/:991 kill): the head index INLINE — the opaque `have i`
    -- made both `Fin.ext`'s argument and the `show` un-elaborable.
    have hcast : (quadHead m (⟨(j : ℕ), hj⟩ : Fin (m + 1)) : Fin (2 * m + 2)) = j :=
      Fin.val_inj.mpr (quadHead_val m ⟨(j : ℕ), hj⟩)
    show quadHeadPart m x.val (quadHead m ⟨(j : ℕ), hj⟩) = quadHeadPart m x.val j
    rw [hcast]
  · rw [dif_neg hj]
    show (0 : ℂ) = (if (j : ℕ) ≤ m then x.val j else 0)
    rw [if_neg hj]

/-- **THE RESTRICT IS NONZERO ON NONZERO HEAD PARTS.** -/
theorem quadHeadRestrict_ne_zero (m : ℕ) {w : Fin (2 * m + 2) → ℂ}
    (hws : QuadHeadSupported m w) (hw : w ≠ 0) :
    quadHeadRestrict m w ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  have hjhead : (j : ℕ) ≤ m := by
    by_contra hcon
    exact hj (hws j (by omega))
  intro hzero
  -- W31-R9 (:1011 kill): the same inline-index discipline — the read and
  -- the cast both at the literal `⟨↑j, _⟩`, so the cast rewrites the
  -- function application itself, never an opaque local.
  have hread : quadHeadRestrict m w (⟨(j : ℕ), by omega⟩ : Fin (m + 1)) = (0 : ℂ) := by
    rw [show quadHeadRestrict m w = (0 : Fin (m + 1) → ℂ) from hzero]; rfl
  have hread' : w (quadHead m (⟨(j : ℕ), by omega⟩ : Fin (m + 1))) = (0 : ℂ) := hread
  have hcast : (quadHead m (⟨(j : ℕ), by omega⟩ : Fin (m + 1)) : Fin (2 * m + 2)) = j :=
    Fin.val_inj.mpr (quadHead_val m ⟨(j : ℕ), by omega⟩)
  rw [hcast] at hread'
  exact hj hread'

/-- **THE HEAD-DEFORMATION CONE PATH** — the slide as a cone path from the
head-supported point to the cone point (the G2 `quadConeSegPath` recipe at
the slide's isotropy and nonzero families). -/
noncomputable def quadSlideConePath (m : ℕ) (x : quadricCone m)
    (hx : quadHeadPart m x.val ≠ 0) :
    Path (⟨quadHeadPart m x.val,
      quadIsHead m (quadHeadPart_supported m x.val), hx⟩ : quadricCone m) x :=
  quadConeSegPath m (a :=
    ⟨quadHeadPart m x.val, quadIsHead m (quadHeadPart_supported m x.val), hx⟩)
    (b := x)
    (fun t => quadSlide_isotropic m x t)
    (fun t => quadSlide_ne_zero m x hx t)

/-- **THE HEAD-DEFORMATION QUOTIENT PATH** — the slide's class path in the
quadric space (the G2 `quadQuotPath` recipe). -/
noncomputable def quadSlidePath (m : ℕ) (x : quadricCone m)
    (hx : quadHeadPart m x.val ≠ 0) :
    Path (Quotient.mk (quadricConeSetoid m)
      ⟨quadHeadPart m x.val, quadIsHead m (quadHeadPart_supported m x.val), hx⟩)
      (Quotient.mk (quadricConeSetoid m) x) :=
  (quadSlideConePath m x hx).map (quadMk_continuous m)

/-- **THE SLIDE'S SOURCE IS THE RULING SECTION** — the head-supported
endpoint of every slide path IS the A-ruling section at the head
restriction's class: the deformation lands exactly on the ruling layer. -/
theorem quadSlidePath_source_eq (m : ℕ) (x : quadricCone m)
    (hx : quadHeadPart m x.val ≠ 0) :
    Quotient.mk (quadricConeSetoid m)
      ⟨quadHeadPart m x.val, quadIsHead m (quadHeadPart_supported m x.val), hx⟩
      = quadRulingASection m (Quotient.mk (quadProjectiveConeSetoid m)
        ⟨quadHeadRestrict m (quadHeadPart m x.val),
          quadHeadRestrict_ne_zero m (quadHeadPart_supported m x.val) hx⟩) := by
  have hpt : quadRulingASectionPt m
      ⟨quadHeadRestrict m (quadHeadPart m x.val),
        quadHeadRestrict_ne_zero m (quadHeadPart_supported m x.val) hx⟩
      = ⟨quadHeadPart m x.val,
        quadIsHead m (quadHeadPart_supported m x.val), hx⟩ :=
    Subtype.ext (quadHeadPad_restrict m x)
  calc Quotient.mk (quadricConeSetoid m)
      (⟨quadHeadPart m x.val, quadIsHead m (quadHeadPart_supported m x.val), hx⟩ : quadricCone m)
      = Quotient.mk (quadricConeSetoid m)
        (quadRulingASectionPt m ⟨quadHeadRestrict m (quadHeadPart m x.val),
          quadHeadRestrict_ne_zero m (quadHeadPart_supported m x.val) hx⟩) :=
        congrArg (Quotient.mk (quadricConeSetoid m)) hpt.symm
    _ = quadRulingASection m (Quotient.mk (quadProjectiveConeSetoid m)
        ⟨quadHeadRestrict m (quadHeadPart m x.val),
          quadHeadRestrict_ne_zero m (quadHeadPart_supported m x.val) hx⟩) :=
        (quadRulingASection_mk m ⟨quadHeadRestrict m (quadHeadPart m x.val),
          quadHeadRestrict_ne_zero m (quadHeadPart_supported m x.val) hx⟩).symm

/-! ## §5 The gates + the reduction (the weight trichotomy) -/

/-- **THE OPEN-PIECE INCLUSION** — the head open piece included into the
quadric space (the homology-relevant leg). -/
noncomputable def quadHeadIncl (m : ℕ) :
    TopCat.of ↥(quadHeadOpen m) ⟶ quadricSpace m :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- **THE NEIGHBORHOOD-ISO GATE** — the slide's homotopy upgrade: the head
open piece's rational singular homology is isomorphic to the layer's at
every degree.  (Classically TRUE: the head open piece deformation retracts
onto the A-ruling through the tail slide — §4's per-point paths are the
pointwise evidence.)
ROUTE: the deformation retraction data is §2's section + §4's slide; the
seam is the JOINT continuity of the slide homotopy on the quotient
(the `ContinuousMap.Homotopy` upgrade through the product of the coinduced
quotient topology with the unit interval — the saturated-open restriction
of `Quotient.mk` to the head cone-open, or the direct
`unitInterval`-jointness argument), then
`singularHomologyQ_isoOfHomotopyEquivSpace`
(`HamSandwich/SphereOddDegree/AlgebraicTopology/SingularHomologyQ.lean:134`)
transported to the corpus spelling by the ML-2 defeq
(`GSTNonzeroCohomologyOfHomology.lean:337-338`). -/
def QuadricRulingNeighborhoodIso (m : ℕ) : Prop :=
  ∀ k : ℕ, Nonempty (
    (singularChainsOf (TopCat.of ↥(quadHeadOpen m))).homology k
      ≅ (singularChainsOf (quadProjectiveSpace m)).homology k)

/-- **THE SURVIVAL GATE** — one genuine homology class of the head open
piece survives into the quadric space: at every live weight strictly below
the middle, some nonzero degree-`2p` class of the head piece has a nonzero
image under the inclusion's homology map.  (Classically TRUE at every
`m ≥ 1`: the head piece retracts to the A-ruling `ℙ^m`, whose `ℙ^p`-class
survives in the quadric — the hyperplane-section class; the witnesses are
the intersection pairings with the σ-dual linear spaces, G3-6's
`quadPairExp` engine territory.)
ROUTE: the layer candidate (through the neighborhood-iso gate +
`QuadricProjectiveLayerHomology`) plus the Lefschetz-hyperplane survival
(the class of `ℙ^p ⊂ ℙ^m_A ⊂ Q_{2m}` is nonzero: its restriction to the
`Q_{2p}` sub-quadric is that quadric's own A-ruling middle class, whose
nondegeneracy is G3-6's `QuadricMiddleHomology` at `m' := p`). -/
def QuadricRulingSurvival (m : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → p ≤ m → p ≠ m →
    ∃ a : (singularChainsOf (TopCat.of ↥(quadHeadOpen m))).homology (2 * p),
      a ≠ 0 ∧ ModuleCat.Hom.hom
        (HomologicalComplex.homologyMap (chainMapOf (quadHeadIncl m)) (2 * p)) a ≠ 0

/-- **THE FUNDAMENTAL-CLASS GATE (THE TOP ROW)** — the degree-`4m` row of
the sweep, isolated: the quadric space's top-dimensional homology (the
`p = 2m` live weight).  (Classically TRUE: `Q_{2m}` is a closed
`4m`-manifold.)
ROUTE: the top-cell content — the affine chart
`quadChartEquiv`-complement filtration (`ℂ^{2m}` plus the projective cone
over `Q_{2m-2}`, the Thom space of the tautological bundle over the
sub-quadric, whose reduced homology is the sub-quadric's shifted by two),
or the link route (`S^{4m+1} ∩ cone` with the free `S¹`-phase action:
`Q_{2m} = L/S¹`, the Gysin-style top row). -/
def QuadricTopClass (m : ℕ) : Prop :=
  Nontrivial ((singularChainsOf (quadricSpace m)).homology (4 * m))

/-- **THE DUALITY-CELL GATE (THE STRICTLY-HIGH ROWS)** — the live weights
strictly between the middle and the top: the Poincaré-dual cells of the
low-weight linear spaces (the degree-`2p` classes with `m < p < 2m`).
(Classically TRUE: `H_{2p}(Q_{2m}; ℚ) ≅ ℚ`.)
ROUTE: Hard Lefschetz at the quadric — the boss's
`GSTCardinalLowHalfLefschetzTransfer` law instantiated at the quadric's
own homology lattice: the hyperplane-power transfer from the middle pair
(G3-6's `QuadricMiddleHomology` — the two ruling classes) up the high
weights, once the cap-product face exists at the quadric; or the cell
model (the affine paving's high cells, the complements of the low-cell
closures). -/
def QuadricUpperHalfHomology (m : ℕ) : Prop :=
  ∀ p : ℕ, m < p → p < 2 * m →
    Nontrivial ((singularChainsOf (quadricSpace m)).homology (2 * p))

/-- **THE LOW-HALF REDUCTION** — the survival gate produces the live rows
strictly below the middle: a nonzero surviving image is a nonzero class of
the quadric space's degree-`2p` homology. -/
theorem quadricLiveHomology_low_of_survival (m : ℕ)
    (HS : QuadricRulingSurvival m)
    (p : ℕ) (h0 : 0 < p) (hple : p ≤ m) (hpne : p ≠ m) :
    Nontrivial ((singularChainsOf (quadricSpace m)).homology (2 * p)) := by
  obtain ⟨a, _, himg⟩ := HS p h0 hple hpne
  exact nontrivial_of_ne (0 : ↥((singularChainsOf (quadricSpace m)).homology (2 * p)))
    (ModuleCat.Hom.hom
      (HomologicalComplex.homologyMap (chainMapOf (quadHeadIncl m)) (2 * p)) a)
    (Ne.symm himg)

/-- **THE CANDIDATE REDUCTION** — the layer gate plus the neighborhood-iso
gate produce the surviving candidate's existence half: a nonzero class of
the head open piece at every live low weight (the survival gate's
nonvanishing-in-the-piece half, discharged one level deeper). -/
theorem quadricRulingCandidate_of_layer (m : ℕ)
    (HL : QuadricProjectiveLayerHomology m)
    (HI : QuadricRulingNeighborhoodIso m)
    (p : ℕ) (h0 : 0 < p) (hple : p ≤ m) :
    ∃ a : (singularChainsOf (TopCat.of ↥(quadHeadOpen m))).homology (2 * p), a ≠ 0 := by
  have hlayer : Nontrivial ↥((singularChainsOf (quadProjectiveSpace m)).homology (2 * p)) :=
    HL p h0 hple
  obtain ⟨e⟩ := HI (2 * p)
  have hopen : Nontrivial ↥((singularChainsOf (TopCat.of ↥(quadHeadOpen m))).homology (2 * p)) :=
    nontrivial_of_iso e hlayer
  obtain ⟨a₁, a₂, hne⟩ := hopen
  by_cases h1 : a₁ = 0
  · exact ⟨a₂, fun h0' => hne (h1.trans h0'.symm)⟩
  · exact ⟨a₁, h1⟩

/-- **THE GATE LEDGER THEOREM** — the frozen gate assembled from the weight
trichotomy: the low rows from the survival gate, the top row from the
fundamental-class gate, the strictly-high rows from the duality-cell gate.
This is the G3 front's ledger: the statement at
`GSTQuadricFinalAssembly.QuadricLiveHomology m` (`:108`) is closed
UNCONDITIONALLY the moment the three named gates land, and every
construction below them (the layer, the sections, the cover, the slides)
is already proved in this module. -/
theorem quadricLiveHomology_of_gates (m : ℕ)
    (HS : QuadricRulingSurvival m)
    (HT : QuadricTopClass m)
    (HU : QuadricUpperHalfHomology m) :
    GSTQuadricFinalAssembly.QuadricLiveHomology m := by
  intro p h0 hple hpne
  by_cases hlt : p < m
  · exact quadricLiveHomology_low_of_survival m HS p h0 (by omega) hpne
  · by_cases htop : p < 2 * m
    · exact HU p (by omega) htop
    · have hp2m : p = 2 * m := by omega
      -- W31-R9 (:1191 kill): rewriting the degree under the dependent
      -- HasHomology instance is motive-ill-typed (the CI display's own
      -- diagnosis).  The context-level `subst` re-types every hypothesis
      -- at once; the remaining `2 * (2 * m) = 4 * m` arithmetic gap is
      -- closed by an OBJECT-level congrArg transport (the instances ride
      -- inside the homology term, frozen — proof irrelevance equates
      -- them once the indices match by the congrArg).
      subst hp2m
      have h4 : (2 : ℕ) * (2 * m) = 4 * m := by omega
      have hcast : (singularChainsOf (quadricSpace m)).homology (2 * (2 * m)) =
          (singularChainsOf (quadricSpace m)).homology (4 * m) :=
        congrArg (fun i => (singularChainsOf (quadricSpace m)).homology i) h4
      exact hcast ▸ HT

/-! ## Receipts -/

#check QuadricProjectiveCone
#check quadProjectiveScaling
#check quadProjectiveConeSetoid
#check QuadricProjectiveSpace
#check quadProjectiveSpace
#check quadProjectiveSpace_coe
#check quadProjectiveSpace_nonempty
#check QuadricProjectiveLayerHomology
#check quadHeadPad
#check quadTailPad
#check quadIsHead
#check quadRulingASectionPt
#check quadRulingBSectionPt
#check quadRulingASection
#check quadRulingBSection
#check quadRulingAIncl
#check quadRulingBIncl
#check quadRulingASection_ne_quadRulingBSection
#check quadHeadOpen
#check quadTailOpen
#check quadHeadOpen_sup
#check quadCover_mvShortExact
#check quadHeadRatioQuot_continuous
#check quadSlidePath
#check quadSlidePath_source_eq
#check QuadricRulingNeighborhoodIso
#check QuadricRulingSurvival
#check QuadricTopClass
#check QuadricUpperHalfHomology
#check quadricLiveHomology_low_of_survival
#check quadricRulingCandidate_of_layer
#check quadricLiveHomology_of_gates
#check GSTQuadricFinalAssembly.QuadricLiveHomology
#check quadMk_continuous
#check quadConeSegPath
#check quadSeg
#check quadHeadPart
#check quadHead_add_tail
#check quadPolarized
#check quadIsTail
#check nontrivial_of_iso
#check nontrivial_of_ne
#check Continuous.quotient_lift
#check Quotient.lift_mk
#check mvShortComplex_shortExact
#check HomologicalComplex.homologyMap

#print axioms quadIsHead
#print axioms quadRulingASection_continuous
#print axioms quadRulingBSection_continuous
#print axioms quadRulingASection_ne_quadRulingBSection
#print axioms quadHeadRatioQuot_continuous
#print axioms quadHeadOpen_sup
#print axioms quadCover_mvShortExact
#print axioms quadSlide_isotropic
#print axioms quadSlide_ne_zero
#print axioms quadSlidePath_source_eq
#print axioms quadricLiveHomology_low_of_survival
#print axioms quadricRulingCandidate_of_layer
#print axioms quadricLiveHomology_of_gates

end GSTQuadricLiveHomology

end -- noncomputable section

/-!
## PORT NOTES (the designated CI repair map, P1-P8)

* **P1** `Continuous.quotient_lift` argument order: consumed in the
  bridge's positional shape (`Continuous.quotient_lift hCont hRespect`,
  `GSTProjectiveLineSphereBridge.lean:544`); if the pin's signature has the
  respect argument implicit, drop the second argument
  (`Continuous.quotient_lift hCont`); if the order flips, swap.  The two
  affected sites: `quadRulingASection_continuous`,
  `quadRulingBSection_continuous`, `quadHeadRatioQuot_continuous`,
  `quadTailRatioQuot_continuous`.
* **P2** `Quotient.lift_mk` shape: consumed as `Quotient.lift_mk _ _ u`
  (bridge `:143`'s positional shape `Quotient.lift_mk f h x`); fallback:
  `rfl`.
* **P3** The cover's `simpa` (`quadHeadOpen_sup`): if the `Opens.sup`
  carrier simp lemma misses, replace by `TopologicalSpace.Opens.ext` with an
  explicit `Set.union_subset`-style proof, or `le_antisymm` through
  `TopologicalSpace.Opens.le_def`.
* **P4** `Continuous.div` argument shape: consumed in the bridge's
  three-argument shape (`Continuous.div hNum hDen hNe`); the positivity
  input is `(quadTotalMass_pos m x.property).ne'`; if the pin wants
  `∀ x, g x ≠ 0` spelled as `fun x => ...`, adjust.
* **P5** The `linear_combination` segment algebra
  (`quadSlideSeg_eq`, `quadSlide_ne_zero`): the G2 receipt
  (`GSTQuadricPathJoined.lean:704`) uses
  `linear_combination (c.val k) * habof t`; if the elaborator wants the
  `Complex.ofReal`-normalized form, pre-rw with `quadSlide_abof`.
* **P6** The `quadCoordMass` re/im `show`s: `Complex.normSq` is the re/im
  sum by `rfl` (the `quadCoordMass_eq` receipt); if the pin's `normSq` is
  stated through `z * conj z`, replace `quadCoordMass_eq` by the
  `Complex.normSq_apply`-style lemma and keep every other lemma intact
  (all consumption goes through `quadCoordMass_eq`/`_smul`/`_eq_zero`).
* **P7** The `quadHeadPad_ne_zero` `Function.ne_iff` receipt: the witness
  read is `quadHeadPad_head`; if `Function.ne_iff`'s spelling differs, use
  `not_forall` + `Classical.byCases` (the G2 `hubCone` route).
* **P8** `quadRulingASection_mk`'s `Quotient.lift_mk _ _ u`: the three
  underscores stand for the function, the respect, and the point; if the
  pin's `Quotient.lift_mk` takes the setoid's `r`-proof differently, close
  by `rfl` (the lift computes on `Quotient.mk` definitionally).
-/
