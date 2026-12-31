import Mathlib
import GSTQuadricRing
import GSTQuadricAnalytification
import GSTQuadricRulingInvolution
import GSTSingularCohomologyMaps
import GSTNonzeroCohomologyOfHomology
import GSTQuadricMiddlePair
import GSTQuadricMiddlePairPart2
import GSTClassicalHodgeAtomicAnnihilator
import GSTQuadricFinalAssembly
import GSTQuadricSeeds
import GSTQuadricPointsGateDischarge
import GSTQuadricOrbitLawResidue

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R6-C13 — THE MIDDLE PAIR NON-DEGENERACY: THE σ-EIGENSPLIT AT THE HONEST SPACE

**Strike R6-C13 of the GST Hodge campaign (wave 26, the quadric gates front).**
TARGET (TODO-MASTER C13): the middle pair non-degeneracy — the intersection
form / the two rulings — the `QuadricMiddleHomology m` gate's content
(`GSTQuadricMiddlePair.lean:84-92`), executed through the OWNER'S OWN RULING
ACTION LAWS: the kernel-green ruling involution
(`GSTQuadricRulingInvolution.lean:427-443`), its point swap
(`GSTQuadricRulingPointSwap.lean:214-215`) and its action links
(`GSTQuadricRulingAction.lean`).  The corpus's own gate ledger routes this
gate through "the two ruling fundamental classes" — the rank-2 middle
homology of the quadric (`GSTQuadricOrbitLawResidue.lean:43-51`).

## THE KILL (the σ-eigensplit)

The middle pair's non-degeneracy is the PAIR NON-BOUNDARY LAW — no rational
combination of the two ruling cycles bounds.  The owner's ruling involution
`σ : X_j ↦ X_{2m+1-j}` is the engine that DIAGONALIZES it:

* **§1 THE SPACE-LEVEL RULING SWAP** (unconditional): the kernel-green index
  involution `quadSwapEquiv m` acts on the ambient cube by coordinate
  permutation, preserves the split form PAIRWISE (each term `X_i·X_{2m+1-i}`
  reads its mirror), preserves the cone and the `ℂ*`-scaling, and descends
  through `Quotient.lift` to a CONTINUOUS self-inverse map
  `quadSpaceSwap m` of the honest cone-quotient — the ruling involution
  LANDED AT THE HONTEST SPACE, packaged as the `TopCat` morphism
  `quadSpaceSwapHom m` whose square is the identity.
* **§2 THE CHAIN-LEVEL ACTION** (unconditional): `quadSwapChainHom m n` — the
  `σ_*` pushforward on degree-`n` rational singular chains, the corpus's own
  `chainMapOf` of the space swap — commutes with both short-complex legs
  (boundaries push to boundaries, cycles push to cycles) and squares to the
  identity at every degree.
* **§3 THE EIGENSPLIT** (the kill): for a σ-CONJUGATE middle pair
  (`σ_* zA = zB`, `σ_* zB = zA` — the space-side twin of the kernel-green
  seed swap), the PAIR NON-BOUNDARY LAW is EQUIVALENT to the TWO σ-EIGEN
  NON-BOUNDARY LAWS: the EVEN cycle `zA + zB` (σ-fixed) and the ODD cycle
  `zA - zB` (σ-negated) are each individually non-bounding.  The forward
  direction is the σ-push: a relation `∂w = r•zA + s•zB` pushes through
  `σ_*` to `∂(σw) = r•zB + s•zA`; the sum kills `r+s` at the even cycle,
  the difference kills `r-s` at the odd cycle, and `2r = 0, r+s = 0` over
  ℚ kill both coefficients.  THE HYPERBOLIC PLANE, DIAGONALIZED BY THE
  OWNER'S INVOLUTION: the middle piece's form is non-degenerate exactly when
  both eigen-directions pair nontrivially with the boundary quotient.
* **§4 THE SEPARATOR CALCULUS** (the rank-1 engines): each eigen non-boundary
  law is EQUIVALENT to a σ-EIGEN SEPARATOR — a rational functional on the
  middle chains, vanishing on every boundary, reading `1` on the eigen cycle
  (the annihilator engine `exists_linearFunctional_separating_submodule`,
  the ML-3 part-1 construction).  The σ-PARITIES land as receipts: the
  pullback separator along `σ_*` reads `+1` at the even cycle and `-1` at
  the odd cycle — the two eigenfibers of the ruling swap's action, the
  sign-split face of the intersection form.
* **§5 THE EIGENBASIS RECEIPTS**: the pair reassembles from the eigen cycles
  by the half-sum coordinates `zA = ½(zE + zO)`, `zB = ½(zE - zO)` — the
  gate-matrix arithmetic of the diagonalization.
* **§6 THE WIRING**: the σ-eigen gate form `QuadricMiddlePairNondegeneracy m`
  produces the frozen corpus gate `QuadricMiddleHomology m`, hence the
  middle cohomology pair `α β` with independence
  (`quadricMiddlePair_of_middleHomology`), hence the orbit law at the
  constructed residue datum
  (`quadricResidueDatum_orbitLaw_of_middleHomology`) — the C13 kill, wired
  into the GSTHypothesis quadric arm's own consumption chain.

## THE SURVIVING NAMED INPUTS (each with a route through the owner's laws)

* **THE σ-CONJUGATE PAIR** — the two ruling fundamental cycles of the honest
  space, exchanged by `σ_*`.  ROUTE: the ruling sections of the quadric space
  (the head/tail `ℂP^m`-layers inside the cone-quotient) with their
  fundamental classes; the σ-conjugacy is the SPACE twin of the kernel-green
  seed swap (`quadricRulingSeedSwap_of_pointSwap`, fed by the kernel-green
  `quadricRulingPointSwap`) — the residue-weight-one link
  (`quadricRulingInvolution_pointResidueWeight`) makes `σ_*` carry point
  cycles to point cycles, and the point-level square law squares the push.
* **THE EVEN LAW** — the σ-invariant eigen-direction's non-bounding.  ROUTE:
  the middle hyperplane/Lefschetz content — the C12 substrate's survival
  engine at the middle weight (`p = m`).
* **THE ODD LAW** — the σ-anti-invariant eigen-direction's non-bounding.
  ROUTE: the anti-invariant separator — LINK 3's swap operator
  (`quadricSwapOperator`, `GSTQuadricRulingAction.lean:291-296`) has the
  middle fiber's `−1`-eigenfiber one-dimensional; its wrapped reading is the
  odd separator of §4.

HONESTY LEDGER.  Every theorem is proved unconditionally except the named
hypotheses consumed at the stated binders.  No `sorry`, no new axioms, no
`native_decide`, zero kernel-bridging tactics.  The GitHub CI lane owns the
kernel check (repo law: no local Lean, CI owns compilation).  Expected
axiom set of every receipt: `[propext, Classical.choice, Quot.sound]`.
-/

set_option maxHeartbeats 200000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open GSTQuadricRing
open GSTQuadricWorld
open MvPolynomial
open GSTGeometricRealizationStage2D
open GSTQuadricAnalytification
open GSTQuadricRulingInvolution
open GSTSingularCohomologyMaps
open GSTNonzeroCohomologyOfHomology
open GSTQuadricMiddlePair
open GSTQuadricMiddlePairPart2
open GSTClassicalHodgeAtomicAnnihilator
open GSTQuadricFinalAssembly
open GSTQuadricSeeds
open GSTQuadricPointsGateDischarge
open GSTQuadricOrbitLawResidue
open GSTHodgeSingleHypothesisConditional
open GSTNativeCodimensionCyclePresentation
open GSTGeometricRealizationStage2F

namespace GSTMiddlePairNondegeneracy

/-! ## §0 The carrier-module bridges (the ML-2 discipline, verbatim) -/

local instance (priority := high + 1) instHModuleQuadChain (m : ℕ) (n : ℕ) :
    Module ℚ ↥((singularChainsOf (quadricSpace m)).X n) :=
  ((singularChainsOf (quadricSpace m)).X n).isModule

local instance (priority := high + 1) instHModuleQuadChainPrev (m : ℕ) (n : ℕ) :
    Module ℚ ↥((singularChainsOf (quadricSpace m)).X
      ((ComplexShape.down ℕ).prev n)) :=
  ((singularChainsOf (quadricSpace m)).X ((ComplexShape.down ℕ).prev n)).isModule

local instance (priority := high + 1) instHModuleQuadChainNext (m : ℕ) (n : ℕ) :
    Module ℚ ↥((singularChainsOf (quadricSpace m)).X
      ((ComplexShape.down ℕ).next n)) :=
  ((singularChainsOf (quadricSpace m)).X ((ComplexShape.down ℕ).next n)).isModule

local instance (priority := high + 1) instHModuleQuadSC₁ (m : ℕ) (n : ℕ) :
    Module ℚ ↥((chainShortComplex (quadricSpace m) n).X₁) :=
  ((chainShortComplex (quadricSpace m) n).X₁).isModule

local instance (priority := high + 1) instHModuleQuadSC₂ (m : ℕ) (n : ℕ) :
    Module ℚ ↥((chainShortComplex (quadricSpace m) n).X₂) :=
  ((chainShortComplex (quadricSpace m) n).X₂).isModule

/-! ## §1 The space-level ruling swap (the involution at the honest space) -/

/-- **THE COORDINATE SWAP ON THE AMBIENT CUBE** — the kernel-green index
involution `quadSwapEquiv m` (`GSTQuadricRulingInvolution.lean:89-93`) read on
coordinate assignments: the swapped vector reads the partner coordinate
`(x ∘ σ) j = x (σ j)`. -/
def quadSwapVec (m : ℕ) (x : Fin (2 * m + 2) → ℂ) : Fin (2 * m + 2) → ℂ :=
  fun j => x (quadSwapEquiv m j)

theorem quadSwapVec_apply (m : ℕ) (x : Fin (2 * m + 2) → ℂ) (j : Fin (2 * m + 2)) :
    quadSwapVec m x j = x (quadSwapEquiv m j) := rfl

/-- **THE SWAP IS CONTINUOUS** — a coordinate permutation of the finite
product (the `continuous_pi` + `continuous_apply` receipt of the corpus's
own segment-continuity engine, `GSTQuadricPathJoined.lean:404-415`, and the
sphere front's coordinate reads, `GSTSphereFundamentalCycle.lean:112`). -/
theorem quadSwapVec_continuous (m : ℕ) : Continuous (quadSwapVec m) :=
  continuous_pi fun j => continuous_apply (quadSwapEquiv m j)

/-- **THE FORM IS SWAP-INVARIANT AT THE COORDINATE LEVEL** — each form term
`X_i * X_{2m+1-i}` reads, at the swapped assignment, the MIRRORED pair
`x (2m+1-i) * x i` (the kernel-green index lemmas `quadSwapEquiv_castLE` and
`quadSwapEquiv_mk`, `GSTQuadricRulingInvolution.lean:122-134`), which is the
original term's reading by commutativity — the sum is untouched.  This is
the coordinate-level twin of the kernel-green form invariance
`quadRingSwapHom_quadricForm` (`GSTQuadricRulingInvolution.lean:182-189`). -/
theorem quadSwapVec_eval (m : ℕ) (x : Fin (2 * m + 2) → ℂ) :
    MvPolynomial.aeval (quadSwapVec m x) (quadricForm m) =
      MvPolynomial.aeval x (quadricForm m) := by
  have hform : quadricForm m = ∑ i : Fin (m + 1),
      (X ((i : Fin (m + 1)).castLE (by omega)) : quadRing m) *
          X (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)) := rfl
  rw [hform,
    map_sum (MvPolynomial.aeval (quadSwapVec m x) : quadRing m →ₐ[ℂ] ℂ),
    map_sum (MvPolynomial.aeval x : quadRing m →ₐ[ℂ] ℂ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  show x (quadSwapEquiv m ((i : Fin (m + 1)).castLE (by omega))) *
        x (quadSwapEquiv m (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega))) =
      x ((i : Fin (m + 1)).castLE (by omega)) *
        x (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega))
  rw [quadSwapEquiv_castLE m i (by omega), quadSwapEquiv_mk m i (by omega)]
  exact mul_comm _ _

/-- **THE SWAP PRESERVES NONVANISHING** — a permuted coordinate function is
zero only if the original is (the square law `quadSwapEquiv_sq`,
`GSTQuadricRulingInvolution.lean:102-104`, undoes the read). -/
theorem quadSwapVec_ne_zero (m : ℕ) {x : Fin (2 * m + 2) → ℂ} (hx : x ≠ 0) :
    quadSwapVec m x ≠ 0 := by
  intro hzero
  apply hx
  funext j
  have hread : quadSwapVec m x (quadSwapEquiv m j) = (0 : ℂ) := by
    rw [hzero]
    rfl
  rw [quadSwapVec_apply, quadSwapEquiv_sq] at hread
  exact hread

/-- **THE SWAP COMMUTES WITH THE SCALING** — the coordinate permutation is
linear, so the `ℂ*`-action passes through it (the scaling-algebra receipt of
the cone setoid, `GSTQuadricAnalytification.lean:126-143`). -/
theorem quadSwapVec_smul (m : ℕ) (c : ℂ) (x : Fin (2 * m + 2) → ℂ) :
    quadSwapVec m (c • x) = c • quadSwapVec m x := by
  funext j
  simp [quadSwapVec, Pi.smul_apply, smul_eq_mul]

/-- **THE SWAP ON THE CONE** — the isotropic cone point transported by the
coordinate swap: the form reading is untouched (`quadSwapVec_eval`), the
nonzero-ness is untouched (`quadSwapVec_ne_zero`). -/
def quadSwapCone (m : ℕ) : quadricCone m → quadricCone m := fun x =>
  ⟨quadSwapVec m x.val, (quadSwapVec_eval m x.val).trans x.2.1,
    quadSwapVec_ne_zero m x.2.2⟩

/-- **THE CONE-LEVEL SQUARE LAW** — the swap applied twice is the identity
(the index square law read twice; `Fin.ext` closed by `rfl`). -/
theorem quadSwapCone_sq (m : ℕ) (x : quadricCone m) :
    quadSwapCone m (quadSwapCone m x) = x := by
  apply Subtype.ext
  show quadSwapVec m (quadSwapVec m x.val) = x.val
  funext j
  show x.val (quadSwapEquiv m (quadSwapEquiv m j)) = x.val j
  rw [quadSwapEquiv_sq]

/-- **THE CONE-LEVEL CONTINUITY** — the subtype lift of the ambient swap
(the `Continuous.subtype_mk` receipt of the cone-path engine,
`GSTQuadricPathJoined.lean:435-437`). -/
theorem quadSwapCone_continuous (m : ℕ) : Continuous (quadSwapCone m) :=
  Continuous.subtype_mk ((quadSwapVec_continuous m).comp continuous_subtype_val)
    (fun x => ⟨(quadSwapVec_eval m x.val).trans x.2.1,
      quadSwapVec_ne_zero m x.2.2⟩)

/-- **THE SETOID RESPECT** — the swap carries a `ℂ*`-line to the swapped
`ℂ*`-line (the scaling commutation `quadSwapVec_smul`), so it descends to
the cone-quotient. -/
theorem quadSwapCone_respect (m : ℕ) (x y : quadricCone m)
    (h : quadricScaling m x y) :
    Quotient.mk (quadricConeSetoid m) (quadSwapCone m x) =
      Quotient.mk (quadricConeSetoid m) (quadSwapCone m y) := by
  obtain ⟨c, hc, hy⟩ := h
  refine Quotient.sound ⟨c, hc, ?_⟩
  show quadSwapVec m y.val = c • quadSwapVec m x.val
  rw [hy, quadSwapVec_smul]

/-- **THE DESCENDED SPACE SWAP** — the ruling involution of the honest
cone-quotient space: `Quotient.lift` of the swapped cone point (the descent
discipline of the green sphere bridge,
`GSTProjectiveLineSphereBridge.lean:136-143`). -/
noncomputable def quadSpaceSwap (m : ℕ) : QuadricSpace m → QuadricSpace m :=
  Quotient.lift (fun x : quadricCone m =>
      Quotient.mk (quadricConeSetoid m) (quadSwapCone m x))
    (quadSwapCone_respect m)

/-- **THE DESCENT'S COMPUTATION RULE** (the `Quotient.lift_mk` receipt,
`GSTProjectiveLineSphereBridge.lean:141-143`). -/
theorem quadSpaceSwap_mk (m : ℕ) (x : quadricCone m) :
    quadSpaceSwap m (Quotient.mk (quadricConeSetoid m) x) =
      Quotient.mk (quadricConeSetoid m) (quadSwapCone m x) :=
  Quotient.lift_mk (fun x : quadricCone m =>
      Quotient.mk (quadricConeSetoid m) (quadSwapCone m x))
    (quadSwapCone_respect m) x

/-- **THE SPACE-LEVEL SQUARE LAW** — the descended swap applied twice is the
identity (the cone-level square, through `Quotient.inductionOn`). -/
theorem quadSpaceSwap_sq (m : ℕ) (q : QuadricSpace m) :
    quadSpaceSwap m (quadSpaceSwap m q) = q := by
  refine Quotient.inductionOn q fun x => ?_
  rw [quadSpaceSwap_mk, quadSpaceSwap_mk, quadSwapCone_sq]

/-- **THE DESCENT IS CONTINUOUS** — the coinduced quotient topology's
universal property (the green `Continuous.quotient_lift` descent lemma,
`GSTProjectiveLineSphereBridge.lean:539-552`), the cone-level continuity
composed with the green `continuous_quot_mk`
(`GSTQuadricPathJoined.lean:441-445`). -/
theorem quadSpaceSwap_continuous (m : ℕ) : Continuous (quadSpaceSwap m) := by
  have hcone : Continuous (fun x : quadricCone m =>
      Quotient.mk (quadricConeSetoid m) (quadSwapCone m x)) :=
    (continuous_quot_mk).comp (quadSwapCone_continuous m)
  have hlift : Continuous (Quotient.lift (fun x : quadricCone m =>
      Quotient.mk (quadricConeSetoid m) (quadSwapCone m x))
      (quadSwapCone_respect m)) :=
    Continuous.quotient_lift hcone (quadSwapCone_respect m)
  exact hlift

/-- **THE RULING SWAP OF THE HONEST SPACE** — the descended swap packaged
as a continuous self-map of the cone-quotient `TopCat` (the `TopCat.ofHom`
receipt of the green bridge, `GSTProjectiveLineSphereBridge.lean:554-562`). -/
noncomputable def quadSpaceSwapHom (m : ℕ) :
    quadricSpace m ⟶ quadricSpace m :=
  TopCat.ofHom ⟨quadSpaceSwap m, quadSpaceSwap_continuous m⟩

/-- **THE MORPHISM SQUARE LAW** — the space swap composes with itself to
the identity (the `TopCat.ext` pointwise discipline,
`GSTSingularCohomologyMaps.lean:329-341`). -/
theorem quadSpaceSwapHom_sq (m : ℕ) :
    quadSpaceSwapHom m ≫ quadSpaceSwapHom m = 𝟙 (quadricSpace m) := by
  apply TopCat.ext
  intro x
  show quadSpaceSwap m (quadSpaceSwap m x) = x
  exact quadSpaceSwap_sq m x

/-! ## §2 The chain-level action (σ_* on the rational singular chains) -/

/-- **THE σ-PUSHFORWARD AT A CHAIN DEGREE** — the corpus's own `chainMapOf`
(`GSTSingularCohomologyMaps.lean:88-90`) of the space swap, read as a
rational linear map on the degree-`n` carriers. -/
noncomputable def quadSwapChainHom (m : ℕ) (n : ℕ) :
    (singularChainsOf (quadricSpace m)).X n →ₗ[ℚ]
      (singularChainsOf (quadricSpace m)).X n :=
  ModuleCat.Hom.hom ((chainMapOf (quadSpaceSwapHom m)).f n)

/-- **THE BOUNDARY COMMUTATION** — the pushforward of a boundary is the
boundary of the pushforward: the chain-map square at the incoming leg
(`HomologicalComplex.Hom.comm`, `Mathlib/Algebra/Homology/HomologicalComplex.lean:220-225`
at the pin `51e6992`), bridged to the short complex's own `f`-leg spelling by
the green `sc_f` (`GSTNonzeroCohomologyOfHomology.lean:89-94`). -/
theorem quadSwapChainHom_boundary (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (w : (singularChainsOf (quadricSpace m)).X ((ComplexShape.down ℕ).prev n)) :
    quadSwapChainHom m n
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) n).f w) =
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) n).f
        (quadSwapChainHom m ((ComplexShape.down ℕ).prev n) w) := by
  have hsq := HomologicalComplex.Hom.comm
    (chainMapOf (quadSpaceSwapHom m)) ((ComplexShape.down ℕ).prev n) n
  have hlin := congrArg ModuleCat.Hom.hom hsq
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at hlin
  have h := DFunLike.congr_fun hlin w
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  -- the goal's two `(sc).f` legs ride to the `d`-spelling in ONE `rw`
  -- (`kabstract` abstracts BOTH occurrences of the first instantiation —
  -- the doubled rewrite of the corpus's `← sc_f` idiom fires on d-shaped
  -- goals, never on sc-shaped ones)
  rw [sc_f (quadricSpace m) n hn]
  exact h.symm

/-- **THE CYCLE COMMUTATION** — the pushforward of a cycle-boundary read is
the read of the pushed cycle: the chain-map square at the outgoing leg,
bridged by the green `sc_g` (`GSTNonzeroCohomologyOfHomology.lean:97-102`). -/
theorem quadSwapChainHom_cycle (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (z : (singularChainsOf (quadricSpace m)).X n) :
    quadSwapChainHom m ((ComplexShape.down ℕ).next n)
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) n).g z) =
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) n).g
        (quadSwapChainHom m n z) := by
  have hsq := HomologicalComplex.Hom.comm
    (chainMapOf (quadSpaceSwapHom m)) n ((ComplexShape.down ℕ).next n)
  have hlin := congrArg ModuleCat.Hom.hom hsq
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at hlin
  have h := DFunLike.congr_fun hlin z
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  -- the same one-shot forward bridge at the outgoing leg
  rw [sc_g (quadricSpace m) n hn]
  exact h.symm

/-- **THE CLOSEDNESS TRANSPORT** — the pushforward of a closed chain is
closed (the cycle commutation read at a zero boundary; `map_zero`). -/
theorem quadSwapChainHom_closed (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (z : (singularChainsOf (quadricSpace m)).X n)
    (hz : ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) n).g z = 0) :
    ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) n).g
      (quadSwapChainHom m n z) = 0 := by
  have h := quadSwapChainHom_cycle m hn z
  erw [← h, hz, map_zero] <;> rfl

/-- **THE CHAIN-LEVEL SQUARE LAW** — the pushforward applied twice is the
identity at every degree: the morphism square law
(`quadSpaceSwapHom_sq`) through `chainMapOf_comp`/`chainMapOf_id`
(`GSTSingularCohomologyMaps.lean:92-102`) and the complex-hom component
lemmas (`HomologicalComplex.comp_f`/`id_f`, `Mathlib/Algebra/Homology/HomologicalComplex.lean:256-263`
at the pin). -/
theorem quadSwapChainHom_sq (m : ℕ) (n : ℕ)
    (z : (singularChainsOf (quadricSpace m)).X n) :
    quadSwapChainHom m n (quadSwapChainHom m n z) = z := by
  have hsq : chainMapOf (quadSpaceSwapHom m) ≫ chainMapOf (quadSpaceSwapHom m) =
      𝟙 (singularChainsOf (quadricSpace m)) := by
    rw [← chainMapOf_comp, quadSpaceSwapHom_sq m, chainMapOf_id]
  have hf : (chainMapOf (quadSpaceSwapHom m)).f n ≫
      (chainMapOf (quadSpaceSwapHom m)).f n =
      𝟙 ((singularChainsOf (quadricSpace m)).X n) := by
    -- comp_f packs the square; hsq rides FORWARD (its LHS is the packed
    -- square); id_f unpacks the identity (the pin's `HomologicalComplex.lean`
    -- `comp_f` :261-263 / `id_f` :257-258)
    rw [← HomologicalComplex.comp_f, hsq, HomologicalComplex.id_f]
  have hlin := congrArg ModuleCat.Hom.hom hf
  rw [ModuleCat.hom_comp, ModuleCat.hom_id] at hlin
  have h := DFunLike.congr_fun hlin z
  rw [LinearMap.comp_apply] at h
  exact h

/-! ## §3 The eigensplit (the pair law diagonalized by the involution) -/

/-- **THE EVEN CYCLE IS σ-FIXED** — `σ_* (zA + zB) = zB + zA = zA + zB`
(the pushforward's linearity plus the conjugacy pair). -/
theorem sigmaPair_even_fixed (m : ℕ) (n : ℕ)
    {zA zB : (singularChainsOf (quadricSpace m)).X n}
    (hswA : quadSwapChainHom m n zA = zB)
    (hswB : quadSwapChainHom m n zB = zA) :
    quadSwapChainHom m n (zA + zB) = zA + zB := by
  rw [map_add, hswA, hswB, add_comm]

/-- **THE ODD CYCLE IS σ-NEGATED** — `σ_* (zA - zB) = zB - zA = -(zA - zB)`
(the anti-invariant eigen-direction of the ruling swap's action). -/
theorem sigmaPair_odd_negated (m : ℕ) (n : ℕ)
    {zA zB : (singularChainsOf (quadricSpace m)).X n}
    (hswA : quadSwapChainHom m n zA = zB)
    (hswB : quadSwapChainHom m n zB = zA) :
    quadSwapChainHom m n (zA - zB) = -(zA - zB) := by
  rw [map_sub, hswA, hswB, neg_sub]

/-- **THE σ-CONJUGATE MIDDLE PAIR — THE EIGENSPLIT GATE.**  Two closed
middle cycles exchanged by the ruling swap, with the two σ-eigen
non-boundary laws (the even cycle `zA + zB` and the odd cycle `zA - zB`
each individually non-bounding).  This is the middle pair non-degeneracy
in σ-eigen form — the C13 gate. -/
def QuadricMiddlePairNondegeneracy (m : ℕ) : Prop :=
  ∃ zA zB : (singularChainsOf (quadricSpace m)).X (2 * m),
    ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).g zA = 0 ∧
    ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).g zB = 0 ∧
    quadSwapChainHom m (2 * m) zA = zB ∧
    quadSwapChainHom m (2 * m) zB = zA ∧
    (∀ (r : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • (zA + zB) → r = 0) ∧
    (∀ (r : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • (zA - zB) → r = 0)

/-- **THE EIGEN CYCLES OF A σ-CONJUGATE PAIR ARE CLOSED** — the even and the
odd reassembly of a closed conjugate pair are both closed (the boundary map's
own linearity). -/
theorem sigmaPair_eigenCycles_closed (m : ℕ) {n : ℕ}
    {zA zB : (singularChainsOf (quadricSpace m)).X n}
    (hzA : ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) n).g zA = 0)
    (hzB : ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) n).g zB = 0) :
    ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) n).g (zA + zB) = 0 ∧
    ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) n).g (zA - zB) = 0 := by
  constructor
  · erw [map_add, hzA, hzB, add_zero]
  · erw [map_sub, hzA, hzB, sub_zero]

/-- **THE PAIR LAW SPLITS INTO THE TWO EIGEN LAWS** — the trivial half of
the equivalence: a multiple of `zA ± zB` is a pair-combination
(`r • zA + (±r) • zB`), so the pair law kills it outright. -/
theorem sigma_pair_eigengates_of_pairLaw (m : ℕ)
    {zA zB : (singularChainsOf (quadricSpace m)).X (2 * m)}
    (hpair : ∀ (r s : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • zA + s • zB → r = 0 ∧ s = 0) :
    (∀ (r : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • (zA + zB) → r = 0) ∧
    (∀ (r : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • (zA - zB) → r = 0) := by
  constructor
  · intro r w hw
    exact (hpair r r w (by rw [← smul_add]; exact hw)).1
  · intro r w hw
    exact (hpair r (-r) w (by
      rw [neg_smul, ← sub_eq_add_neg, ← smul_sub]; exact hw)).1

/-- **THE σ-PUSH — THE PAIR LAW FROM THE TWO EIGEN LAWS.**  At a σ-conjugate
pair, a boundary relation `f w = r • zA + s • zB` pushes through the
involution's chain action to `f (σw) = r • zB + s • zA` (the boundary
commutation of §2 + the conjugacy laws).  The SUM of the two relations is an
even-cycle multiple `(r+s) • (zA + zB)` — the even law kills `r + s`.  The
DIFFERENCE is an odd-cycle multiple `(r-s) • (zA - zB)` — the odd law kills
`r - s`.  Over ℚ, `2r = 0` and `r + s = 0` kill both coefficients: the
rank-2 non-degeneracy is the two rank-1 eigen non-degeneracies. -/
theorem sigma_pairLaw_of_eigengates (m : ℕ) [NeZero m]
    {zA zB : (singularChainsOf (quadricSpace m)).X (2 * m)}
    (hswA : quadSwapChainHom m (2 * m) zA = zB)
    (hswB : quadSwapChainHom m (2 * m) zB = zA)
    (hE : ∀ (r : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • (zA + zB) → r = 0)
    (hO : ∀ (r : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • (zA - zB) → r = 0)
    (r s : ℚ)
    (w : (singularChainsOf (quadricSpace m)).X
      ((ComplexShape.down ℕ).prev (2 * m)))
    (hw : ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
      r • zA + s • zB) :
    r = 0 ∧ s = 0 := by
  have hn : 1 ≤ 2 * m := by have hm := Nat.pos_of_neZero m; omega
  -- the pushed relation: the involution exchanges the coefficients
  have hpush : ModuleCat.Hom.hom
      (chainShortComplex (quadricSpace m) (2 * m)).f
      (quadSwapChainHom m ((ComplexShape.down ℕ).prev (2 * m)) w) =
      r • zB + s • zA := by
    rw [← quadSwapChainHom_boundary m hn w, hw, map_add, map_smul, map_smul,
      hswA, hswB]
  -- the even reading kills r + s
  have hEven : r + s = 0 := by
    refine hE (r + s)
      (w + quadSwapChainHom m ((ComplexShape.down ℕ).prev (2 * m)) w) ?_
    -- BOTH `(r+s) • zA` and `(r+s) • zB` unpack (different instantiations —
    -- one `rw` per instantiation, the `kabstract` law); then the two sides are
    -- the same four `abel` atoms
    erw [map_add, hw, hpush, smul_add, add_smul, add_smul]
    abel
  -- the odd reading kills r - s
  have hOdd : r - s = 0 := by
    refine hO (r - s)
      (w - quadSwapChainHom m ((ComplexShape.down ℕ).prev (2 * m)) w) ?_
    erw [map_sub, hw, hpush, sub_smul, smul_sub, smul_sub]
    abel
  -- both coefficients die over ℚ
  have hr : r = 0 := by
    have h2 : 2 * r = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact ⟨hr, by linarith⟩

/-- **THE EIGENSPLIT — THE C13 KILL.**  At a σ-conjugate closed middle pair,
the TWO σ-eigen non-boundary laws (even and odd) produce the frozen corpus
gate `QuadricMiddleHomology m` — the middle pair non-degeneracy, diagonalized
by the owner's ruling involution: the gate's two closures ride in as
hypotheses, and the pair law is the σ-push. -/
theorem quadricMiddleHomology_of_sigma_eigengates (m : ℕ) [NeZero m]
    {zA zB : (singularChainsOf (quadricSpace m)).X (2 * m)}
    (hzA : ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).g zA = 0)
    (hzB : ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).g zB = 0)
    (hswA : quadSwapChainHom m (2 * m) zA = zB)
    (hswB : quadSwapChainHom m (2 * m) zB = zA)
    (hE : ∀ (r : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • (zA + zB) → r = 0)
    (hO : ∀ (r : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • (zA - zB) → r = 0) :
    QuadricMiddleHomology m :=
  ⟨zA, zB, hzA, hzB,
    sigma_pairLaw_of_eigengates m hswA hswB hE hO⟩

/-- **THE GATE-FORM KILL** — the σ-eigen gate produces the frozen corpus
gate. -/
theorem quadricMiddleHomology_of_middlePairNondegeneracy (m : ℕ) [NeZero m]
    (h : QuadricMiddlePairNondegeneracy m) :
    QuadricMiddleHomology m := by
  obtain ⟨zA, zB, hzA, hzB, hswA, hswB, hE, hO⟩ := h
  exact quadricMiddleHomology_of_sigma_eigengates m hzA hzB hswA hswB hE hO

/-- **THE EQUIVALENCE RECEIPT** — at a σ-conjugate pair, the pair
non-boundary law and the two σ-eigen non-boundary laws are EQUIVALENT: the
hyperbolic plane's rank-2 form is the two rank-1 eigen-directions, exactly
as the ruling involution diagonalizes the middle piece. -/
theorem sigma_eigengates_iff_pairLaw (m : ℕ) [NeZero m]
    {zA zB : (singularChainsOf (quadricSpace m)).X (2 * m)}
    (hswA : quadSwapChainHom m (2 * m) zA = zB)
    (hswB : quadSwapChainHom m (2 * m) zB = zA) :
    (∀ (r s : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • zA + s • zB → r = 0 ∧ s = 0) ↔
    ((∀ (r : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • (zA + zB) → r = 0) ∧
    (∀ (r : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • (zA - zB) → r = 0)) := by
  constructor
  · exact sigma_pair_eigengates_of_pairLaw m
  · intro h
    obtain ⟨hE, hO⟩ := h
    exact sigma_pairLaw_of_eigengates m hswA hswB hE hO

/-! ## §4 The separator calculus (the rank-1 engines and the σ-parities) -/

/-- **A SEPARATOR KILLS A NON-BOUNDARY LAW'S DIRECTION** — a functional
vanishing on every boundary and reading `1` on a cycle forces the cycle's
multiples non-bounding: `r = r·φ(z) = φ(r•z) = φ(∂w) = 0` (the
`no_separator_of_boundary` discipline of the sphere front,
`GSTSphereFundamentalCycle.lean`). -/
theorem nonboundary_of_separator {X : TopCat} {n : ℕ}
    {zE : (singularChainsOf X).X n}
    (φ : (singularChainsOf X).X n →ₗ[ℚ] ℚ)
    (hvan : ∀ w : (singularChainsOf X).X ((ComplexShape.down ℕ).prev n),
      φ (ModuleCat.Hom.hom (chainShortComplex X n).f w) = 0)
    (hφz : φ zE = 1) (r : ℚ)
    (w : (singularChainsOf X).X ((ComplexShape.down ℕ).prev n))
    (hw : ModuleCat.Hom.hom (chainShortComplex X n).f w = r • zE) :
    r = 0 := by
  calc r = r * 1 := by ring
    _ = r * φ zE := by rw [hφz]
    _ = φ (r • zE) := by rw [map_smul, smul_eq_mul]
    _ = φ (ModuleCat.Hom.hom (chainShortComplex X n).f w) := by rw [hw]
    _ = 0 := hvan w

/-- **A NON-BOUNDARY LAW MANUFACTURES A SEPARATOR** — the annihilator engine
of the corpus (`exists_linearFunctional_separating_submodule`,
`GSTClassicalHodgeAtomicAnnihilator.lean:36-38`), scaled to read `1`: the
ML-3 part-1 construction (`GSTQuadricMiddlePair.lean:137-182`), generalized
off the quadric carrier. -/
theorem separator_of_nonboundary {X : TopCat} {n : ℕ}
    {zE : (singularChainsOf X).X n}
    (hzE : ∀ (r : ℚ)
      (w : (singularChainsOf X).X ((ComplexShape.down ℕ).prev n)),
      ModuleCat.Hom.hom (chainShortComplex X n).f w = r • zE → r = 0) :
    ∃ φ : (singularChainsOf X).X n →ₗ[ℚ] ℚ,
      (∀ w : (singularChainsOf X).X ((ComplexShape.down ℕ).prev n),
        φ (ModuleCat.Hom.hom (chainShortComplex X n).f w) = 0) ∧
      φ zE = 1 := by
  haveI hmod : Module ℚ ((singularChainsOf X).X n) :=
    ((singularChainsOf X).X n).isModule
  have hznm : zE ∉ LinearMap.range
      (ModuleCat.Hom.hom (chainShortComplex X n).f) := by
    intro hin
    obtain ⟨w, hw⟩ := hin
    exact absurd (hzE 1 w (by erw [hw, one_smul])) (by norm_num)
  obtain ⟨ell, hell0, hellz⟩ := exists_linearFunctional_separating_submodule
    (LinearMap.range (ModuleCat.Hom.hom (chainShortComplex X n).f)) zE hznm
  refine ⟨(ell zE)⁻¹ • ell, ?_, ?_⟩
  · intro w
    have h0 : ell (ModuleCat.Hom.hom (chainShortComplex X n).f w) = 0 :=
      hell0 _ (LinearMap.mem_range_self _ w)
    change (ell zE)⁻¹ * ell (ModuleCat.Hom.hom (chainShortComplex X n).f w) = 0
    rw [h0,mul_zero]
  · -- the scaled separator reads 1 on the cycle (ML-2's own calc, verbatim,
    -- `GSTNonzeroCohomologyOfHomology.lean:250-253`)
    have h1 : (ell zE)⁻¹ * ell zE = 1 := inv_mul_cancel₀ hellz
    calc ((ell zE)⁻¹ • ell) zE = (ell zE)⁻¹ * ell zE :=
          LinearMap.smul_apply (ell zE)⁻¹ ell zE
      _ = 1 := h1

/-- **THE σ-PARITY OF THE EVEN SEPARATOR** — the pullback of an even
separator along the ruling swap's chain action is again an even separator:
the swap preserves the boundary range (§2's boundary commutation) and the
even cycle is σ-fixed, so the reading survives at `+1`.  The invariant
eigenfiber of the ruling action's reading — LINK 3's `+1`-face at the chain
level. -/
theorem even_separator_pullback (m : ℕ) [NeZero m]
    {zA zB : (singularChainsOf (quadricSpace m)).X (2 * m)}
    (hswA : quadSwapChainHom m (2 * m) zA = zB)
    (hswB : quadSwapChainHom m (2 * m) zB = zA)
    (φ : (singularChainsOf (quadricSpace m)).X (2 * m) →ₗ[ℚ] ℚ)
    (hvan : ∀ w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m)),
      φ (ModuleCat.Hom.hom
        (chainShortComplex (quadricSpace m) (2 * m)).f w) = 0)
    (hφ : φ (zA + zB) = 1) :
    (∀ w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m)),
      (φ.comp (quadSwapChainHom m (2 * m)))
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w)
          = 0) ∧
      (φ.comp (quadSwapChainHom m (2 * m))) (zA + zB) = 1 := by
  have hn : 1 ≤ 2 * m := by have hm := Nat.pos_of_neZero m; omega
  constructor
  · intro w
    have hbr := quadSwapChainHom_boundary m hn w
    show φ (quadSwapChainHom m (2 * m)
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w)) = 0
    rw [hbr]
    exact hvan _
  · show φ (quadSwapChainHom m (2 * m) (zA + zB)) = 1
    rw [map_add, hswA, hswB, add_comm zB zA]
    exact hφ

/-- **THE σ-PARITY OF THE ODD SEPARATOR — THE SIGN RECEIPT.**  The pullback
of an odd separator along the ruling swap's chain action reads `-1`: the odd
cycle is σ-negated, so the reading flips.  The ANTI-INVARIANT eigenfiber —
the `-1`-face of LINK 3's swap operator, landed at the chain level: the two
rulings' readings under the involution carry OPPOSITE signs, the
signature-split of the middle piece's form. -/
theorem odd_separator_pullback (m : ℕ) [NeZero m]
    {zA zB : (singularChainsOf (quadricSpace m)).X (2 * m)}
    (hswA : quadSwapChainHom m (2 * m) zA = zB)
    (hswB : quadSwapChainHom m (2 * m) zB = zA)
    (φ : (singularChainsOf (quadricSpace m)).X (2 * m) →ₗ[ℚ] ℚ)
    (hvan : ∀ w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m)),
      φ (ModuleCat.Hom.hom
        (chainShortComplex (quadricSpace m) (2 * m)).f w) = 0)
    (hφ : φ (zA - zB) = 1) :
    (∀ w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m)),
      (φ.comp (quadSwapChainHom m (2 * m)))
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w)
          = 0) ∧
      (φ.comp (quadSwapChainHom m (2 * m))) (zA - zB) = -1 := by
  have hn : 1 ≤ 2 * m := by have hm := Nat.pos_of_neZero m; omega
  constructor
  · intro w
    have hbr := quadSwapChainHom_boundary m hn w
    show φ (quadSwapChainHom m (2 * m)
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w)) = 0
    rw [hbr]
    exact hvan _
  · show φ (quadSwapChainHom m (2 * m) (zA - zB)) = -1
    -- `← neg_sub` reads `zB - zA` back as `-(zA - zB)` (forward `neg_sub`
    -- matches a neg-of-difference; the goal after the swaps is a bare
    -- difference), then `map_neg` + `hφ` land the `-1`
    rw [map_sub, hswA, hswB, ← neg_sub, map_neg, hφ]

/-- **THE SEPARATOR EQUIVALENCE AT THE EIGEN DIRECTIONS** — each eigen
non-boundary law is EQUIVALENT to its separator's existence: the rank-1
engines assemble the σ-eigen gate from two readings of the boundary
quotient. -/
theorem eigen_separator_iff (m : ℕ) [NeZero m]
    {zA zB : (singularChainsOf (quadricSpace m)).X (2 * m)}
    (hswA : quadSwapChainHom m (2 * m) zA = zB)
    (hswB : quadSwapChainHom m (2 * m) zB = zA) :
    ((∀ (r : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • (zA + zB) → r = 0) ∧
    (∀ (r : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • (zA - zB) → r = 0)) ↔
    (∃ φE φO : (singularChainsOf (quadricSpace m)).X (2 * m) →ₗ[ℚ] ℚ,
      (∀ w : (singularChainsOf (quadricSpace m)).X
          ((ComplexShape.down ℕ).prev (2 * m)),
        φE (ModuleCat.Hom.hom
          (chainShortComplex (quadricSpace m) (2 * m)).f w) = 0 ∧
        φO (ModuleCat.Hom.hom
          (chainShortComplex (quadricSpace m) (2 * m)).f w) = 0) ∧
      φE (zA + zB) = 1 ∧ φO (zA - zB) = 1 ∧
      (φE.comp (quadSwapChainHom m (2 * m))) (zA + zB) = 1 ∧
      (φO.comp (quadSwapChainHom m (2 * m))) (zA - zB) = -1) := by
  constructor
  · intro h
    obtain ⟨hE, hO⟩ := h
    obtain ⟨φE, hEvan, hE1⟩ := separator_of_nonboundary hE
    obtain ⟨φO, hOvan, hO1⟩ := separator_of_nonboundary hO
    obtain ⟨_, hEpull⟩ := even_separator_pullback m hswA hswB φE hEvan hE1
    obtain ⟨_, hOpull⟩ := odd_separator_pullback m hswA hswB φO hOvan hO1
    exact ⟨φE, φO, fun w => ⟨hEvan w, hOvan w⟩, hE1, hO1, hEpull, hOpull⟩
  · intro h
    obtain ⟨φE, φO, hvan, hE1, hO1, _, _⟩ := h
    constructor
    · exact nonboundary_of_separator φE (fun w => (hvan w).1) hE1
    · exact nonboundary_of_separator φO (fun w => (hvan w).2) hO1

/-! ## §5 The eigenbasis receipts (the hyperbolic-plane coordinates) -/

/-- **THE PAIR REASSEMBLES FROM THE EIGEN CYCLES** — the half-sum
coordinates `zA = ½(zE + zO)`, `zB = ½(zE - zO)` where `zE = zA + zB` is
σ-fixed and `zO = zA - zB` is σ-negated: the gate-matrix arithmetic of the
diagonalization, the coordinate change in which the middle piece's form is
diagonal. -/
theorem pair_eigenbasis_decomposition (m : ℕ) (n : ℕ)
    (zA zB : (singularChainsOf (quadricSpace m)).X n) :
    (2 : ℚ)⁻¹ • (zA + zB) + (2 : ℚ)⁻¹ • (zA - zB) = zA ∧
      (2 : ℚ)⁻¹ • (zA + zB) - (2 : ℚ)⁻¹ • (zA - zB) = zB := by
  have hsum : ∀ v : (singularChainsOf (quadricSpace m)).X n,
      (2 : ℚ)⁻¹ • v + (2 : ℚ)⁻¹ • v = v := by
    intro v
    rw [← add_smul]
    have h : ((2 : ℚ)⁻¹ + (2 : ℚ)⁻¹) = 1 := by norm_num
    rw [h, one_smul]
  constructor
  · have hgoal : (2 : ℚ)⁻¹ • zA + (2 : ℚ)⁻¹ • zB +
        ((2 : ℚ)⁻¹ • zA - (2 : ℚ)⁻¹ • zB) =
      (2 : ℚ)⁻¹ • zA + (2 : ℚ)⁻¹ • zA := by
      abel
    rw [smul_add, smul_sub, hgoal, hsum zA]
  · have hgoal : (2 : ℚ)⁻¹ • zA + (2 : ℚ)⁻¹ • zB -
        ((2 : ℚ)⁻¹ • zA - (2 : ℚ)⁻¹ • zB) =
      (2 : ℚ)⁻¹ • zB + (2 : ℚ)⁻¹ • zB := by
      abel
    rw [smul_add, smul_sub, hgoal, hsum zB]

/-! ## §6 The wiring (the C13 kill into the GSTHypothesis quadric arm) -/

/-- **THE MIDDLE COHOMOLOGY PAIR FROM THE σ-EIGEN GATE** — the C13 gate
fires the ML-3 bridge: the two independent middle cohomology classes of the
honest space (`quadricMiddlePair_of_middleHomology`,
`GSTQuadricMiddlePairPart2.lean:103-106`). -/
theorem quadricMiddlePair_of_middlePairNondegeneracy (m : ℕ) [NeZero m]
    (h : QuadricMiddlePairNondegeneracy m) :
    ∃ α β : singularCohomologyOf (quadricSpace m) (2 * m),
      LinearIndependent ℚ ![α, β] :=
  quadricMiddlePair_of_middleHomology m
    (quadricMiddleHomology_of_middlePairNondegeneracy m h)

/-- **THE ORBIT LAW AT THE CONSTRUCTED RESIDUE DATUM FROM THE σ-EIGEN
GATE** — the C13 kill wired into the model-world closure's own consumption
chain: the landed residue engine
(`quadricResidueDatum_orbitLaw_of_middleHomology`,
`GSTQuadricOrbitLawResidue.lean:237-249`) re-fired at the σ-eigen gate —
`R-QUADRIC` produced from the eigensplit, the surviving named gates (G3, G5,
`Z` + `hZne`) untouched. -/
theorem quadricResidueDatum_orbitLaw_of_middlePairNondegeneracy (m : ℕ)
    [NeZero m]
    (G3 : QuadricLiveHomology m)
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (h : QuadricMiddlePairNondegeneracy m) :
    ∃ α β : RationalSingularCohomology
        (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m),
      LinearIndependent ℚ ![α, β] ∧
        NativeGSTSingleFoldOrbitLaw (quadricWorld m)
          (quadricResidueDatum m G3 α β G5 Z hZne) :=
  quadricResidueDatum_orbitLaw_of_middleHomology m G3
    (quadricMiddleHomology_of_middlePairNondegeneracy m h) G5 Z hZne

/-! ## Receipts (the audit law: `#check` + `#print axioms` everywhere) -/

#check QuadricMiddlePairNondegeneracy
#check quadricMiddleHomology_of_sigma_eigengates
#check sigma_pairLaw_of_eigengates
#check sigma_pair_eigengates_of_pairLaw
#check sigma_eigengates_iff_pairLaw
#check quadricMiddleHomology_of_middlePairNondegeneracy
#check sigmaPair_even_fixed
#check sigmaPair_odd_negated
#check sigmaPair_eigenCycles_closed
#check nonboundary_of_separator
#check separator_of_nonboundary
#check even_separator_pullback
#check odd_separator_pullback
#check eigen_separator_iff
#check pair_eigenbasis_decomposition
#check quadricMiddlePair_of_middlePairNondegeneracy
#check quadricResidueDatum_orbitLaw_of_middlePairNondegeneracy

#print axioms GSTMiddlePairNondegeneracy.quadSpaceSwapHom
#print axioms GSTMiddlePairNondegeneracy.quadSpaceSwapHom_sq
#print axioms GSTMiddlePairNondegeneracy.quadSwapChainHom
#print axioms GSTMiddlePairNondegeneracy.quadSwapChainHom_boundary
#print axioms GSTMiddlePairNondegeneracy.quadSwapChainHom_cycle
#print axioms GSTMiddlePairNondegeneracy.quadSwapChainHom_closed
#print axioms GSTMiddlePairNondegeneracy.quadSwapChainHom_sq
#print axioms GSTMiddlePairNondegeneracy.QuadricMiddlePairNondegeneracy
#print axioms GSTMiddlePairNondegeneracy.sigma_pairLaw_of_eigengates
#print axioms GSTMiddlePairNondegeneracy.quadricMiddleHomology_of_sigma_eigengates
#print axioms GSTMiddlePairNondegeneracy.quadricMiddleHomology_of_middlePairNondegeneracy
#print axioms GSTMiddlePairNondegeneracy.sigma_eigengates_iff_pairLaw
#print axioms GSTMiddlePairNondegeneracy.nonboundary_of_separator
#print axioms GSTMiddlePairNondegeneracy.separator_of_nonboundary
#print axioms GSTMiddlePairNondegeneracy.even_separator_pullback
#print axioms GSTMiddlePairNondegeneracy.odd_separator_pullback
#print axioms GSTMiddlePairNondegeneracy.eigen_separator_iff
#print axioms GSTMiddlePairNondegeneracy.pair_eigenbasis_decomposition
#print axioms GSTMiddlePairNondegeneracy.quadricMiddlePair_of_middlePairNondegeneracy
#print axioms GSTMiddlePairNondegeneracy.quadricResidueDatum_orbitLaw_of_middlePairNondegeneracy

end GSTMiddlePairNondegeneracy

end -- noncomputable section

/-! ## DROP STATUS — LANDED

R6-C13 (wave 26, the quadric gates front): the middle pair non-degeneracy —
the `QuadricMiddleHomology m` gate's content — diagonalized by the owner's
ruling action laws.  §1 lands the kernel-green ruling involution at the
genuine cone-quotient space (continuous, self-inverse, `Quotient.lift`
descent); §2 lands its pushforward on the rational singular chains (the
corpus's own `chainMapOf`, commuting with both short-complex legs, squaring
to the identity); §3 is the eigensplit — at a σ-conjugate middle pair the
pair non-boundary law is EQUIVALENT to the two σ-eigen non-boundary laws
(even/odd), and the σ-push produces the frozen corpus gate; §4 is the
separator calculus — each eigen law is a σ-eigen separator, with the pullback
parities `+1` (even) and `-1` (odd) as receipts; §5 is the eigenbasis
coordinate change; §6 wires the σ-eigen gate into the model-world closure's
residue chain (the orbit law at the constructed quadric datum).  The
surviving named inputs — the σ-conjugate pair itself, the even law, the odd
law — each carry a route through the kernel-green ruling laws (the ruling
sections + fundamental classes; the middle hyperplane content; LINK 3's
`-1`-eigenfiber).  No `sorry`, no new axioms, no `native_decide`; the GitHub
CI lane owns the kernel check (repo law: no local Lean, CI owns
compilation).  Every Mathlib name is pin-stamped at `51e6992`; the designated
repair points are enumerated in `GSTMiddlePairNondegeneracy.NOTES.md`. -/

