/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import Mathlib
import GSTDisconnectedSupply

/-!
# R6-D03 — THE VANDERMONDE DISCONNECTED SUPPLY: THE π₀ ≥ 2 COMPONENT FOLD

Wave-26, task R6-D03 (TODO-MASTER D03: "The π₀ ≥ 2 Vandermonde engine
(per-component projector letters; substrate `GSTDisconnectedSupply`)" —
the substrate is the wave-25 G5-7 held drop, its engine, letters, word and
crown are this wave's foundations).  THE KILL (the order, verbatim intent):
"the per-component projector letters at a π₀ ≥ 2 carrier — each component's
weight-`0` class supplied by its own projector letter, the fold supply
assembled from the components (the disconnected weight-`0` certificate
the lineZero twin's model instance pointed at)".  The lineZero twin
(`GSTWeightZeroFoldSupply.lean:714-726`, riding the push) names its own
`lineZero_cyclic_certificate` "THE MODEL INSTANCE of the disconnected-carrier
weight-`0` mechanism (AUDIT-W4I §1.1 debt 3 / repair order R2: the orbit of
one seed spans `ℚ^M` through per-component letters at a disconnected
carrier)" — THIS module lands the faces that model instance points at, at
the genuinely disconnected carrier `finitePointWorld N` (`π₀ = N`):

* **§0 THE SEED'S COMPONENT DECOMPOSITION.**  The augmentation seed's class
  IS the sum of the component classes — the class-level identity behind the
  substrate's §3 constant-`1` read (`augmentation_seed_eq_sum_componentClass`),
  with the fiber-level objects named: the seed fiber element
  (`augmentationSeedFiber` — the substrate's certificate seed) and the
  component fiber classes (`componentClassFiber` — the `corePointClass` twin
  of the green assembly at the honest datum).

* **§1 THE PER-COMPONENT SUPPLY.**  EACH component's weight-`0` class is
  supplied by its own projector letter from the one seed: the `i`-th
  diagonal letter carries the augmentation seed's class to the `i`-th
  component class (`componentProjectorLetter_op_seed`,
  `E_{i,i} · (1,…,1) = e_i`), the fiber form included
  (`componentProjectorLetter_hodgeOperator_seed`).  THE R2 ROW: the letter
  images of the ONE seed span the whole weight-`0` fiber
  (`component_projector_seed_span_eq_top`) — the per-component orbit
  saturation the repair order names, by the substrate's own ambient
  component basis plus the committed engine's transport pattern.

* **§2 THE PROJECTOR FOLD, ASSEMBLED FROM THE COMPONENTS.**  The fold is
  the word certificate's Hodge operator (`projectorFold`) — the
  diagonal-distinct operator the Vandermonde engine consumes — and it is
  ASSEMBLED from the per-component projector letters: ambient
  (`projectorWord_op_eq_letterSum`, `Module.Basis.ext` at the substrate's
  component basis) and on the fiber (`projectorFold_eq_letterSum`, the
  weighted letter-operator sum), with the diagonal action on the component
  fiber classes (`projectorFold_apply_componentClassFiber`).

* **§3 THE FOLD SUPPLY ROW.**  The assembled fold lies in the span of the
  Hodge operators of the Hodge-compatible letters — the hT-shaped supply
  row of the lineZero twin (`GSTWeightZeroFoldSupply.lean:675-681`), at the
  disconnected carrier, with the per-component projector letters as the
  supplying family (`projectorFold_mem_supply`).

* **§4 THE NON-MONOGENIC FENCE (span level).**  At `π₀ ≥ 2` the span of
  the ONE seed alone is NOT the whole fiber (`augmentation_seed_span_ne_top`,
  through the substrate's class-level fence
  `augmentation_seed_not_generator_of_two_le`): the monogenic route of the
  universal discharge is dead there and the per-component letters are
  NECESSARY — the supply is not decorative.

* **§5 THE DISCONNECTED CROWN.**  At every genuinely disconnected carrier
  (`2 ≤ N`): the per-component supply saturates (§1), the seed alone is
  dead (§4), and the assembled fold is in the letter-operator supply span
  (§3) — the conjunction row `disconnected_perComponent_supply_of_two_le`,
  with the identification receipt: at the canonical distinct word-weights
  the supplied fold IS the substrate's Vandermonde word-certificate
  operator (`projectorFold_canonical_word`) — the certificate the
  substrate's §6 crown (`disconnected_weightZero_cyclic_of_two_le`)
  exhibits, whose engine-input operator is THIS fold.

## The honesty ledger

* No `sorry`, no new `axiom`, no `native_decide`, no kernel bypass.
* CONSTRUCTED, not gated: the letters are the substrate's
  `componentProjectorLetter` (a projection of the corpus's CI-green
  `pointPairLetter`), the word is the substrate's `lettersOf` fold, the
  fold's sum decomposition is PROVEN (`Module.Basis.ext` + the substrate's
  own operator receipts), never built into a definition.
* Every compatibility input is the corpus's own forced-`⊤` weight-`0`
  fiber law (`rationalHodgeSubspace_eq_top_of_degree_zero`,
  GSTFinitePointHodgeData.lean:460-465) — no purity row consumed, no
  circularity (the W6-B certified verdict, re-verified here).
* The substrate's statements are untouched; this module adds the supply
  faces around its crown (no restatement of any substrate or green
  statement — the successor-fold supply at the point world via the
  off-diagonal letters is the green assembly's own row, a different family
  and a different fold).
* The kernel verdict is CI's (no local Lean toolchain in the sandbox).
  CI REPAIR POINTS (R1-R8) at the module footer.

Expected axiom set of every receipt: `[propext, Classical.choice,
Quot.sound]` — the corpus standard.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFinitePointShiftWord
open GSTDisconnectedSupply

namespace GSTVandermondeDisconnectedSupply

/-! ## §0 The seed's component decomposition and the fiber objects -/

/-- **THE AUGMENTATION SEED IS THE SUM OF THE COMPONENT CLASSES.**  The
class-level identity behind the substrate's constant-`1` read: the seed
and the component-class sum read identically under the honest `H⁰` iso
(the substrate's `finitePointAugmentationCycle_class_read` and the green
point-class read `zeroCycleClass_point`), so the iso's injectivity
identifies them.  THE PER-COMPONENT SUPPLY'S SEED FACE: every component
class is a summand of the one native seed class. -/
theorem augmentation_seed_eq_sum_componentClass (N : ℕ) [NeZero N] :
    zeroCycleClass N (finitePointAugmentationCycle N) =
      ∑ i : Fin N, finitePointComponentClass N i := by
  have hL : (finitePointCohomologyIso N)
      (zeroCycleClass N (finitePointAugmentationCycle N)) =
      fun _ => (1 : ℚ) := finitePointAugmentationCycle_class_read N
  have hR : (finitePointCohomologyIso N)
      (∑ i : Fin N, finitePointComponentClass N i) =
      fun _ => (1 : ℚ) := by
    rw [map_sum]
    rw [Finset.sum_congr rfl (fun i _ => zeroCycleClass_point N i)]
    funext j
    show ((∑ i : Fin N, Pi.single i (1 : ℚ)) j) = (1 : ℚ)
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_apply, if_pos rfl]
    · intro i _ hij
      rw [Pi.single_apply, if_neg (fun hcon => hij hcon.symm)]
    · intro hcon
      exact absurd (Finset.mem_univ j) hcon
  exact (finitePointCohomologyIso N).injective (hL.trans hR.symm)

/-- **THE AUGMENTATION SEED FIBER ELEMENT** — the honest datum's weight-`0`
class of the all-component cycle, as a member of the forced-`⊤` fiber:
the substrate's word-certificate seed, NAMED (the certificate's seed field
is this element definitionally — `projectorWordCertificate_seed_eq`). -/
noncomputable def augmentationSeedFiber (N : ℕ) [NeZero N] :
    ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0 :=
  ⟨(finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N),
    finitePointAugmentationCycle_seed_hodge N⟩

/-- The seed fiber element's underlying class (definitional). -/
theorem augmentationSeedFiber_val (N : ℕ) [NeZero N] :
    (augmentationSeedFiber N).1 =
      (finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N) :=
  rfl

/-- **THE `i`-TH COMPONENT FIBER CLASS** — the point-class element of the
honest datum's weight-`0` fiber (the `corePointClass` twin of the green
capacity assembly, GSTFinitePointCapacityAssembly.lean:149-162, at the
general `N`-point world): membership free by the forced-`⊤` fiber law. -/
noncomputable def componentClassFiber (N : ℕ) [NeZero N] (i : Fin N) :
    ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0 :=
  ⟨finitePointComponentClass N i,
    by
      change finitePointComponentClass N i ∈ rationalHodgeSubspace ((finitePointHodgeData N).hodgeBigrading 0)
      rw [rationalHodgeSubspace_eq_top_of_degree_zero (finitePointHodgeData N)]
      exact Submodule.mem_top⟩

/-- The component fiber class's underlying class (definitional). -/
theorem componentClassFiber_val (N : ℕ) [NeZero N] (i : Fin N) :
    (componentClassFiber N i).1 = finitePointComponentClass N i :=
  rfl

/-! ## §1 The per-component supply (each component's class from its own
projector letter) -/

/-- **EACH COMPONENT'S WEIGHT-`0` CLASS IS SUPPLIED BY ITS OWN PROJECTOR
LETTER.**  The `i`-th per-component projector letter carries the
augmentation seed's class to the `i`-th component class: `E_{i,i}` applied
to the constant-`1` read picks the `i`-th indicator.  Proof: the seed is
the component-class sum (§0), the operator is linear, and the matrix-unit
receipts of the substrate (`componentProjectorLetter_op_self`,
`componentProjectorLetter_op_ne`) kill every summand but the `i`-th
(`Finset.sum_eq_single`).  The one-step `exact hstep` crosses the
`cycleClass 0 ≡ zeroCycleClass` seam at default transparency (the
substrate's P2 receipt; `finitePointHodgeData_cycleClass_zero` is `rfl`,
GSTFinitePointHodgeData.lean:433-434). -/
theorem componentProjectorLetter_op_seed (N : ℕ) [NeZero N] (i : Fin N) :
    (componentProjectorLetter N i).cohomologyOperator
        ((finitePointHodgeData N).cycleClass 0 (finitePointAugmentationCycle N)) =
      finitePointComponentClass N i := by
  have hstep : (componentProjectorLetter N i).cohomologyOperator
      (zeroCycleClass N (finitePointAugmentationCycle N)) =
      finitePointComponentClass N i := by
    have hop : (componentProjectorLetter N i).cohomologyOperator =
        matrixUnitOp N i i := rfl
    erw [hop, augmentation_seed_eq_sum_componentClass N, map_sum]
    rw [Finset.sum_eq_single i]
    · exact matrixUnitOp_ptClass_eq N i i i rfl
    · intro j _ hij
      exact matrixUnitOp_ptClass_eq_zero N i i j (fun hcon => hij hcon.symm)
    · intro hcon
      exact absurd (Finset.mem_univ i) hcon
  exact hstep

/-- **THE PROJECTOR LETTER'S HODGE OPERATOR AT THE SEED — the value
read.**  The letter's Hodge operator carries the seed fiber element's
underlying class to the component class (the `hodgeOperator` field's
definitional value receipt, the green
`corePointPairLetter_hodgeOp_val` twin,
GSTFinitePointCapacityAssembly.lean:413-423). -/
theorem componentProjectorLetter_hodgeOperator_seed_val (N : ℕ) [NeZero N]
    (i : Fin N) :
    ((componentProjectorLetter N i).hodgeOperator
        (componentProjectorLetter_hodgeCompatible N i)
        (augmentationSeedFiber N)).1 =
      finitePointComponentClass N i := by
  show (componentProjectorLetter N i).cohomologyOperator
      (augmentationSeedFiber N).1 = _
  rw [augmentationSeedFiber_val N]
  exact componentProjectorLetter_op_seed N i

/-- **THE FIBER FORM OF THE PER-COMPONENT SUPPLY.**  The projector letter's
Hodge operator carries the ONE seed fiber element to the `i`-th component
fiber class — the supply read inside the weight-`0` fiber. -/
theorem componentProjectorLetter_hodgeOperator_seed (N : ℕ) [NeZero N]
    (i : Fin N) :
    (componentProjectorLetter N i).hodgeOperator
        (componentProjectorLetter_hodgeCompatible N i)
        (augmentationSeedFiber N) =
      componentClassFiber N i := by
  apply Subtype.ext
  show (componentProjectorLetter N i).cohomologyOperator
      (augmentationSeedFiber N).1 = _
  rw [augmentationSeedFiber_val N, componentClassFiber_val N i]
  exact componentProjectorLetter_op_seed N i

/-- **THE COMPONENT CLASSES SPAN THE WHOLE AMBIENT `H⁰`.**  Every vector is
its own coordinate combination over the substrate's component basis
(`Module.Basis.sum_repr` at `finitePointComponentBasis`), and the basis
vectors ARE the component classes (`finitePointComponentBasis_apply`) —
the ambient face of the R2 row. -/
theorem component_class_span_eq_top (N : ℕ) [NeZero N] :
    Submodule.span ℚ (Set.range fun i : Fin N => finitePointComponentClass N i) =
      ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro w
  have hdecomp : w = ∑ i : Fin N,
      ((finitePointComponentBasis N).repr w) i • finitePointComponentBasis N i :=
    ((finitePointComponentBasis N).sum_repr w).symm
  rw [hdecomp]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  rw [finitePointComponentBasis_apply N i]
  exact Submodule.subset_span (Set.mem_range_self i)

/-- **THE R2 ROW — THE ORBIT OF ONE SEED THROUGH THE PER-COMPONENT LETTERS
SPANS THE WHOLE WEIGHT-`0` FIBER.**  At the genuinely disconnected carrier
the letter images of the ONE augmentation seed span the fiber: every
ambient class lies in the component-class span (§1's ambient face), and
the committed engine's own transport pattern
(`Submodule.span_induction` — the substrate's §1 body, at the projector
letters) lifts each component class to its own projector letter's value at
the seed.  AUDIT-W4I §1.1 debt 3 / repair-order R2, discharged at the
honest point world (the lineZero twin's model instance realized). -/
theorem component_projector_seed_span_eq_top (N : ℕ) [NeZero N] :
    Submodule.span ℚ (Set.range fun i : Fin N =>
      (componentProjectorLetter N i).hodgeOperator
        (componentProjectorLetter_hodgeCompatible N i)
        (augmentationSeedFiber N)) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hx1 : (x.1 : RationalSingularCohomology (finitePointAnalytification N) 0) ∈ Submodule.span ℚ
      (Set.range fun i : Fin N => finitePointComponentClass N i) := by
    rw [component_class_span_eq_top N]
    exact Submodule.mem_top
  have key : ∀ w : RationalSingularCohomology (finitePointAnalytification N) 0,
      w ∈ Submodule.span ℚ
        (Set.range fun i : Fin N => finitePointComponentClass N i) →
      ∃ z : ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0,
        z.1 = w ∧ z ∈ Submodule.span ℚ
          (Set.range fun i : Fin N =>
            (componentProjectorLetter N i).hodgeOperator
              (componentProjectorLetter_hodgeCompatible N i)
              (augmentationSeedFiber N)) := by
    intro w hw
    refine Submodule.span_induction
      (p := fun y _ => ∃ z : ClassicalHodgeFiber (finitePointWorld N)
          (finitePointHodgeData N) 0,
        z.1 = y ∧ z ∈ Submodule.span ℚ
          (Set.range fun i : Fin N =>
            (componentProjectorLetter N i).hodgeOperator
              (componentProjectorLetter_hodgeCompatible N i)
              (augmentationSeedFiber N)))
      ?_ ?_ ?_ ?_ hw
    · intro y hy
      obtain ⟨i, hi⟩ := Set.mem_range.1 hy
      refine ⟨(componentProjectorLetter N i).hodgeOperator
        (componentProjectorLetter_hodgeCompatible N i) (augmentationSeedFiber N),
        ?_, ?_⟩
      · rw [← hi]
        exact componentProjectorLetter_hodgeOperator_seed_val N i
      · exact Submodule.subset_span (Set.mem_range_self i)
    · exact ⟨0, rfl, Submodule.zero_mem _⟩
    · intro u v _ _ hp hq
      obtain ⟨zp, hzp1, hzp2⟩ := hp
      obtain ⟨zq, hzq1, hzq2⟩ := hq
      exact ⟨zp + zq, by
          show zp.1 + zq.1 = u + v
          rw [hzp1, hzq1], Submodule.add_mem _ hzp2 hzq2⟩
    · intro c y _ hp
      obtain ⟨zp, hzp1, hzp2⟩ := hp
      exact ⟨c • zp, by
          show c • zp.1 = c • y
          rw [hzp1], Submodule.smul_mem _ c hzp2⟩
  obtain ⟨z, hz1, hzmem⟩ := key x.1 hx1
  have hzx : z = x := Subtype.ext hz1
  subst hzx
  exact hzmem

/-! ## §2 The projector fold, assembled from the components -/

/-- **THE PROJECTOR WORD CERTIFICATE, NAMED.**  The substrate's word-form
Vandermonde certificate at the projector word with weights `q` and the
augmentation seed — the object the substrate's §6 crown exhibits
existentially, named here as the canonical witness (a naming, never a
restatement: the substrate's `hasVandermondeWeightZeroWordChart_finitePoint`
constructs exactly this configuration). -/
noncomputable def projectorWordCertificate (N : ℕ) [NeZero N] (q : Fin N → ℚ) :
    RealizedCorrespondenceKrylovCertificate (finitePointWorld N)
      (finitePointHodgeData N) 0 :=
  vandermondeWordCertificate (projectorWord N q)
    (word_hodge_of_weight_zero (projectorWord N q))
    (finitePointAugmentationCycle N) (finitePointAugmentationCycle_seed_hodge N)

/-- The certificate's seed IS the augmentation seed fiber element
(definitional). -/
theorem projectorWordCertificate_seed_eq (N : ℕ) [NeZero N] (q : Fin N → ℚ) :
    (projectorWordCertificate N q).seed = augmentationSeedFiber N :=
  rfl

/-- **THE PROJECTOR FOLD** — the word certificate's Hodge operator: the
folded operator of the per-component projector letters carrying the
weights `q`, the diagonal-distinct operator the Vandermonde engine
consumes, as a member of the fiber endomorphism module (the hT0 twin's
ambient: `Module.End ℚ (ClassicalHodgeFiber …)`). -/
noncomputable def projectorFold (N : ℕ) [NeZero N] (q : Fin N → ℚ) :
    Module.End ℚ (ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0) :=
  (projectorWordCertificate N q).hodgeOperator

/-- **THE FOLD IS THE WEIGHTED LETTER SUM (AMBIENT).**  The projector
word's folded cohomological operator is the finite sum of the per-component
projector letters' operators with their word-weights — the assembly
receipt, PROVEN by `Module.Basis.ext` at the substrate's component basis
(both sides act diagonally on the classes: the substrate's
`projectorWord_op_componentClass` on the left, the substrate's
`componentProjectorLetter_op_self`/`_op_ne` and `Finset.sum_eq_single` on
the right).  The operator equation is never built into the definitions. -/
theorem projectorWord_op_eq_letterSum (N : ℕ) [NeZero N] (q : Fin N → ℚ) :
    (realizedWordPair (projectorWord N q)).cohomologyOperator =
      ∑ i : Fin N, q i • (componentProjectorLetter N i).cohomologyOperator := by
  have hL : ∀ j : Fin N,
      (realizedWordPair (projectorWord N q)).cohomologyOperator
        (finitePointComponentClass N j) = q j • finitePointComponentClass N j :=
    fun j => projectorWord_op_componentClass N q j
  have hR : ∀ j : Fin N,
      (∑ i : Fin N, q i • (componentProjectorLetter N i).cohomologyOperator)
        (finitePointComponentClass N j) = q j • finitePointComponentClass N j := by
    intro j
    erw [LinearMap.sum_apply]
    rw [Finset.sum_eq_single j]
    · erw [LinearMap.smul_apply, componentProjectorLetter_op_self N j]
      rfl
    · intro i _ hij
      erw [LinearMap.smul_apply,
        componentProjectorLetter_op_ne N i j hij, smul_zero]
      <;> rfl
    · intro hcon
      exact absurd (Finset.mem_univ j) hcon
  apply Module.Basis.ext (finitePointComponentBasis N)
  intro j
  rw [finitePointComponentBasis_apply N j]
  erw [hR j]
  exact hL j

/-- The fiber-sum value bridge: the underlying class of a weighted fiber
sum is the weighted sum of the underlying classes (the `map_sum` read
through `Submodule.subtype` — the green assembly's iso-of-fiber-sum
pattern, GSTFinitePointCapacityAssembly.lean:502, at the subtype).  Private
to this module (the `equivFun_symm_apply` discipline). -/
private theorem fiber_sum_val (N : ℕ) [NeZero N] (c : Fin N → ℚ)
    (g : Fin N → ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0) :
    (∑ i : Fin N, c i • g i).1 = ∑ i : Fin N, c i • (g i).1 := by
  show (Submodule.subtype
      (rationalHodgeSubspace ((finitePointHodgeData N).hodgeBigrading 0)))
      (∑ i : Fin N, c i • g i) = ∑ i : Fin N, c i • (g i).1
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- **THE FOLD IS THE WEIGHTED LETTER SUM (THE FIBER).**  The projector fold
IS the sum of the per-component projector letters' Hodge operators with
their word-weights — the assembly of the fold FROM THE COMPONENTS, at the
hT0 twin's fiber-endomorphism module.  The proof is the ambient assembly
receipt (§2) read pointwise through the definitional value receipts of the
Hodge-operator fields. -/
theorem projectorFold_eq_letterSum (N : ℕ) [NeZero N] (q : Fin N → ℚ) :
    projectorFold N q =
      ∑ i : Fin N, q i • (componentProjectorLetter N i).hodgeOperator
        (componentProjectorLetter_hodgeCompatible N i) := by
  have hopval : ∀ alpha :
      ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0,
      (projectorFold N q alpha).1 =
        (realizedWordPair (projectorWord N q)).cohomologyOperator alpha.1 :=
    fun _ => rfl
  have hletval : ∀ (i : Fin N) (alpha :
      ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0),
      ((componentProjectorLetter N i).hodgeOperator
        (componentProjectorLetter_hodgeCompatible N i) alpha).1 =
        (componentProjectorLetter N i).cohomologyOperator alpha.1 :=
    fun _ _ => rfl
  have hsmul : ∀ (i : Fin N) (alpha :
      ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0),
      ((q i • (componentProjectorLetter N i).hodgeOperator
          (componentProjectorLetter_hodgeCompatible N i) :
          Module.End ℚ
            (ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0))
        alpha).1 =
      q i • ((componentProjectorLetter N i).hodgeOperator
        (componentProjectorLetter_hodgeCompatible N i) alpha).1 :=
    fun _ _ => rfl
  refine LinearMap.ext fun alpha => ?_
  apply Subtype.ext
  rw [hopval alpha, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  rw [fiber_sum_val N q (fun i => (componentProjectorLetter N i).hodgeOperator (componentProjectorLetter_hodgeCompatible N i) alpha)]
  erw [projectorWord_op_eq_letterSum N q, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, hletval i alpha]

/-- **THE FOLD ACTS DIAGONALLY ON THE COMPONENT FIBER CLASSES.**  The
assembled fold carries the `j`-th component fiber class to its own
weighted multiple — the engine's diagonal action on the fiber (the
substrate's `projectorWord_op_componentClass` read through the
definitional field receipts; the one-step `exact` is the substrate's P2
discipline). -/
theorem projectorFold_apply_componentClassFiber (N : ℕ) [NeZero N]
    (q : Fin N → ℚ) (j : Fin N) :
    projectorFold N q (componentClassFiber N j) =
      q j • componentClassFiber N j := by
  apply Subtype.ext
  exact projectorWord_op_componentClass N q j

/-! ## §3 The fold supply row (the hT shape at the disconnected carrier) -/

/-- **THE FOLD SUPPLY ROW.**  The assembled projector fold lies in the span
of the Hodge operators of the Hodge-compatible realized letters — the
verbatim hT0 shape of the lineZero twin
(GSTWeightZeroFoldSupply.lean:675-681) at the disconnected carrier, with
the supplying family the per-component projector letters: the fold IS
their weighted sum (§2), and the span absorbs the sum (the green
assembly's `coreSuccessorFold_mem_span` closing idiom,
GSTFinitePointCapacityAssembly.lean:546-565).  At every `N ≥ 1`; the
π₀ ≥ 2 content rides §4's fence. -/
theorem projectorFold_mem_supply (N : ℕ) [NeZero N] (q : Fin N → ℚ) :
    projectorFold N q ∈ Submodule.span ℚ (Set.range (fun r :
      {r : RealizedFiniteClosedCorrespondence (finitePointWorld N)
          (finitePointHodgeData N) 0 // r.HodgeCompatible} =>
        r.1.hodgeOperator r.2)) := by
  rw [projectorFold_eq_letterSum N q]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  apply Submodule.subset_span
  exact ⟨⟨componentProjectorLetter N i, componentProjectorLetter_hodgeCompatible N i⟩,rfl⟩

/-! ## §4 The non-monogenic fence (span level) -/

/-- **THE SEED ALONE IS DEAD AT `π₀ ≥ 2`.**  The span of the ONE
augmentation seed fiber element is NOT the whole weight-`0` fiber: the
second component's fiber class lies in every top-span, but its membership
in the singleton span would exhibit it as a scalar multiple of the seed —
killed by the substrate's class-level fence
(`augmentation_seed_not_generator_of_two_le`).  THE MONOGENIC ROUTE OF THE
UNIVERSAL DISCHARGE IS DEAD at every genuinely disconnected carrier: the
per-component projector letters are NECESSARY, the supply is not
decorative. -/
theorem augmentation_seed_span_ne_top (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    Submodule.span ℚ ({augmentationSeedFiber N} :
      Set (ClassicalHodgeFiber (finitePointWorld N)
        (finitePointHodgeData N) 0)) ≠ ⊤ := by
  intro htop
  have hmem : componentClassFiber N ⟨1, by omega⟩ ∈
      Submodule.span ℚ ({augmentationSeedFiber N} :
        Set (ClassicalHodgeFiber (finitePointWorld N)
          (finitePointHodgeData N) 0)) := by
    rw [htop]
    exact Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact augmentation_seed_not_generator_of_two_le N hN c
    (congrArg (fun z : ClassicalHodgeFiber (finitePointWorld N)
        (finitePointHodgeData N) 0 => z.1) hc).symm

/-! ## §5 The disconnected crown -/

/-- **THE DISCONNECTED-CARRIER WEIGHT-`0` SUPPLY, AT `π₀ ≥ 2`.**  At every
genuinely disconnected carrier: (a) the ONE augmentation seed supplies
every component's class through its own per-component projector letter and
the letter images of the seed span the whole weight-`0` fiber (§1, the R2
row); (b) the seed alone is dead — the monogenic route is refuted and the
letters are NECESSARY (§4); (c) the assembled projector fold — the
diagonal-distinct operator of the Vandermonde engine at the canonical
distinct word-weights — lies in the letter-operator supply span (§3).  The
certificate itself is the substrate's crown
(`disconnected_weightZero_cyclic_of_two_le`); this row is the supply
conjunction around it. -/
theorem disconnected_perComponent_supply_of_two_le (N : ℕ) [NeZero N]
    (hN : 2 ≤ N) :
    Submodule.span ℚ (Set.range fun i : Fin N =>
      (componentProjectorLetter N i).hodgeOperator
        (componentProjectorLetter_hodgeCompatible N i)
        (augmentationSeedFiber N)) = ⊤ ∧
    Submodule.span ℚ ({augmentationSeedFiber N} :
      Set (ClassicalHodgeFiber (finitePointWorld N)
        (finitePointHodgeData N) 0)) ≠ ⊤ ∧
    projectorFold N (canonicalWordWeight N) ∈ Submodule.span ℚ (Set.range (fun r :
      {r : RealizedFiniteClosedCorrespondence (finitePointWorld N)
          (finitePointHodgeData N) 0 // r.HodgeCompatible} =>
        r.1.hodgeOperator r.2)) :=
  ⟨component_projector_seed_span_eq_top N,
    augmentation_seed_span_ne_top N hN,
    projectorFold_mem_supply N (canonicalWordWeight N)⟩

/-- **THE SUPPLIED FOLD IS THE ENGINE'S CERTIFICATE OPERATOR.**  At the
canonical distinct word-weights, the fold-supplied projector fold IS the
Hodge operator of the substrate's Vandermonde word certificate — the
certificate the substrate's §6 crown
(`exists_cyclic_certificate_of_disconnected_projector_vandermonde`)
exhibits through the engine is the one whose operator is THIS assembled
fold.  Definitional (the two names are two deltas of the same term). -/
theorem projectorFold_canonical_word (N : ℕ) [NeZero N] :
    projectorFold N (canonicalWordWeight N) =
      (vandermondeWordCertificate (projectorWord N (canonicalWordWeight N))
        (word_hodge_of_weight_zero (projectorWord N (canonicalWordWeight N)))
        (finitePointAugmentationCycle N)
        (finitePointAugmentationCycle_seed_hodge N)).hodgeOperator :=
  rfl

/-! ## Receipts (the audit law: `#check` + `#print axioms` on every theorem) -/

#check @GSTVandermondeDisconnectedSupply.augmentation_seed_eq_sum_componentClass
#check @GSTVandermondeDisconnectedSupply.augmentationSeedFiber
#check @GSTVandermondeDisconnectedSupply.augmentationSeedFiber_val
#check @GSTVandermondeDisconnectedSupply.componentClassFiber
#check @GSTVandermondeDisconnectedSupply.componentClassFiber_val
#check @GSTVandermondeDisconnectedSupply.componentProjectorLetter_op_seed
#check @GSTVandermondeDisconnectedSupply.componentProjectorLetter_hodgeOperator_seed_val
#check @GSTVandermondeDisconnectedSupply.componentProjectorLetter_hodgeOperator_seed
#check @GSTVandermondeDisconnectedSupply.component_class_span_eq_top
#check @GSTVandermondeDisconnectedSupply.component_projector_seed_span_eq_top
#check @GSTVandermondeDisconnectedSupply.projectorWordCertificate
#check @GSTVandermondeDisconnectedSupply.projectorWordCertificate_seed_eq
#check @GSTVandermondeDisconnectedSupply.projectorFold
#check @GSTVandermondeDisconnectedSupply.projectorWord_op_eq_letterSum
#check @GSTVandermondeDisconnectedSupply.projectorFold_eq_letterSum
#check @GSTVandermondeDisconnectedSupply.projectorFold_apply_componentClassFiber
#check @GSTVandermondeDisconnectedSupply.projectorFold_mem_supply
#check @GSTVandermondeDisconnectedSupply.augmentation_seed_span_ne_top
#check @GSTVandermondeDisconnectedSupply.disconnected_perComponent_supply_of_two_le
#check @GSTVandermondeDisconnectedSupply.projectorFold_canonical_word

#print axioms GSTVandermondeDisconnectedSupply.augmentation_seed_eq_sum_componentClass
#print axioms GSTVandermondeDisconnectedSupply.augmentationSeedFiber_val
#print axioms GSTVandermondeDisconnectedSupply.componentClassFiber_val
#print axioms GSTVandermondeDisconnectedSupply.componentProjectorLetter_op_seed
#print axioms GSTVandermondeDisconnectedSupply.componentProjectorLetter_hodgeOperator_seed_val
#print axioms GSTVandermondeDisconnectedSupply.componentProjectorLetter_hodgeOperator_seed
#print axioms GSTVandermondeDisconnectedSupply.component_class_span_eq_top
#print axioms GSTVandermondeDisconnectedSupply.component_projector_seed_span_eq_top
#print axioms GSTVandermondeDisconnectedSupply.projectorWordCertificate_seed_eq
#print axioms GSTVandermondeDisconnectedSupply.projectorWord_op_eq_letterSum
#print axioms GSTVandermondeDisconnectedSupply.fiber_sum_val
#print axioms GSTVandermondeDisconnectedSupply.projectorFold_eq_letterSum
#print axioms GSTVandermondeDisconnectedSupply.projectorFold_apply_componentClassFiber
#print axioms GSTVandermondeDisconnectedSupply.projectorFold_mem_supply
#print axioms GSTVandermondeDisconnectedSupply.augmentation_seed_span_ne_top
#print axioms GSTVandermondeDisconnectedSupply.disconnected_perComponent_supply_of_two_le
#print axioms GSTVandermondeDisconnectedSupply.projectorFold_canonical_word

end GSTVandermondeDisconnectedSupply

end -- noncomputable section

/-!
## CI REPAIR POINTS (designated, apply only on a red)

* **R1 — the one-step `exact` crossings over the `cycleClass 0 ≡
  zeroCycleClass` seam.**  `componentProjectorLetter_op_seed`'s closing
  `exact hstep` and
  `projectorFold_apply_componentClassFiber`'s closing `exact` cross the
  datum-vs-constant clan seam in one step at default transparency (the
  seam is `rfl` — `finitePointHodgeData_cycleClass_zero`,
  GSTFinitePointHodgeData.lean:433-434; the substrate's P2 receipt).  If a
  unifier stalls: insert `rw [← finitePointHodgeData_cycleClass_zero]` at
  the goal FIRST (the goal-side subterm is at the datum spelling, so the
  plain rewrite direction fires), THEN the exact.
* **R2 — the multi-layer `rfl` value receipts.**  `hopval`/`hletval`/`hsmul`
  (`fun _ => rfl` over projectorFold + certificate + `hodgeOperator` field
  iotas + subtype projections + the End-smul iota) mirror the green
  `corePointPairLetter_hodgeOp_val` (GSTFinitePointCapacityAssembly.lean:
  413-423) and the substrate §1 transport's `show`-steps.  If one stalls:
  replace the rfl with the two-step `show` at the field spelling + the
  named lemma (`Submodule.subtype_apply`-shaped `rfl`s never needed names
  in the green twins).
* **R3 — `fiber_sum_val`'s `show`-reduction.**  The `show` rewrites the
  subtype projection into the `Submodule.subtype` application (defeq),
  then `map_sum` (green-attested at GSTFinitePointCapacityAssembly.lean:
  502 on the fiber sum) and per-summand `rfl`s.  Fallback:
  `LinearMap.map_smul (Submodule.subtype _) (c i) (g i)` for the
  per-summand step, or the explicit
  `rw [Submodule.subtype_apply]`-spelling if rc2's `Submodule.subtype`
  unfolds differently.
* **R4 — the End-sum application rewrites.**
  `projectorWord_op_eq_letterSum`/`projectorFold_eq_letterSum` consume
  `LinearMap.sum_apply` + `LinearMap.smul_apply` (green-attested:
  GSTPersistentHilbertReturn's `successorFold_apply` simp set;
  GSTQuadricHodgeData.lean:218-223).  If a `rw` stalls on the
  `Module.End` abbrev: `simp only [LinearMap.sum_apply,
  LinearMap.smul_apply]` first, then the `Finset.sum_eq_single`/
  `Finset.sum_congr` steps.
* **R5 — `Module.Basis.ext` at the cross-clan operators.**
  `projectorWord_op_eq_letterSum` applies the basis extension at the
  substrate's ambient component basis while the goal's operators are at
  the datum-clan `(2 * 0)` spelling (defeq: the analytification + cast
  seams are `rfl`-proven, GSTFinitePointHodgeData.lean:433-437).  If
  `apply` stalls: `show` the equation at the constant-clan
  `RationalSingularCohomology (finitePointAnalytification N) 0 →ₗ[ℚ] …`
  spelling FIRST, then apply.
* **R6 — the span fence's congrArg chain.**
  `augmentation_seed_span_ne_top`'s closing exact eats the smul-iota +
  abbrev-delta chain ((`c • seedFiber`).1 ≡ c • seed class;
  (`componentClassFiber N ⟨1, _⟩`).1 ≡ the substrate's class spelling).  If
  it stalls: `show` at the two `_val` spellings +
  `rw [augmentationSeedFiber_val, componentClassFiber_val]`, then the
  substrate's fence.
* **R7 — `Submodule.mem_span_singleton`'s ∃-orientation.**  The obtain
  reads `∃ c, c • seed = component` (green-attested orientation at
  GSTQuadricHodgeData.lean:164/270).  If rc2 flips it: swap the `.symm`
  on the congrArg and drop it from the fence application accordingly.
* **R8 — the saturation row's span_induction motive.**  The four-bullet
  transport is the substrate §1's committed-engine body verbatim at the
  projector letters; if the `p :=` ascription's `z.1 = y` motive stalls at
  the fiber-val defeqs, insert `show zp.1 + zq.1 = u + v` /
  `show c • zp.1 = c • y` before the rewrites (already present) and
  `Subtype.val`-spell the `z.1 = y` field at each witness.

REGISTRATION NOTE (per the corpus recipe, on CI integration): register
BOTH new roots IN ORDER — append `"GSTDisconnectedSupply"` after
`"GSTWeightZeroVandermondeDischarge"` at lakefile.toml:2143-2144, then
append `"GSTVandermondeDisconnectedSupply"` after it — and regenerate
the module inventory (scripts/gst-proof/import-map.py) in the SAME commit.
The import cone adds only the substrate's cone
(GSTWeightZeroVandermondeDischarge, GSTFinitePointShiftWord — both
existing registered roots) plus the substrate itself.  STRIKE LAW: the
substrate registers FIRST; this module is a ROOT after it; no lane entry
imports either.

Expected axiom audit: `[propext, Classical.choice, Quot.sound]` only —
the `#print axioms` receipts above are the CI verdict's mirror.
-/
