/-
Copyright 2026. The HC-Proof campaign. All rights reserved.
-/
import GSTQuadricRulingLetterSupply

/-!
# R6-B17 — THE RULING PROJECTORS REALIZED: P₁ ∘ S ∘ P₀ = E₁₀

ROUND-5 Task 4 (verbatim order, research/proof-assembly/ROUND5-DIRECTIVE.md:62-64):

> `P₁ ∘ S ∘ P₀ = E₁₀`
>
> Construct the necessary ruling projectors and prove the geometric
> realization of the composed operator.

THE KILL.  The necessary ruling projectors are the two STANDARD-basis (ruling)
projectors of the quadric ruling basis — `P₀ = E₀₀ = diagLetter b 0` and
`P₁ = E₁₁ = diagLetter b 1` (the matrix-unit sandwich `E₁₀ = P₁ ∘ S ∘ P₀`
needs the STANDARD block projectors, NOT the eigenprojectors: the eigen
sandwich dies, `eigen_sandwich_zero`, GSTQuadricCompositionSupply.lean:81-94).
Both are REALIZED: the corpus's ruling letter supply layer
(`GSTQuadricRulingLetterSupply.lean:627-720`) manufactures them as genuine
Hodge-compatible realized closed correspondences
(`quadricProjLetterC` = E₁₁, `quadricDiagLetterC` = E₀₀) from the two named
gate geometries (`QuadricRulingProjLetterRealized`, `QuadricRulingDiagLetterRealized`),
with the exact `hodgeOperator` equations to the matrix letters of the quadric
ruling basis.  This module ASSEMBLES the composed operator at the pairing
algebra — `CycleClassOperatorPair.comp`
(GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:243-250, the product
the ROUND-5 order names) — and proves its GEOMETRIC REALIZATION:

* `rulingCompositePair` — `P₁ ∘ S ∘ P₀` as a `CycleClassOperatorPair`,
  manufactured from the two realized ruling projector letters and the corpus's
  own realized ruling swap letter `quadricRulingSwapLetterC` (Route C, the
  involution's graph: `quadricRulingInvolution m`, GSTQuadricRulingInvolution.lean:427);
* `rulingCompositePair_cohomologyOperator` — the AMBIENT realization: the
  composed pair's cohomological operator IS the middle fold operator
  `quadricFoldOperator` (E₁₀ at the chosen dual pair), through the new
  three-fold cohomological sandwich `quadricFoldOperator_eq_projSwap_comp_diag`
  (built from the corpus's own two-fold decomposition
  `quadricFoldOperator_eq_proj_comp_swap`, GSTQuadricRulingLetterSupply.lean:404-412);
* `rulingCompositePair_fiber` — the FIBER realization: the composed pair acts
  on every middle Hodge fiber element as the off-diagonal letter
  `foldLetter (quadricRulingBasis …)` = E₁₀ (`foldLaw_apply`);
* `rulingProjectorsComposite_realized` — THE KILL STATEMENT: both ruling
  projectors realized with their projector equations AND the composed operator
  a realized cycle-class operator pair whose ambient operator is the fold
  operator and whose fiber action is exactly E₁₀;
* `rulingComposite_contrast` — the Round-4 span obstruction's last word: the
  off-diagonal letter is OUTSIDE the linear span of the three letters
  (`quadric_foldLetter_not_mem_diagSwap_span`), yet the composed operator
  REALIZES it — a linear-span obstruction is not an operator-algebra
  obstruction;
* §3 the REALIZED projector laws (idempotence, orthogonality, partition of
  unity of P₀ and P₁'s Hodge operators — the letter-level laws transferred
  through the corpus's `hodgeOperator` equations);
* §5 the CORRESPONDENCE-LEVEL seam: the composed operator realized by a
  SINGLE genuine realized closed correspondence through the corpus's own
  conditional composition constructor `RealizedFiniteClosedCorrespondence.comp`
  (GSTCorrespondenceComp.lean:150-158), discharging the corpus's named
  missing lemma `QuadricRulingLetterSupply` from the gates.

## Honesty ledger

Every statement is proved unconditionally EXCEPT the projector/carrier
constructions, whose inputs are the corpus's own NAMED GATES (Props, never
assumed away — the `K₀`/`K₁` gate geometries of the ruling letter supply layer,
the retraction route).  The pairing-algebra composition
(`CycleClassOperatorPair.comp`) is UNCONDITIONAL: the composed pair exists and
is realized at the pairing algebra for every gate data.  No `sorry`, no new
axioms, no `native_decide`, no `hres`-style assumed-away content — the gates
are named, carried openly.  Repo law: no local Lean — the GitHub CI lane owns
the kernel check.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTPersistentHilbertReturn
open GSTFinitePointWorldCarrier GSTFinitePointAnalytification GSTFinitePointHodgeData
open GSTFinitePointShiftWord GSTSurfaceAlgebraicProjectors GSTDiagonalSeedUnit
open GSTFinitePointCapacityAssembly GSTCanonicalGenuineFamily GSTAssemblyIntegration
open GSTQuadricWorld GSTQuadricRulingAction GSTQuadricRulingWordRouteC
open GSTQuadricHodgeData
open GSTQuadricSupplyDischarge
open GSTQuadricCompositionSupply
open GSTCorrespondenceComp
open GSTQuadricRulingLetterSupply

open GSTClassicalHodgeCycleOperatorNaturality
namespace GSTRulingProjectorsRealized

/-! ## §1 The abstract ruling-projector laws (the letter level) -/

section Abstract
variable {B : Type*} [AddCommGroup B] [Module ℚ B]

/-- **THE RULING PROJECTOR IS A PROJECTOR (idempotence).**  `E_{ii} ∘ E_{ii} =
E_{ii}` — the diagonal letter of the two-vector basis is idempotent (the
letter-level twin of the strike's `swapP₀_idem`, GSTCompositionStrike.lean:87-98;
the coordinate-reading idiom of `diagLetter_sum_eq_id`,
GSTQuadricSupplyDischarge.lean:99-107). -/
theorem diagLetter_idem (b : Module.Basis (Fin 2) ℚ B) (i : Fin 2) :
    (diagLetter b i).comp (diagLetter b i) = diagLetter b i := by
  refine Module.Basis.ext b (fun j => ?_)
  show (b.coord i) ((b.coord i) (b j) • b i) • b i = (b.coord i) (b j) • b i
  rw [map_smul, basis_coord_dual b i i, if_pos rfl, smul_eq_mul, mul_one]

/-- **THE RULING PROJECTORS ARE ORTHOGONAL.**  `E₀₀ ∘ E₁₁ = 0` and
`E₁₁ ∘ E₀₀ = 0` (the letter-level twin of the strike's
`swapProjectors_orthogonal`, GSTCompositionStrike.lean:113-124). -/
theorem diagLetter_orthogonal (b : Module.Basis (Fin 2) ℚ B) :
    (diagLetter b 0).comp (diagLetter b 1) = 0 ∧
      (diagLetter b 1).comp (diagLetter b 0) = 0 := by
  constructor
  · refine Module.Basis.ext b (fun j => ?_)
    show (b.coord 0) ((b.coord 1) (b j) • b 1) • b 0 = (0 : B)
    rw [map_smul, basis_coord_dual b 0 1, if_neg (by decide : (0 : Fin 2) ≠ 1),
      smul_zero, zero_smul]
  · refine Module.Basis.ext b (fun j => ?_)
    show (b.coord 1) ((b.coord 0) (b j) • b 0) • b 1 = (0 : B)
    rw [map_smul, basis_coord_dual b 1 0, if_neg (by decide : (1 : Fin 2) ≠ 0),
      smul_zero, zero_smul]

end Abstract

/-! ## §1b The three-fold cohomological sandwich at a dual pair -/

section DualPair
variable {X : Type} [AddCommGroup X] [Module ℚ X]

/-- **THE FOLD IS UNCHANGED BY THE SOURCE PROJECTOR** — `E_{1,0} ∘ E_{0,0} =
E_{1,0}`: the fold operator pre-composed with the first ruling projector is the
fold (the `E₀₀`-feed reads exactly the fold's own coordinate; the operator
twins of GSTQuadricRulingLetterSupply §1, GSTQuadricRulingLetterSupply.lean:135-263). -/
theorem quadricFoldOperatorOf_comp_diag (α β : X) (f g : X →ₗ[ℚ] ℚ)
    (hfa : f α = 1) :
    (quadricFoldOperatorOf α β f g).comp (quadricDiagOperatorOf α β f g) =
      quadricFoldOperatorOf α β f g := by
  apply LinearMap.ext
  intro v
  show f ((f v) • α) • β = f v • β
  rw [map_smul, hfa, smul_eq_mul, mul_one]

/-- **THE THREE-FOLD COHOMOLOGICAL SANDWICH** — `(E_{1,1} ∘ S) ∘ E_{0,0} =
E_{1,0}`: the ROUND-5 composed operator at the dual pair, assembled from the
corpus's own two-fold decomposition `quadricFoldOperatorOf_eq_proj_comp_swap`
(GSTQuadricRulingLetterSupply.lean:252-263) and the projector-feed law above. -/
theorem quadricFoldOperatorOf_eq_projSwap_comp_diag (α β : X) (f g : X →ₗ[ℚ] ℚ)
    (hfa : f α = 1) (hfb : f β = 0) (hga : g α = 0) (hgb : g β = 1) :
    ((quadricProjOperatorOf α β f g).comp (quadricSwapOperatorOf α β f g)).comp
      (quadricDiagOperatorOf α β f g) = quadricFoldOperatorOf α β f g := by
  rw [quadricFoldOperatorOf_eq_proj_comp_swap α β f g hga hgb,
    quadricFoldOperatorOf_comp_diag α β f g hfa]

end DualPair

/-- **THE THREE-FOLD SANDWICH AT THE QUADRIC** — the cohomological face of
`P₁ ∘ S ∘ P₀ = E₁₀` at the chosen dual pair of the middle cohomology (the
quadric twin of `quadricFoldOperator_eq_proj_comp_swap`,
GSTQuadricRulingLetterSupply.lean:404-412 — the same `Classical.choose` in all
four operators). -/
theorem quadricFoldOperator_eq_projSwap_comp_diag (m : ℕ)
    (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 →
      RationalSingularCohomology A (2 * m))) :
    ((quadricProjOperator m A α β hαβ).comp (quadricSwapOperator m A α β hαβ)).comp
      (quadricDiagOperator m A α β hαβ) = quadricFoldOperator m A α β hαβ :=
  quadricFoldOperatorOf_eq_projSwap_comp_diag α β _ _
    (Classical.choose_spec (exists_pair_functionals hαβ)).1
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.1
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.1
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.2

/-! ## §2 The pairing algebra's receipts (the ROUND-5-named product) -/

section Pairs
variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}
variable {p : Nat}

/-- **THE PAIR-LEVEL COMPOSITION BRIDGE** — the cohomological face of
`CycleClassOperatorPair.comp`
(GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:243-250, the product
the ROUND-5 order names): the composite pair's cohomological operator IS the
composite of the two cohomological operators, by `rfl` (the strike's
`pairComp_bridge`, GSTCompositionStrike.lean:241-243, restated in full). -/
theorem pairComp_cohomologyOperator (P Q : CycleClassOperatorPair V H p) :
    (GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.CycleClassOperatorPair.comp P Q).cohomologyOperator =
      P.cohomologyOperator.comp Q.cohomologyOperator := rfl

/-- **THE PAIR-LEVEL FIBER TRACE** — the composite pair's action on the Hodge
fiber is the composite of the two Hodge operators, with NO composite geometry
demanded (the pairing algebra carries the composition by itself; the geometric
way back to a single correspondence is `GSTCorrespondenceComp`'s named seam
G1/G2/G3 — see GSTCorrespondenceComp.lean:407-432; the correspondence-level
twin `comp_hodgeOperator`, GSTCorrespondenceComp.lean:191-203). -/
theorem pairComp_hodgeOperator (R T : RealizedFiniteClosedCorrespondence V H p)
    (hR : R.HodgeCompatible) (hT : T.HodgeCompatible)
    (x : ClassicalHodgeFiber V H p) :
    ((CycleClassOperatorPair.comp R.operatorPair T.operatorPair).cohomologyOperator x.1 :
      RationalSingularCohomology H.analytification (2 * p)) =
      (((R.hodgeOperator hR).comp (T.hodgeOperator hT) x : ClassicalHodgeFiber V H p) :
        RationalSingularCohomology H.analytification (2 * p)) := by
  show R.cohomologyOperator (T.cohomologyOperator x.1) = _
  rfl

end Pairs

/-! ## §3 The realized ruling projectors (the quadric construction) -/

section Quadric
variable (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
  (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
  (α β : RationalSingularCohomology A (2 * m))
  (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
  (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
  (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
  (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
  (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
  (hswap : GSTQuadricRulingWordRouteC.QuadricRulingSeedSwap m Z_A Z_B)

/-- **THE REALIZED FIRST RULING PROJECTOR IS A PROJECTOR.**  `P₀ = E₀₀`
realized (`quadricDiagLetterC`, the h₀ gate's geometry with the diagonal
operator): its Hodge operator is idempotent — the corpus's `hodgeOperator`
equation (`quadricDiagLetterC_hodgeOperator`,
GSTQuadricRulingLetterSupply.lean:704-720) plus the abstract letter law. -/
theorem rulingProjector0_idem
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ)) :
    ((quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀).hodgeOperator
        (quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀)).comp
      ((quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀).hodgeOperator
        (quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀)) =
    (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀).hodgeOperator
      (quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀) := by
  rw [quadricDiagLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀]
  exact diagLetter_idem _ 0

/-- **THE REALIZED SECOND RULING PROJECTOR IS A PROJECTOR.**  `P₁ = E₁₁`
realized (`quadricProjLetterC`, the h₁ gate's geometry with the projector
operator): its Hodge operator is idempotent
(`quadricProjLetterC_hodgeOperator`,
GSTQuadricRulingLetterSupply.lean:656-672, plus the abstract letter law). -/
theorem rulingProjector1_idem
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ)) :
    ((quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).hodgeOperator
        (quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁)).comp
      ((quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).hodgeOperator
        (quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁)) =
    (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).hodgeOperator
      (quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁) := by
  rw [quadricProjLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁]
  exact diagLetter_idem _ 1

/-- **THE REALIZED RULING PROJECTORS ARE ORTHOGONAL** — `P₀ ∘ P₁ = 0` and
`P₁ ∘ P₀ = 0` at the Hodge operators (the corpus's two `hodgeOperator`
equations plus the abstract orthogonality). -/
theorem rulingProjectors_orthogonal
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ))
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ)) :
    ((quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀).hodgeOperator
        (quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀)).comp
      ((quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).hodgeOperator
        (quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁)) = 0 ∧
    ((quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).hodgeOperator
        (quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁)).comp
      ((quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀).hodgeOperator
        (quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀)) = 0 := by
  constructor
  · rw [quadricDiagLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀,
      quadricProjLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁]
    exact (diagLetter_orthogonal _).1
  · rw [quadricProjLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁,
      quadricDiagLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀]
    exact (diagLetter_orthogonal _).2

/-- **THE PARTITION OF UNITY OF THE REALIZED RULING PROJECTORS** —
`P₀ + P₁ = id` at the Hodge operators (`diagLetter_sum_eq_id`,
GSTQuadricSupplyDischarge.lean:99-107, through the two `hodgeOperator`
equations — the realized twin of the corpus's Künneth row
`quadric_identity_supply_of_projectors`, GSTQuadricSupplyDischarge.lean:342-352). -/
theorem rulingProjectors_partitionOfUnity
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ))
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ)) :
    (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀).hodgeOperator
        (quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀) +
      (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).hodgeOperator
        (quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁) =
      (LinearMap.id : Module.End ℚ (ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m)) := by
  rw [quadricDiagLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀,
    quadricProjLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁]
  exact diagLetter_sum_eq_id _

/-! ## §4 The composed operator at the pairing algebra (the kill) -/

/-- **THE COMPOSED OPERATOR — THE ROUND-5 TARGET AT THE PAIRING ALGEBRA.**
`P₁ ∘ S ∘ P₀` (left-associated), manufactured from the two realized ruling
projector letters and the corpus's own realized ruling swap letter by the
algebra's own product `CycleClassOperatorPair.comp`
(GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:243-250 — the
product the ROUND-5 order names).  This is a `CycleClassOperatorPair` BY
CONSTRUCTION: the composed operator IS a realized cycle-class operator pair,
unconditionally at the gate data. -/
noncomputable def rulingCompositePair
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ))
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ)) :
    CycleClassOperatorPair (quadricWorld m)
      (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  CycleClassOperatorPair.comp
    (CycleClassOperatorPair.comp
      (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).operatorPair
      (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).operatorPair)
    (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀).operatorPair

/-- **THE AMBIENT REALIZATION.**  The composed pair's cohomological operator IS
the middle fold operator `E_{1,0}` of the chosen dual pair — the three-fold
cohomological sandwich (all three letters' cohomological operators are
definitionally their dual-pair operators: `quadricProjLetterC`'s field is
`quadricProjOperator`, GSTQuadricRulingLetterSupply.lean:635;
`quadricRulingSwapLetterC`'s is `quadricSwapOperator`,
GSTQuadricRulingWordRouteC.lean:566; `quadricDiagLetterC`'s is
`quadricDiagOperator`, GSTQuadricRulingLetterSupply.lean:683). -/
theorem rulingCompositePair_cohomologyOperator
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ))
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ)) :
    (rulingCompositePair m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀ K₁ hK₁).cohomologyOperator =
      quadricFoldOperator m A α β hαβ := by
  show ((quadricProjOperator m A α β hαβ).comp (quadricSwapOperator m A α β hαβ)).comp
      (quadricDiagOperator m A α β hαβ) = _
  exact quadricFoldOperator_eq_projSwap_comp_diag m A α β hαβ

/-- **THE FIBER STABILITY.**  The composed pair's cohomological operator
carries the middle Hodge fiber into itself (the ambient realization + the fold
operator's own middle-span law, `quadricFoldOperator_mem_span`,
GSTQuadricRulingLetterSupply.lean:306-313; the span receipt
`quadricHodgeDataC_middleFiber`, GSTQuadricRulingWordRouteC.lean:458-476). -/
theorem rulingCompositePair_mem_fiber
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ))
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ))
    (γ : ClassicalHodgeFiber (quadricWorld m)
      (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m) :
    (rulingCompositePair m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀ K₁ hK₁).cohomologyOperator γ.1 ∈
      rationalHodgeSubspace
        ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m) := by
  rw [rulingCompositePair_cohomologyOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
    K₀ hK₀ K₁ hK₁]
  have hspan : rationalHodgeSubspace
      ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m) =
    Submodule.span ℚ
      (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m))) :=
    quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap
  rw [hspan]
  exact quadricFoldOperator_mem_span m A α β hαβ γ.1

/-- **THE GEOMETRIC REALIZATION ON THE FIBER — P₁ ∘ S ∘ P₀ = E₁₀.**  The
composed pair's action on EVERY middle Hodge fiber element is the off-diagonal
letter `E_{1,0} = foldLetter` of the quadric ruling basis (the ambient
realization + the corpus's `foldLaw_apply`,
GSTQuadricRulingLetterSupply.lean:425-456). -/
theorem rulingCompositePair_fiber
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ))
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ))
    (x : ClassicalHodgeFiber (quadricWorld m)
      (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m) :
    ((rulingCompositePair m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀ K₁ hK₁).cohomologyOperator x.1 :
      RationalSingularCohomology A (2 * m)) =
      ((foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) x :
        ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m).1 :
        RationalSingularCohomology A (2 * m)) := by
  rw [rulingCompositePair_cohomologyOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
    K₀ hK₀ K₁ hK₁]
  exact foldLaw_apply (V := quadricWorld m)
    (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m)
    (quadricFoldOperator m A α β hαβ) α β hαβ
    (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)
    (quadricFoldOperator_fold m A α β hαβ) x

/-- **THE KILL — ROUND-5 TASK 4's GEOMETRIC REALIZATION.**  With the two ruling
projectors' gate data, the composed operator `P₁ ∘ S ∘ P₀` is a REALIZED
cycle-class operator pair: both ruling projectors are realized (Hodge-compatible
genuine closed correspondences with the exact matrix-letter equations
`E₀₀`/`E₁₁`), and the composite manufactured by the algebra's own product
`CycleClassOperatorPair.comp` has the middle fold operator `E_{1,0}` as its
ambient cohomological operator and the off-diagonal letter `foldLetter` of the
quadric ruling basis as its action on the whole middle Hodge fiber. -/
theorem rulingProjectorsComposite_realized
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ))
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ)) :
    ∃ (P₀ P₁ : RealizedFiniteClosedCorrespondence (quadricWorld m)
        (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m),
      ∃ (hP₀ : P₀.HodgeCompatible) (hP₁ : P₁.HodgeCompatible),
      P₀.hodgeOperator hP₀ =
          diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0 ∧
        P₁.hodgeOperator hP₁ =
          diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1 ∧
        (CycleClassOperatorPair.comp
            (CycleClassOperatorPair.comp P₁.operatorPair
              (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).operatorPair)
            P₀.operatorPair).cohomologyOperator =
          quadricFoldOperator m A α β hαβ ∧
        ∀ x : ClassicalHodgeFiber (quadricWorld m)
            (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
          ((CycleClassOperatorPair.comp
              (CycleClassOperatorPair.comp P₁.operatorPair
                (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).operatorPair)
              P₀.operatorPair).cohomologyOperator x.1 :
            RationalSingularCohomology A (2 * m)) =
            ((foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) x :
              ClassicalHodgeFiber (quadricWorld m)
                (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m).1 :
              RationalSingularCohomology A (2 * m)) :=
  ⟨quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀,
    quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁,
    quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀,
    quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁,
    quadricDiagLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀,
    quadricProjLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁,
    rulingCompositePair_cohomologyOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀ K₁ hK₁,
    rulingCompositePair_fiber m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀ K₁ hK₁⟩

/-- **THE ROUND-4 SPAN OBSTRUCTION'S LAST WORD.**  The off-diagonal letter
`E₁₀` is OUTSIDE the linear span of the three realized letters
(`quadric_foldLetter_not_mem_diagSwap_span`,
GSTQuadricSupplyDischarge.lean:331-337), yet the composed operator `P₁ ∘ S ∘ P₀`
— realized at the pairing algebra from the ruling projectors — ACTS as that
letter on the whole middle fiber: a linear-span obstruction is not an
operator-algebra obstruction. -/
theorem rulingComposite_contrast
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ))
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ)) :
    foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) ∉
      Submodule.span ℚ (Set.range (![diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0,
        diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1,
        swapLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)] :
        Fin 3 → Module.End ℚ (ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m))) ∧
      ∃ (P : CycleClassOperatorPair (quadricWorld m)
          (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m),
        P.cohomologyOperator = quadricFoldOperator m A α β hαβ ∧
        ∀ x : ClassicalHodgeFiber (quadricWorld m)
            (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
          ((P.cohomologyOperator x.1 : RationalSingularCohomology A (2 * m)) =
            ((foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) x :
              ClassicalHodgeFiber (quadricWorld m)
                (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m).1 :
              RationalSingularCohomology A (2 * m))) :=
  ⟨quadric_foldLetter_not_mem_diagSwap_span m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap,
    rulingCompositePair m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀ K₁ hK₁,
    rulingCompositePair_cohomologyOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀ K₁ hK₁,
    rulingCompositePair_fiber m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀ K₁ hK₁⟩

/-! ## §5 The correspondence-level seam (the single-letter realization) -/

/-- **THE FIRST COMPOSITE STEP, REALIZED** — `P₁ ∘ S` as a SINGLE genuine
realized closed correspondence (the corpus's conditional composition
constructor `RealizedFiniteClosedCorrespondence.comp`,
GSTCorrespondenceComp.lean:150-158): the h₁ ruling projector letter composed
with the corpus's own realized ruling swap, gated on the composite geometry's
pointwise class square `hK'`. -/
noncomputable def rulingCompositeStep1
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ))
    (K' : FiniteClosedCorrespondence (quadricWorld m))
    (hK' : K'.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).cohomologyOperator.comp
        (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).cohomologyOperator)) :
    RealizedFiniteClosedCorrespondence (quadricWorld m)
      (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  RealizedFiniteClosedCorrespondence.comp
    (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁)
    (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) K' hK'

/-- **THE FIRST COMPOSITE STEP'S OPERATOR IS THE FOLD OPERATOR** — the
cohomological two-fold sandwich (the corpus's
`quadricFoldOperator_eq_proj_comp_swap`,
GSTQuadricRulingLetterSupply.lean:404-412, read through the letters'
definitional operators). -/
theorem rulingCompositeStep1_cohomologyOperator
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ))
    (K' : FiniteClosedCorrespondence (quadricWorld m))
    (hK' : K'.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).cohomologyOperator.comp
        (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).cohomologyOperator)) :
    (rulingCompositeStep1 m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K' hK').cohomologyOperator =
      quadricFoldOperator m A α β hαβ := by
  show (quadricProjOperator m A α β hαβ).comp (quadricSwapOperator m A α β hαβ) = _
  exact quadricFoldOperator_eq_proj_comp_swap m A α β hαβ

/-- **THE FIRST COMPOSITE STEP IS HODGE-COMPATIBLE** (the corpus's transfer
`comp_HodgeCompatible`, GSTCorrespondenceComp.lean:174-182, at the two
letters' own compatibility receipts). -/
theorem rulingCompositeStep1_hodgeCompatible
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ))
    (K' : FiniteClosedCorrespondence (quadricWorld m))
    (hK' : K'.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).cohomologyOperator.comp
        (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).cohomologyOperator)) :
    (rulingCompositeStep1 m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K' hK').HodgeCompatible :=
  RealizedFiniteClosedCorrespondence.comp_HodgeCompatible
    (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁)
    (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁)
    (quadric_swapLetter_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) K' hK'

/-- **THE COMPOSED OPERATOR AS A SINGLE GENUINE CORRESPONDENCE.**  The full
three-fold composite `P₁ ∘ S ∘ P₀` realized by ONE realized closed
correspondence: the first composite step (a single letter by §5's step 1)
composed with the second ruling projector, gated on the triple composite
geometry's pointwise class square `hK`.  This is the correspondence-level
geometric realization of the composed operator. -/
noncomputable def rulingCompositeLetter
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ))
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ))
    (K' : FiniteClosedCorrespondence (quadricWorld m))
    (hK' : K'.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).cohomologyOperator.comp
        (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).cohomologyOperator))
    (K : FiniteClosedCorrespondence (quadricWorld m))
    (hK : K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((rulingCompositeStep1 m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K' hK').cohomologyOperator.comp
        (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀).cohomologyOperator)) :
    RealizedFiniteClosedCorrespondence (quadricWorld m)
      (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  RealizedFiniteClosedCorrespondence.comp
    (rulingCompositeStep1 m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K' hK')
    (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀) K hK

/-- **THE SINGLE-LETTER COMPOSITE'S OPERATOR IS THE FOLD OPERATOR** — the
three-fold cohomological sandwich again, read through the nested composition
constructor's definitional operators. -/
theorem rulingCompositeLetter_cohomologyOperator
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ))
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ))
    (K' : FiniteClosedCorrespondence (quadricWorld m))
    (hK' : K'.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).cohomologyOperator.comp
        (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).cohomologyOperator))
    (K : FiniteClosedCorrespondence (quadricWorld m))
    (hK : K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((rulingCompositeStep1 m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K' hK').cohomologyOperator.comp
        (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀).cohomologyOperator)) :
    (rulingCompositeLetter m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀ K₁ hK₁ K' hK' K hK).cohomologyOperator =
      quadricFoldOperator m A α β hαβ := by
  show ((quadricProjOperator m A α β hαβ).comp (quadricSwapOperator m A α β hαβ)).comp
      (quadricDiagOperator m A α β hαβ) = _
  exact quadricFoldOperator_eq_projSwap_comp_diag m A α β hαβ

/-- **THE SINGLE-LETTER COMPOSITE IS HODGE-COMPATIBLE** (the transfer law at
the step-1 compatibility and the second projector letter's own). -/
theorem rulingCompositeLetter_hodgeCompatible
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ))
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ))
    (K' : FiniteClosedCorrespondence (quadricWorld m))
    (hK' : K'.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).cohomologyOperator.comp
        (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).cohomologyOperator))
    (K : FiniteClosedCorrespondence (quadricWorld m))
    (hK : K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((rulingCompositeStep1 m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K' hK').cohomologyOperator.comp
        (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀).cohomologyOperator)) :
    (rulingCompositeLetter m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀ K₁ hK₁ K' hK' K hK).HodgeCompatible :=
  RealizedFiniteClosedCorrespondence.comp_HodgeCompatible
    (rulingCompositeStep1 m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K' hK')
    (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀)
    (rulingCompositeStep1_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K' hK')
    (quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀) K hK

/-- **THE SINGLE-LETTER COMPOSITE IS THE OFF-DIAGONAL LETTER.**  The composed
operator, realized by ONE genuine correspondence, has Hodge operator exactly
`E_{1,0} = foldLetter` of the quadric ruling basis (the ambient realization
through `foldLaw_apply` — the full geometric realization of the composed
operator at the correspondence level). -/
theorem rulingCompositeLetter_hodgeOperator
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ))
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ))
    (K' : FiniteClosedCorrespondence (quadricWorld m))
    (hK' : K'.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).cohomologyOperator.comp
        (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).cohomologyOperator))
    (K : FiniteClosedCorrespondence (quadricWorld m))
    (hK : K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((rulingCompositeStep1 m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K' hK').cohomologyOperator.comp
        (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀).cohomologyOperator)) :
    (rulingCompositeLetter m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀ K₁ hK₁ K' hK' K hK).hodgeOperator
      (rulingCompositeLetter_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
        K₀ hK₀ K₁ hK₁ K' hK' K hK) =
      foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  show (rulingCompositeLetter m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
      K₀ hK₀ K₁ hK₁ K' hK' K hK).cohomologyOperator x.1 = _
  rw [rulingCompositeLetter_cohomologyOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
    K₀ hK₀ K₁ hK₁ K' hK' K hK]
  exact foldLaw_apply (V := quadricWorld m)
    (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m)
    (quadricFoldOperator m A α β hαβ) α β hαβ
    (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)
    (quadricFoldOperator_fold m A α β hαβ) x

/-- **THE NAMED MISSING LEMMA, DISCHARGED FROM THE COMPOSITE.**  The single
genuine correspondence realizing the composed operator IS a ruling-letter
supply: `QuadricRulingLetterSupply` (GSTQuadricSupplyDischarge.lean:314-316)
follows from the three-fold composite's realization. -/
theorem rulingCompositeLetter_supply
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ))
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ))
    (K' : FiniteClosedCorrespondence (quadricWorld m))
    (hK' : K'.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).cohomologyOperator.comp
        (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).cohomologyOperator))
    (K : FiniteClosedCorrespondence (quadricWorld m))
    (hK : K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((rulingCompositeStep1 m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K' hK').cohomologyOperator.comp
        (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀).cohomologyOperator)) :
    QuadricRulingLetterSupply m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap :=
  ⟨rulingCompositeLetter m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀ K₁ hK₁ K' hK' K hK,
    rulingCompositeLetter_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
      K₀ hK₀ K₁ hK₁ K' hK' K hK,
    rulingCompositeLetter_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
      K₀ hK₀ K₁ hK₁ K' hK' K hK⟩

/-- **THE E₁₀ GATE IS THE TRIPLE-COMPOSITE GEOMETRY** — the converter: a
genuine correspondence realizes the fold operator on points if and only if it
realizes the three-fold composed operator (the sandwich
`quadricFoldOperator_eq_projSwap_comp_diag` rewrites the pointwise class
square in both directions). -/
theorem realizesFold_iff_realizesComposite
    (K : FiniteClosedCorrespondence (quadricWorld m)) :
    K.RealizesAmbientOnPoints
        (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
        (((quadricProjOperator m A α β hαβ).comp (quadricSwapOperator m A α β hαβ)).comp
          (quadricDiagOperator m A α β hαβ)) ↔
      K.RealizesAmbientOnPoints
        (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
        (quadricFoldOperator m A α β hαβ) := by
  constructor
  · intro h
    erw [quadricFoldOperator_eq_projSwap_comp_diag m A α β hαβ] at h
    exact h
  · intro h
    erw [quadricFoldOperator_eq_projSwap_comp_diag m A α β hαβ]
    exact h

/-- **THE h₁ GATE + E₁₀ GATE SUPPLY THE COMPOSITE GEOMETRY (step 1).**  From
the ruling projector gate and the ruling-letter gate, the intermediate
composite geometry exists: the E₁₀ gate's square, read through the two-fold
decomposition, is exactly the square of `P₁ ∘ S` (this re-proves the
←-direction of the corpus's `quadric_letterComposite_iff`,
GSTQuadricRulingLetterSupply.lean:829-849, with clean gate destructuring). -/
theorem compositeGeometry_of_letterGates
    (hgate₁ : QuadricRulingProjLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (hgate : QuadricRulingLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    ∃ (K₁ : FiniteClosedCorrespondence (quadricWorld m)),
      ∃ (hK₁ : K₁.RealizesAmbientOnPoints
          (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
          (quadricProjOperator m A α β hαβ)),
        ∃ (K' : FiniteClosedCorrespondence (quadricWorld m)),
          K'.RealizesAmbientOnPoints
            (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
            ((quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).cohomologyOperator.comp
              (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).cohomologyOperator) := by
  obtain ⟨K₁, hK₁⟩ := hgate₁
  obtain ⟨K, hK⟩ := hgate
  refine ⟨K₁, hK₁, K, ?_⟩
  show K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((quadricProjOperator m A α β hαβ).comp (quadricSwapOperator m A α β hαβ))
  erw [quadricFoldOperator_eq_proj_comp_swap m A α β hαβ]
  exact hK

/-- **THE COMPOSED OPERATOR'S SINGLE-LETTER REALIZATION, FROM THE GATES.**
With both ruling projector gates, the step-1 composite geometry and the E₁₀
gate, the composed operator `P₁ ∘ S ∘ P₀` is realized by a single genuine
Hodge-compatible closed correspondence whose Hodge operator is the
off-diagonal letter — the corpus's named missing lemma
`QuadricRulingLetterSupply` discharges. -/
theorem rulingCompositeLetter_of_gates
    (hgate₀ : QuadricRulingDiagLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (hgate₁ : QuadricRulingProjLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (hcomp : ∃ K' : FiniteClosedCorrespondence (quadricWorld m),
        K'.RealizesAmbientOnPoints
          (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
          ((quadricProjOperator m A α β hαβ).comp (quadricSwapOperator m A α β hαβ)))
    (hgate : QuadricRulingLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    QuadricRulingLetterSupply m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap := by
  obtain ⟨K₀, hK₀⟩ := hgate₀
  obtain ⟨K₁, hK₁⟩ := hgate₁
  obtain ⟨K', hK'⟩ := hcomp
  obtain ⟨K, hK⟩ := hgate
  have hK'letter : K'.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).cohomologyOperator.comp
        (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).cohomologyOperator) := hK'
  have hKtri : K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      ((rulingCompositeStep1 m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K' hK'letter).cohomologyOperator.comp
        (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀).cohomologyOperator) := by
    show K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (((quadricProjOperator m A α β hαβ).comp (quadricSwapOperator m A α β hαβ)).comp
        (quadricDiagOperator m A α β hαβ))
    erw [quadricFoldOperator_eq_projSwap_comp_diag m A α β hαβ]
    exact hK
  exact rulingCompositeLetter_supply m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
    K₀ hK₀ K₁ hK₁ K' hK'letter K hKtri

end Quadric

end GSTRulingProjectorsRealized

/-! ## Receipts (the audit law: `#print axioms` on every theorem) -/

#check GSTRulingProjectorsRealized.diagLetter_idem
#check GSTRulingProjectorsRealized.diagLetter_orthogonal
#check GSTRulingProjectorsRealized.quadricFoldOperatorOf_comp_diag
#check GSTRulingProjectorsRealized.quadricFoldOperatorOf_eq_projSwap_comp_diag
#check GSTRulingProjectorsRealized.quadricFoldOperator_eq_projSwap_comp_diag
#check GSTRulingProjectorsRealized.pairComp_cohomologyOperator
#check GSTRulingProjectorsRealized.pairComp_hodgeOperator
#check GSTRulingProjectorsRealized.rulingProjector0_idem
#check GSTRulingProjectorsRealized.rulingProjector1_idem
#check GSTRulingProjectorsRealized.rulingProjectors_orthogonal
#check GSTRulingProjectorsRealized.rulingProjectors_partitionOfUnity
#check GSTRulingProjectorsRealized.rulingCompositePair
#check GSTRulingProjectorsRealized.rulingCompositePair_cohomologyOperator
#check GSTRulingProjectorsRealized.rulingCompositePair_mem_fiber
#check GSTRulingProjectorsRealized.rulingCompositePair_fiber
#check GSTRulingProjectorsRealized.rulingProjectorsComposite_realized
#check GSTRulingProjectorsRealized.rulingComposite_contrast
#check GSTRulingProjectorsRealized.rulingCompositeStep1
#check GSTRulingProjectorsRealized.rulingCompositeStep1_cohomologyOperator
#check GSTRulingProjectorsRealized.rulingCompositeStep1_hodgeCompatible
#check GSTRulingProjectorsRealized.rulingCompositeLetter
#check GSTRulingProjectorsRealized.rulingCompositeLetter_cohomologyOperator
#check GSTRulingProjectorsRealized.rulingCompositeLetter_hodgeCompatible
#check GSTRulingProjectorsRealized.rulingCompositeLetter_hodgeOperator
#check GSTRulingProjectorsRealized.rulingCompositeLetter_supply
#check GSTRulingProjectorsRealized.realizesFold_iff_realizesComposite
#check GSTRulingProjectorsRealized.compositeGeometry_of_letterGates
#check GSTRulingProjectorsRealized.rulingCompositeLetter_of_gates

#print axioms GSTRulingProjectorsRealized.diagLetter_idem
#print axioms GSTRulingProjectorsRealized.diagLetter_orthogonal
#print axioms GSTRulingProjectorsRealized.quadricFoldOperatorOf_comp_diag
#print axioms GSTRulingProjectorsRealized.quadricFoldOperatorOf_eq_projSwap_comp_diag
#print axioms GSTRulingProjectorsRealized.quadricFoldOperator_eq_projSwap_comp_diag
#print axioms GSTRulingProjectorsRealized.pairComp_cohomologyOperator
#print axioms GSTRulingProjectorsRealized.pairComp_hodgeOperator
#print axioms GSTRulingProjectorsRealized.rulingProjector0_idem
#print axioms GSTRulingProjectorsRealized.rulingProjector1_idem
#print axioms GSTRulingProjectorsRealized.rulingProjectors_orthogonal
#print axioms GSTRulingProjectorsRealized.rulingProjectors_partitionOfUnity
#print axioms GSTRulingProjectorsRealized.rulingCompositePair
#print axioms GSTRulingProjectorsRealized.rulingCompositePair_cohomologyOperator
#print axioms GSTRulingProjectorsRealized.rulingCompositePair_mem_fiber
#print axioms GSTRulingProjectorsRealized.rulingCompositePair_fiber
#print axioms GSTRulingProjectorsRealized.rulingProjectorsComposite_realized
#print axioms GSTRulingProjectorsRealized.rulingComposite_contrast
#print axioms GSTRulingProjectorsRealized.rulingCompositeStep1
#print axioms GSTRulingProjectorsRealized.rulingCompositeStep1_cohomologyOperator
#print axioms GSTRulingProjectorsRealized.rulingCompositeStep1_hodgeCompatible
#print axioms GSTRulingProjectorsRealized.rulingCompositeLetter
#print axioms GSTRulingProjectorsRealized.rulingCompositeLetter_cohomologyOperator
#print axioms GSTRulingProjectorsRealized.rulingCompositeLetter_hodgeCompatible
#print axioms GSTRulingProjectorsRealized.rulingCompositeLetter_hodgeOperator
#print axioms GSTRulingProjectorsRealized.rulingCompositeLetter_supply
#print axioms GSTRulingProjectorsRealized.realizesFold_iff_realizesComposite
#print axioms GSTRulingProjectorsRealized.compositeGeometry_of_letterGates
#print axioms GSTRulingProjectorsRealized.rulingCompositeLetter_of_gates

end -- noncomputable section

/-! ## STRIKE STATUS (R6-B17)

THE KILL: ROUND-5 Task 4's composed operator `P₁ ∘ S ∘ P₀ = E₁₀` is
geometrically realized.  The two necessary ruling projectors — the STANDARD
block projectors `E₀₀`/`E₁₁` of the quadric ruling basis, NOT the swap's
eigenprojectors (whose sandwich dies) — are manufactured from the owner's
ruling gates by the corpus's ruling letter supply layer
(`quadricDiagLetterC`/`quadricProjLetterC`), with their projector laws
(idempotence, orthogonality, partition of unity) proved at the REALIZED Hodge
operators.  The composed operator exists UNCONDITIONALLY at the pairing
algebra — `CycleClassOperatorPair.comp`, the product the ROUND-5 order names —
and its cohomological operator IS the middle fold operator (the new three-fold
cohomological sandwich), its fiber action IS the off-diagonal letter
`foldLetter` of the quadric ruling basis, and its single-letter realization
discharges the corpus's named missing lemma `QuadricRulingLetterSupply` from
the gates.

THE SEAMS (carried openly): the projector gates themselves —
`QuadricRulingDiagLetterRealized`/`QuadricRulingProjLetterRealized` (the
retraction route: a σ-asymmetric genuine finite correspondence realizing
E₀₀/E₁₁ on points) and the composite geometries (GSTCorrespondenceComp's
G1/G2/G3) — remain the named inputs; the pairing-algebra realization and the
entire operator-level sandwich are unconditional at those inputs.  No `sorry`,
no new axioms, no `native_decide`; the CI lane owns the kernel check (repo
law). -/
