/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.
-/
import GSTQuadricSupplyDischarge
import GSTQuadricRulingWordRouteC

/-!
# R6-S3 — THE COMPOSITION STRIKE AT THE QUADRIC RULINGS

The decisive instantiation of the composition strike (audit Round 5, Task 4)
at the quadric middle chart: the successor-fold coordinate is IN the
composition closure of the realized ruling letters — the operator algebra's
product — while remaining OUTSIDE the linear span of the letters
(`GSTQuadricSupplyDischarge.quadric_foldLetter_not_mem_diagSwap_span`).

## THE AUDIT FINDING (why `GSTCompositionStrike` is NOT imported)

The strike's off-diagonal core is FALSE as stated: for ANY involution `S`,
the sandwich by the swap's OWN eigenprojectors is
`(1−S)/2 · S · (1+S)/2 = ¼(S − S³) = 0` — zero, NOT `E₁₀` — so `swap_offdiag`,
`swap_offdiag'` and `span_escape` (whose hypothesis is satisfiable,
`0 = 0·1 + 0·S`) cannot compile.  The file is therefore not imported.  Its
true layer (the `(1±S)/2` projector formulas) is restated in §1, and the
INTENDED content — the matrix-unit sandwich `E₁₀ = P₁ ∘ S ∘ P₀` for the
STANDARD-basis projectors — is restored in §2 with the corpus's ruling
projectors (`diagLetter`), instantiated at the quadric in §4
(`E₁₀ = E₁₁ ∘ S ∘ E₀₀ = E₁₁ ∘ S`), and fired as the supply in §5.

* `quadricFiberSwap` — `S` on the middle fiber: the Hodge operator of the
  corpus's ruling-swap correspondence `quadricRulingSwapLetterC` (Route C),
  whose cohomological operator IS the middle swap operator
  `quadricSwapOperator` (GSTQuadricRulingAction.lean:291, LINK 3).
* `quadricFiberSwap_sq` — the operator-level `S² = 1` law, LIFTED from the
  corpus's point-level swap law (`quadricSwapOperator_swap`,
  GSTQuadricRulingAction.lean:333-341) by pointwise `Module.Basis.ext`.
* `quadric_eigen_sandwich_zero` — the audit receipt: the eigenprojector
  sandwich dies (it is zero).
* `quadric_offdiag_supply` — THE KEY THEOREM: with the target ruling
  projector realized, the successor fold is in the span of COMPOSED letters.
* `quadric_composition_contrast` — the two-line receipt closing audit Task 4.

Honesty ledger: unconditional throughout except the conditional supply rows,
whose hypotheses are the corpus's own projector hypotheses
(`quadric_identity_supply_of_projectors`).  No `sorry`, no new axioms, no
`native_decide`; the CI lane owns the kernel check (repo law: no local Lean).
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTPersistentHilbertReturn
open GSTFinitePointWorldCarrier GSTFinitePointAnalytification GSTFinitePointHodgeData
open GSTFinitePointShiftWord GSTSurfaceAlgebraicProjectors GSTDiagonalSeedUnit
open GSTFinitePointCapacityAssembly GSTCanonicalGenuineFamily GSTAssemblyIntegration
open GSTQuadricWorld GSTQuadricRulingAction GSTQuadricRulingWordRouteC
open GSTQuadricSupplyDischarge

namespace GSTQuadricCompositionSupply

/-! ## §1 The strike's projector layer, restated (the true half) -/

/-- The `+1` eigenprojector of an involution — the strike's `swapP₀` formula. -/
def swapP₀ {M : Type*} [AddCommGroup M] [Module ℚ M] (S : Module.End ℚ M) :
    Module.End ℚ M := (2 : ℚ)⁻¹ • (LinearMap.id + S)

/-- The `−1` eigenprojector of an involution — the strike's `swapP₁` formula. -/
def swapP₁ {M : Type*} [AddCommGroup M] [Module ℚ M] (S : Module.End ℚ M) :
    Module.End ℚ M := (2 : ℚ)⁻¹ • (LinearMap.id - S)

/-- **THE AUDIT RECEIPT (abstract) — the eigenprojector sandwich DIES.**  For
any involution `S`, `(1−S)/2 ∘ S ∘ (1+S)/2 = ¼(S − S³) = 0`: in its own
eigenbasis `S` is diagonal, so the sandwich by its own eigenprojectors
vanishes and can never be the off-diagonal letter `E₁₀`. -/
theorem eigen_sandwich_zero {M : Type*} [AddCommGroup M] [Module ℚ M]
    (S : Module.End ℚ M) (hS : S.comp S = LinearMap.id) :
    (swapP₁ S).comp (S.comp (swapP₀ S)) = 0 := by
  ext x
  have hSx : S (S x) = x := by
    have h1 := congrArg (fun f : Module.End ℚ M => f x) hS
    simpa using h1
  have e0 : (swapP₀ S) x = (2 : ℚ)⁻¹ • (x + S x) := rfl
  have e2 : S ((2 : ℚ)⁻¹ • (x + S x)) = (2 : ℚ)⁻¹ • (S x + x) := by
    rw [LinearMap.map_smul, LinearMap.map_add, hSx]
  have e3 : S ((2 : ℚ)⁻¹ • (S x + x)) = (2 : ℚ)⁻¹ • (x + S x) := by
    rw [LinearMap.map_smul, LinearMap.map_add, hSx]
  show (2 : ℚ)⁻¹ • (S ((swapP₀ S) x) - S (S ((swapP₀ S) x))) = (0 : M)
  rw [e0, e2, e3, add_comm (S x) x, sub_self, smul_zero]

/-! ## §2 The letter calculus at a two-vector basis (the corrected strike) -/

section Abstract
variable {B : Type*} [AddCommGroup B] [Module ℚ B]

theorem swapLetter_b0 (b : Module.Basis (Fin 2) ℚ B) : swapLetter b (b 0) = b 1 := by
  show (b.coord 1) (b 0) • b 0 + (b.coord 0) (b 0) • b 1 = b 1
  rw [basis_coord_dual b 1 0, basis_coord_dual b 0 0, if_neg (by decide : (1 : Fin 2) ≠ 0),
    if_pos rfl, zero_smul, one_smul, zero_add]
theorem swapLetter_b1 (b : Module.Basis (Fin 2) ℚ B) : swapLetter b (b 1) = b 0 := by
  show (b.coord 1) (b 1) • b 0 + (b.coord 0) (b 1) • b 1 = b 0
  rw [basis_coord_dual b 1 1, basis_coord_dual b 0 1, if_pos rfl,
    if_neg (by decide : (0 : Fin 2) ≠ 1), one_smul, zero_smul, add_zero]
theorem diagLetter_b0_b0 (b : Module.Basis (Fin 2) ℚ B) : diagLetter b 0 (b 0) = b 0 := by
  show (b.coord 0) (b 0) • b 0 = b 0; rw [basis_coord_dual b 0 0, if_pos rfl, one_smul]
theorem diagLetter_b0_b1 (b : Module.Basis (Fin 2) ℚ B) : diagLetter b 0 (b 1) = 0 := by
  show (b.coord 0) (b 1) • b 0 = 0
  rw [basis_coord_dual b 0 1, if_neg (by decide : (0 : Fin 2) ≠ 1), zero_smul]
theorem diagLetter_b1_b1 (b : Module.Basis (Fin 2) ℚ B) : diagLetter b 1 (b 1) = b 1 := by
  show (b.coord 1) (b 1) • b 1 = b 1; rw [basis_coord_dual b 1 1, if_pos rfl, one_smul]
theorem diagLetter_b1_b0 (b : Module.Basis (Fin 2) ℚ B) : diagLetter b 1 (b 0) = 0 := by
  show (b.coord 1) (b 0) • b 1 = 0
  rw [basis_coord_dual b 1 0, if_neg (by decide : (1 : Fin 2) ≠ 0), zero_smul]
theorem foldLetter_b0 (b : Module.Basis (Fin 2) ℚ B) : foldLetter b (b 0) = b 1 := by
  show (b.coord 0) (b 0) • b 1 = b 1; rw [basis_coord_dual b 0 0, if_pos rfl, one_smul]
theorem foldLetter_b1 (b : Module.Basis (Fin 2) ℚ B) : foldLetter b (b 1) = 0 := by
  show (b.coord 0) (b 1) • b 1 = 0
  rw [basis_coord_dual b 0 1, if_neg (by decide : (0 : Fin 2) ≠ 1), zero_smul]

/-- **THE S² = 1 LAW (the lift, pointwise on the two-vector basis).**  The
swap letter composed with itself is the identity. -/
theorem swapLetter_sq (b : Module.Basis (Fin 2) ℚ B) :
    (swapLetter b).comp (swapLetter b) = LinearMap.id := by
  refine Module.Basis.ext b (fun i => ?_)
  fin_cases i
  · show swapLetter b (swapLetter b (b 0)) = b 0
    rw [swapLetter_b0 b, swapLetter_b1 b]
  · show swapLetter b (swapLetter b (b 1)) = b 1
    rw [swapLetter_b1 b, swapLetter_b0 b]

/-- **THE CORRECTED OFF-DIAGONAL STRIKE — THE SANDWICH BY THE RULING
PROJECTORS.**  `E_{1,0} = E_{1,1} ∘ S ∘ E_{0,0}` (also `= E_{1,1} ∘ S` and
`= S ∘ E_{0,0}`): with the STANDARD-basis (ruling) projectors — not the
eigenprojectors (`eigen_sandwich_zero`) — the sandwiched swap IS the
off-diagonal letter. -/
theorem offdiag_sandwich (b : Module.Basis (Fin 2) ℚ B) :
    ((diagLetter b 1).comp (swapLetter b)).comp (diagLetter b 0) = foldLetter b := by
  refine Module.Basis.ext b (fun i => ?_)
  fin_cases i
  · show diagLetter b 1 (swapLetter b (diagLetter b 0 (b 0))) = foldLetter b (b 0)
    rw [diagLetter_b0_b0 b, swapLetter_b0 b, diagLetter_b1_b1 b, foldLetter_b0 b]
  · show diagLetter b 1 (swapLetter b (diagLetter b 0 (b 1))) = foldLetter b (b 1)
    rw [diagLetter_b0_b1 b, map_zero, map_zero, foldLetter_b1 b]

/-- **THE OFF-DIAGONAL LETTER AS `E_{1,1} ∘ S`** — the supply's composed
letter. -/
theorem offdiag_projcomp (b : Module.Basis (Fin 2) ℚ B) :
    (diagLetter b 1).comp (swapLetter b) = foldLetter b := by
  refine Module.Basis.ext b (fun i => ?_)
  fin_cases i
  · show diagLetter b 1 (swapLetter b (b 0)) = foldLetter b (b 0)
    rw [swapLetter_b0 b, diagLetter_b1_b1 b, foldLetter_b0 b]
  · show diagLetter b 1 (swapLetter b (b 1)) = foldLetter b (b 1)
    rw [swapLetter_b1 b, diagLetter_b1_b0 b, foldLetter_b1 b]

end Abstract

/-! ## §3 The composed-letter span (the composition closure) -/

/-- **THE COMPOSED-LETTER SUPPLY SPAN** — the composition closure: the
rational span of the COMPOSITIONS of the Hodge operators of pairs of
Hodge-compatible realized closed correspondences (the fiber trace of the
operator algebra's product, `CycleClassOperatorPair.comp`,
GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:243) — NOT the
linear span of single letters (`SupplySpan`). -/
def ComposedSupplySpan (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : Nat) : Submodule ℚ (Module.End ℚ (ClassicalHodgeFiber V H p)) :=
  Submodule.span ℚ (Set.range (fun pair :
    {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} ×
    {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
      (pair.1.1.hodgeOperator pair.1.2).comp (pair.2.1.hodgeOperator pair.2.2)))

/-! ## §4 The quadric instantiation -/

section Quadric
variable (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
  (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
  (α β : RationalSingularCohomology A (2 * m))
  (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
  (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
  (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
  (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
  (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
  (hswap : QuadricRulingSeedSwap m Z_A Z_B)

/-- **THE INSTANTIATION — the ruling swap `S` on the middle fiber.**  The
Hodge operator of the corpus's ruling-swap realized correspondence
`quadricRulingSwapLetterC` (Route C), whose cohomological operator is the
middle swap operator `quadricSwapOperator` of `GSTQuadricRulingAction`
(LINK 3, GSTQuadricRulingAction.lean:291). -/
noncomputable def quadricFiberSwap :
    Module.End ℚ (ClassicalHodgeFiber (quadricWorld m)
      (GSTQuadricSupplyDischarge.quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m) :=
  (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).hodgeOperator
    (quadric_swapLetter_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)

/-- The fiber swap IS the ruling basis's swap letter (`quadric_swapLetter_eq`). -/
theorem quadricFiberSwap_eq :
    quadricFiberSwap m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap =
      swapLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :=
  quadric_swapLetter_eq m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap

/-- **THE S² = 1 LAW AT THE OPERATOR LEVEL (the lift).**  The corpus states
the swap law only pointwise on the middle classes (`quadricSwapOperator_swap`,
GSTQuadricRulingAction.lean:333-341: `T (a•α + b•β) = b•α + a•β`, carried to
the fiber by `quadric_swapLetter_eq`); the operator-level square law is
lifted here by pointwise `Module.Basis.ext` at the ruling basis. -/
theorem quadricFiberSwap_sq :
    (quadricFiberSwap m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).comp
      (quadricFiberSwap m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) = LinearMap.id := by
  rw [quadricFiberSwap_eq m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap]
  exact swapLetter_sq _

/-- **THE AUDIT RECEIPT AT THE QUADRIC.**  With the strike's eigenprojectors
`swapP₀`/`swapP₁` of the ruling swap, `P₁ ∘ S ∘ P₀` is ZERO — the
eigenprojector reading of audit Task 4's off-diagonal letter dies. -/
theorem quadric_eigen_sandwich_zero :
    (swapP₁ (quadricFiberSwap m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)).comp
      ((quadricFiberSwap m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).comp
        (swapP₀ (quadricFiberSwap m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap))) = 0 :=
  eigen_sandwich_zero _ (quadricFiberSwap_sq m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)

/-- **THE CORRECTED OFF-DIAGONAL LETTER — THE DECISIVE INSTANTIATION.**  With
the RULING projectors (the corpus's `diagLetter`s at the ruling basis),
`E_{1,0} = E_{1,1} ∘ S ∘ E_{0,0}` is the fold letter. -/
theorem quadric_offdiag_sandwich :
    ((diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1).comp
      (quadricFiberSwap m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)).comp
      (diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0) =
      foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) := by
  rw [quadricFiberSwap_eq m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap]
  exact offdiag_sandwich _

/-! ## §5 The supply and the two-line contrast -/

/-- **THE KEY THEOREM — THE QUADRIC OFF-DIAGONAL SUPPLY.**  If the target
ruling projector `E_{1,1}` is realized by a Hodge-compatible closed
correspondence (the corpus's own Künneth-row hypothesis,
`quadric_identity_supply_of_projectors`), then the successor-fold coordinate
at the quadric ruling basis lands in the span of COMPOSED letters: the fold
letter is the composition `E_{1,1} ∘ S` of the realized ruling projector with
the corpus's own realized ruling swap — the operator algebra's product,
which no linear combination of the letters reaches. -/
theorem quadric_offdiag_supply
    (h₁ : ∃ R : RealizedFiniteClosedCorrespondence (quadricWorld m)
        (GSTQuadricSupplyDischarge.quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      ∃ hR : R.HodgeCompatible,
        R.hodgeOperator hR = diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1) :
    successorFold 1 (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).coord ∈
      ComposedSupplySpan (quadricWorld m)
        (GSTQuadricSupplyDischarge.quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m := by
  obtain ⟨R₁, hR₁, hR₁op⟩ := h₁
  rw [fold_two_eq]
  have hcomp : foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) =
      (R₁.hodgeOperator hR₁).comp (quadricFiberSwap m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) := by
    rw [hR₁op, quadricFiberSwap_eq m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap]
    exact (offdiag_projcomp _).symm
  rw [hcomp]
  exact Submodule.subset_span (Set.mem_range_self
    (⟨⟨R₁, hR₁⟩, ⟨quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap,
      quadric_swapLetter_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap⟩⟩ :
      {r : RealizedFiniteClosedCorrespondence (quadricWorld m)
          (GSTQuadricSupplyDischarge.quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m // r.HodgeCompatible} ×
      {r : RealizedFiniteClosedCorrespondence (quadricWorld m)
          (GSTQuadricSupplyDischarge.quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m // r.HodgeCompatible}))

/-- **THE SPAN-OBSTRUCTION RECEIPT (audit Task 4 closed at the quadric).**
Two lines: the fold letter is OUTSIDE the linear span of the three letters
(`quadric_foldLetter_not_mem_diagSwap_span`), yet — as soon as the target
ruling projector is realized — INSIDE the composed-letter span
(`quadric_offdiag_supply`).  A linear-span obstruction is not an
operator-algebra obstruction. -/
theorem quadric_composition_contrast
    (h₁ : ∃ R : RealizedFiniteClosedCorrespondence (quadricWorld m)
        (GSTQuadricSupplyDischarge.quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      ∃ hR : R.HodgeCompatible,
        R.hodgeOperator hR = diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1) :
    foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) ∉
      Submodule.span ℚ (Set.range (![diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0,
        diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1,
        swapLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)] :
        Fin 3 → Module.End ℚ (ClassicalHodgeFiber (quadricWorld m)
          (GSTQuadricSupplyDischarge.quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m))) ∧
    successorFold 1 (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).coord ∈
      ComposedSupplySpan (quadricWorld m)
        (GSTQuadricSupplyDischarge.quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  ⟨quadric_foldLetter_not_mem_diagSwap_span m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap,
    quadric_offdiag_supply m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap h₁⟩

end Quadric
end GSTQuadricCompositionSupply

/-! ## Receipts (the audit law: `#print axioms` on every theorem) -/
#print axioms GSTQuadricCompositionSupply.eigen_sandwich_zero
#print axioms GSTQuadricCompositionSupply.swapLetter_sq
#print axioms GSTQuadricCompositionSupply.offdiag_sandwich
#print axioms GSTQuadricCompositionSupply.offdiag_projcomp
#print axioms GSTQuadricCompositionSupply.quadricFiberSwap_eq
#print axioms GSTQuadricCompositionSupply.quadricFiberSwap_sq
#print axioms GSTQuadricCompositionSupply.quadric_eigen_sandwich_zero
#print axioms GSTQuadricCompositionSupply.quadric_offdiag_sandwich
#print axioms GSTQuadricCompositionSupply.quadric_offdiag_supply
#print axioms GSTQuadricCompositionSupply.quadric_composition_contrast

end -- noncomputable section
