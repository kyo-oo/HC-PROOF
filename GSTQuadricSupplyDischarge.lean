/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTAssemblyIntegration
import GSTSurfaceAlgebraicProjectors
import GSTFiniteLineChartBasis
import GSTQuadricFinalAssembly

/-!
# R4-SUP-1 — THE SUCCESSOR-FOLD SUPPLY AT THE QUADRIC CHARTS

The residual `canonical_live_chart_residual` (GSTAssemblyIntegration.lean:225) has a
SUPPLY conjunct (lines 238-242): `successorFold n b b.coord` lies in the span of the
`hodgeOperator`s of the Hodge-compatible realized correspondences.  This module names
that span (`SupplySpan`), constructs the finite-point supply in its terms (the diagonal
letters and the identity are in the span; the fold is the sum of the off-diagonal
point-pair letters), and reduces the quadric supply to ONE named missing corpus lemma —
the quadric ruling-letter correspondence — proving that the diagonal-and-swap calculus
(the corpus's realized swap letter plus the two ruling projectors) cannot supply it.
-/

set_option maxHeartbeats 900000
set_option maxRecDepth 6000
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

namespace GSTQuadricSupplyDischarge

/-! ## §1 The correspondence supply span -/

/-- **THE CORRESPONDENCE SUPPLY SPAN** — the residual's exact span
(GSTAssemblyIntegration.lean:238-242): the rational span of the Hodge operators of the
Hodge-compatible realized closed correspondences of the chart `(V, H, p)`. -/
def SupplySpan (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat) :
    Submodule ℚ (Module.End ℚ (ClassicalHodgeFiber V H p)) :=
  Submodule.span ℚ (Set.range (fun r :
    {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
      r.1.hodgeOperator r.2))

/-- The residual's SUPPLY conjunct IS membership in the canonical-family supply span. -/
theorem residual_supplySpan_iff (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (p n : Nat) (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    (successorFold n b b.coord ∈ Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) ↔
      successorFold n b b.coord ∈ SupplySpan V (canonicalGenuineFamilyOf inp V) p := Iff.rfl

/-- Every Hodge-compatible realized correspondence's operator is in the supply span. -/
theorem SupplySpan_letter (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : Nat) (r : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible}) :
    r.1.hodgeOperator r.2 ∈ SupplySpan V H p := Submodule.subset_span (Set.mem_range_self r)

/-- **A REALIZED LETTER SUPPLIES ITS OPERATOR.** -/
theorem SupplySpan_of_letter (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : Nat) {L : Module.End ℚ (ClassicalHodgeFiber V H p)}
    (h : ∃ R : RealizedFiniteClosedCorrespondence V H p, ∃ hR : R.HodgeCompatible, R.hodgeOperator hR = L) :
    L ∈ SupplySpan V H p := by
  obtain ⟨R, hR, rfl⟩ := h
  exact SupplySpan_letter V H p ⟨R, hR⟩

/-! ## §2 The abstract letter calculus at a two-vector basis -/

section Abstract
variable {B : Type*} [AddCommGroup B] [Module ℚ B]

/-- The diagonal letter `E_ii`: read coordinate `i`, write vector `i`. -/
def diagLetter (b : Module.Basis (Fin 2) ℚ B) (i : Fin 2) : Module.End ℚ B := (b.coord i).smulRight (b i)
/-- The off-diagonal fold letter `E_{1,0}`: read coordinate `0`, write vector `1`. -/
def foldLetter (b : Module.Basis (Fin 2) ℚ B) : Module.End ℚ B := (b.coord 0).smulRight (b 1)
/-- The swap letter `E_{0,1} + E_{1,0}`. -/
def swapLetter (b : Module.Basis (Fin 2) ℚ B) : Module.End ℚ B :=
  (b.coord 1).smulRight (b 0) + (b.coord 0).smulRight (b 1)

theorem basis_coord_dual (b : Module.Basis (Fin 2) ℚ B) (i j : Fin 2) :
    b.coord i (b j) = if i = j then 1 else 0 := by
  simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]

/-- **THE RANK-TWO FOLD IS THE SINGLE OFF-DIAGONAL LETTER `E_{1,0}`.** -/
theorem fold_two_eq (b : Module.Basis (Fin 2) ℚ B) : successorFold 1 b b.coord = foldLetter b := by
  apply LinearMap.ext
  intro x
  have hidx : (⟨(0 : ℕ) + 1, by decide⟩ : Fin (1 + 1)) = (1 : Fin (1 + 1)) := rfl
  rw [successorFold_apply, Fin.sum_univ_two, dif_pos (by decide : (0 : Fin (1 + 1)).val + 1 < 1 + 1),
    dif_neg (by decide : ¬ (1 : Fin (1 + 1)).val + 1 < 1 + 1), hidx]
  show b.coord 0 x • b 1 + b.coord 1 x • (0 : B) = b.coord 0 x • b 1
  rw [smul_zero, add_zero]

/-- **THE PROJECTOR IDENTITY DECOMPOSITION (the abstract Künneth row).** -/
theorem diagLetter_sum_eq_id (b : Module.Basis (Fin 2) ℚ B) : diagLetter b 0 + diagLetter b 1 = LinearMap.id := by
  refine Module.Basis.ext b (fun j => ?_)
  fin_cases j
  · show b.coord 0 (b 0) • b 0 + b.coord 1 (b 0) • b 1 = b 0
    rw [basis_coord_dual b 0 0, basis_coord_dual b 1 0, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0),
      one_smul, zero_smul, add_zero]
  · show b.coord 0 (b 1) • b 0 + b.coord 1 (b 1) • b 1 = b 1
    rw [basis_coord_dual b 0 1, basis_coord_dual b 1 1, if_neg (by decide : (0 : Fin 2) ≠ 1), if_pos rfl,
      zero_smul, one_smul, zero_add]

/-- **THE DIAGONAL-AND-SWAP CALCULUS DOES NOT SUPPLY THE FOLD.**  The fold letter is
outside the span of the two diagonal letters and the swap letter: reading a coefficient
system at `b 1` (the fold kills it; the swap sends it to `b 0`) forces the swap
coefficient to `0`; reading at `b 0` (the fold sends it to `b 1`) forces it to `1`. -/
theorem foldLetter_not_mem_diagSwap_span (b : Module.Basis (Fin 2) ℚ B) :
    foldLetter b ∉ Submodule.span ℚ (Set.range
      (![diagLetter b 0, diagLetter b 1, swapLetter b] : Fin 3 → Module.End ℚ B)) := by
  intro hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  have h00 := basis_coord_dual b 0 0
  have h01 := basis_coord_dual b 0 1
  have h10 := basis_coord_dual b 1 0
  have h11 := basis_coord_dual b 1 1
  rw [if_pos rfl] at h00 h11
  rw [if_neg (by decide : (0 : Fin 2) ≠ 1)] at h01
  rw [if_neg (by decide : (1 : Fin 2) ≠ 0)] at h10
  have eP0 : (![diagLetter b 0, diagLetter b 1, swapLetter b] : Fin 3 → Module.End ℚ B) 0 (b 1) = 0 := by
    show b.coord 0 (b 1) • b 0 = 0; rw [h01, zero_smul]
  have eP1 : (![diagLetter b 0, diagLetter b 1, swapLetter b] : Fin 3 → Module.End ℚ B) 1 (b 1) = b 1 := by
    show b.coord 1 (b 1) • b 1 = b 1; rw [h11, one_smul]
  have eT1 : (![diagLetter b 0, diagLetter b 1, swapLetter b] : Fin 3 → Module.End ℚ B) 2 (b 1) = b 0 := by
    show b.coord 1 (b 1) • b 0 + b.coord 0 (b 1) • b 1 = b 0
    rw [h11, h01, one_smul, zero_smul, add_zero]
  have eF1 : foldLetter b (b 1) = 0 := by show b.coord 0 (b 1) • b 1 = 0; rw [h01, zero_smul]
  have eP0' : (![diagLetter b 0, diagLetter b 1, swapLetter b] : Fin 3 → Module.End ℚ B) 0 (b 0) = b 0 := by
    show b.coord 0 (b 0) • b 0 = b 0; rw [h00, one_smul]
  have eP1' : (![diagLetter b 0, diagLetter b 1, swapLetter b] : Fin 3 → Module.End ℚ B) 1 (b 0) = 0 := by
    show b.coord 1 (b 0) • b 1 = 0; rw [h10, zero_smul]
  have eT0 : (![diagLetter b 0, diagLetter b 1, swapLetter b] : Fin 3 → Module.End ℚ B) 2 (b 0) = b 1 := by
    show b.coord 1 (b 0) • b 0 + b.coord 0 (b 0) • b 1 = b 1
    rw [h10, h00, zero_smul, one_smul, zero_add]
  have eF0 : foldLetter b (b 0) = b 1 := by show b.coord 0 (b 0) • b 1 = b 1; rw [h00, one_smul]
  have h1 := LinearMap.congr_fun hc (b 1)
  rw [LinearMap.sum_apply, Fin.sum_univ_three, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, eP0, eP1, eT1, eF1] at h1
  have h1' := congrArg (⇑(b.coord 0)) h1
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero, h01, h00] at h1'
  have hc2 : c 2 = (0 : ℚ) := by simpa using h1'
  have h0 := LinearMap.congr_fun hc (b 0)
  rw [LinearMap.sum_apply, Fin.sum_univ_three, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, eP0', eP1', eT0, eF0] at h0
  have h0' := congrArg (⇑(b.coord 1)) h0
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero (b.coord 1), h10, h11] at h0'
  exact absurd (hc2.symm.trans (show c 2 = (1 : ℚ) by simpa using h0')) zero_ne_one

end Abstract

/-! ## §3 The finite-world supply theorem -/

/-- **THE FINITE-WORLD SUPPLY THEOREM (point-class basis).**  At the `(M+1)`-point world
the successor fold of the point-class basis is in the supply span: it is the sum of the
`M` off-diagonal point-pair letters' Hodge operators (`coreSuccessorFold_eq_letterSum`),
each letter an actual correspondence (`pointPairGeometry` realizes its matrix unit,
`pointPairGeometry_realizes`) that is Hodge-compatible (`pointPairLetter_hodgeCompatible`). -/
theorem finite_world_supply (M : ℕ) :
    successorFold M (finitePointPointClassBasis M) (finitePointPointClassBasis M).coord ∈
      SupplySpan (finitePointWorld (M + 1)) (finitePointHodgeData (M + 1)) 0 :=
  finitePoint_successorFold_mem_span M

/-- The diagonal letters `E_ii` are the Hodge operators of actual Hodge-compatible
correspondences (`pointPairLetter N i i`) — in the supply span. -/
theorem finite_world_diagLetter_supply (N : ℕ) [NeZero N] (i : Fin N) :
    fiberDiagProjector N i ∈ SupplySpan (finitePointWorld N) (finitePointHodgeData N) 0 :=
  SupplySpan_letter _ _ _ ⟨pointPairLetter N i i, pointPairLetter_hodgeCompatible N i i⟩

/-- **THE FINITE-WORLD KÜNNETH ROW.**  The identity is in the supply span: it is the sum
of the diagonal letters (`diagonal_letters_id`, GSTSurfaceAlgebraicProjectors).  The
DIAGONAL letters supply the identity, never the nilpotent fold (that needs the
off-diagonal letters).  Combined with `residual_supplySpan_iff` and
`finite_world_residual_row` this is the canonical-family supply row. -/
theorem finite_world_identity_supply (N : ℕ) [NeZero N] :
    (LinearMap.id : Module.End ℚ (ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0)) ∈
      SupplySpan (finitePointWorld N) (finitePointHodgeData N) 0 := by
  have hsum : (LinearMap.id : Module.End ℚ (ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0)) =
      ∑ i : Fin N, fiberDiagProjector N i := by
    apply LinearMap.ext
    intro x
    symm
    apply Subtype.ext
    rw [LinearMap.sum_apply]
    show (((∑ i : Fin N, fiberDiagProjector N i x : ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0) :
        RationalSingularCohomology (finitePointHodgeData N).analytification 0)) = x.1
    rw [show (((∑ i : Fin N, fiberDiagProjector N i x : ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) 0) :
        RationalSingularCohomology (finitePointHodgeData N).analytification 0)) =
        (rationalHodgeSubspace ((finitePointHodgeData N).hodgeBigrading 0)).subtype (∑ i : Fin N, fiberDiagProjector N i x) from rfl,
      map_sum]
    have hs : ∀ i : Fin N, (rationalHodgeSubspace ((finitePointHodgeData N).hodgeBigrading 0)).subtype
        (fiberDiagProjector N i x) = matrixUnitOp N i i x.1 := fun i => rfl
    rw [Finset.sum_congr rfl (fun i _ => hs i)]
    have hd := diagonal_letters_id N x.1
    rw [LinearMap.sum_apply] at hd
    exact hd
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => finite_world_diagLetter_supply N i

/-! ## §4 The quadric: the ruling basis and the supply reduction -/

section Quadric
variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}

/-- **THE RULING BASIS** — at any chart whose fiber is the span of two independent
classes, the two-vector basis compiled from the span equivalence (the `lineOneBasis`
pattern of GSTFiniteLineChartBasis). -/
noncomputable def rulingBasis (α β : RationalSingularCohomology H.analytification (2 * p))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology H.analytification (2 * p)))
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ (Set.range (![α, β] : Fin 2 → RationalSingularCohomology H.analytification (2 * p)))) :
    Module.Basis (Fin 2) ℚ (ClassicalHodgeFiber V H p) :=
  ⟨(GSTFiniteLineChartBasis.spanEquiv (![α, β] : Fin 2 → RationalSingularCohomology H.analytification (2 * p)) hαβ
      (rationalHodgeSubspace (H.hodgeBigrading p)) hspan.symm).symm⟩

/-- The `i`-th ruling basis vector is the `i`-th ruling class as a fiber element. -/
theorem rulingBasis_apply (α β : RationalSingularCohomology H.analytification (2 * p))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology H.analytification (2 * p)))
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ (Set.range (![α, β] : Fin 2 → RationalSingularCohomology H.analytification (2 * p)))) (i : Fin 2) :
    ((rulingBasis α β hαβ hspan i : ClassicalHodgeFiber V H p) : RationalSingularCohomology H.analytification (2 * p)) =
      (![α, β] : Fin 2 → RationalSingularCohomology H.analytification (2 * p)) i := by
  have hrepr : (rulingBasis α β hαβ hspan).repr =
      (GSTFiniteLineChartBasis.spanEquiv (![α, β] : Fin 2 → RationalSingularCohomology H.analytification (2 * p)) hαβ
        (rationalHodgeSubspace (H.hodgeBigrading p)) hspan.symm).symm := rfl
  have hbs : (rulingBasis α β hαβ hspan).repr.symm (Finsupp.single i (1 : ℚ)) = rulingBasis α β hαβ hspan i := by
    first
    | rfl
    | exact Module.Basis.repr_symm_apply (rulingBasis α β hαβ hspan) i
  rw [← hbs, hrepr, LinearEquiv.symm_symm]
  exact congrArg Subtype.val (GSTFiniteLineChartBasis.spanEquiv_single
    (![α, β] : Fin 2 → RationalSingularCohomology H.analytification (2 * p)) hαβ
    (rationalHodgeSubspace (H.hodgeBigrading p)) hspan.symm i)

/-- **A SWAP LAW IS THE SWAP LETTER OF THE RULING BASIS.**  Any operator exchanging the
two ruling classes (`T (a α + b β) = b α + a β`) acts on the fiber as `E_{0,1}+E_{1,0}`. -/
theorem swapLaw_apply (T : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] RationalSingularCohomology H.analytification (2 * p))
    (α β : RationalSingularCohomology H.analytification (2 * p))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology H.analytification (2 * p)))
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ (Set.range (![α, β] : Fin 2 → RationalSingularCohomology H.analytification (2 * p))))
    (hT : ∀ a b : ℚ, T (a • α + b • β) = b • α + a • β) (x : ClassicalHodgeFiber V H p) :
    T x.1 = ((swapLetter (rulingBasis α β hαβ hspan) x : ClassicalHodgeFiber V H p) :
      RationalSingularCohomology H.analytification (2 * p)) := by
  obtain ⟨u, hu⟩ := GSTQuadricHodgeData.quadricMiddleLine_surjective (V := V) (H := H) α β hspan x
  have hval : u.1 • α + u.2 • β = x.1 := congrArg Subtype.val hu
  have hxs : u.1 • rulingBasis α β hαβ hspan 0 + u.2 • rulingBasis α β hαβ hspan 1 = x := by
    apply Subtype.ext
    show u.1 • ((rulingBasis α β hαβ hspan 0 : ClassicalHodgeFiber V H p) : RationalSingularCohomology H.analytification (2 * p)) +
      u.2 • ((rulingBasis α β hαβ hspan 1 : ClassicalHodgeFiber V H p) : RationalSingularCohomology H.analytification (2 * p)) = x.1
    rw [rulingBasis_apply α β hαβ hspan 0, rulingBasis_apply α β hαβ hspan 1]
    exact hval
  have hc0 : (rulingBasis α β hαβ hspan).coord 0 x = u.1 := by
    rw [← hxs, map_add, map_smul, map_smul, basis_coord_dual _ 0 0, basis_coord_dual _ 0 1, if_pos rfl,
      if_neg (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
  have hc1 : (rulingBasis α β hαβ hspan).coord 1 x = u.2 := by
    rw [← hxs, map_add, map_smul, map_smul, basis_coord_dual _ 1 0, basis_coord_dual _ 1 1,
      if_neg (by decide : (1 : Fin 2) ≠ 0), if_pos rfl, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add]
  show T x.1 = (rulingBasis α β hαβ hspan).coord 1 x • ((rulingBasis α β hαβ hspan 0 : ClassicalHodgeFiber V H p) :
      RationalSingularCohomology H.analytification (2 * p)) +
    (rulingBasis α β hαβ hspan).coord 0 x • ((rulingBasis α β hαβ hspan 1 : ClassicalHodgeFiber V H p) :
      RationalSingularCohomology H.analytification (2 * p))
  rw [rulingBasis_apply α β hαβ hspan 0, rulingBasis_apply α β hαβ hspan 1, hc0, hc1, ← hval]
  exact hT u.1 u.2

variable (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
  (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
  (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
  (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p) (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
  (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
  (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
  (hswap : QuadricRulingSeedSwap m Z_A Z_B)

/-- The assembled quadric middle chart data (Route C). -/
def quadricDatum : HodgeBigradedBettiData (quadricWorld m) := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap

/-- **THE QUADRIC RULING BASIS**: the middle fiber is the span of the two ruling classes
(`quadricHodgeDataC_middleFiber`). -/
noncomputable def quadricRulingBasis : Module.Basis (Fin 2) ℚ (ClassicalHodgeFiber (quadricWorld m) (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m) :=
  rulingBasis (V := quadricWorld m) (H := (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap)) (p := m) α β hαβ
    (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)

/-- **THE QUADRIC SWAP LETTER IS HODGE-COMPATIBLE** — the ruling-swap realized
correspondence of Route C (the involution's graph with the middle swap operator) preserves
the middle fiber (`quadricRulingSwapWordC_hodge` through the one-letter packaging receipt). -/
theorem quadric_swapLetter_hodgeCompatible :
    (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).HodgeCompatible := by
  intro γ
  have h := quadricRulingSwapWordC_hodge m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap γ
  rw [quadricRulingSwapWordC_operator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap] at h
  exact h

/-- **THE QUADRIC SWAP LETTER IS THE RULING BASIS'S SWAP LETTER `E_{0,1}+E_{1,0}`**
(`quadricSwapOperator_swap` through `swapLaw_apply`); its operator is in the supply span. -/
theorem quadric_swapLetter_eq :
    (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).hodgeOperator
      (quadric_swapLetter_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) =
      swapLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  show quadricSwapOperator m A α β hαβ x.1 = _
  exact swapLaw_apply (V := quadricWorld m) (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m)
    (quadricSwapOperator m A α β hαβ) α β hαβ (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)
    (quadricSwapOperator_swap m A α β hαβ) x

/-- **THE NAMED MISSING LEMMA — THE QUADRIC RULING-LETTER CORRESPONDENCE.**  A
Hodge-compatible realized closed correspondence of the quadric middle chart whose Hodge
operator is the fold letter `E_{1,0}` of the quadric ruling basis (classically the
self-paired ruling correspondence).  The corpus realizes only the swap
(`quadricRulingSwapLetterC`); no ruling-letter or ruling-projector correspondence exists
in GSTQuadricSeeds / GSTQuadricRulingAction / GSTQuadricCarrierGrowth. -/
def QuadricRulingLetterSupply : Prop :=
  ∃ R : RealizedFiniteClosedCorrespondence (quadricWorld m) (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m, ∃ hR : R.HodgeCompatible,
    R.hodgeOperator hR = foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)

/-- **THE QUADRIC SUPPLY REDUCTION (positive half).**  The ruling letter realized ⟹
the residual's SUPPLY conjunct at the quadric middle chart, at the quadric ruling basis
(rank two: the fold is the single letter `E_{1,0}`). -/
theorem quadric_supply_of_rulingLetter (h : QuadricRulingLetterSupply m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    successorFold 1 (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).coord ∈
      SupplySpan (quadricWorld m) (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m := by
  rw [fold_two_eq]
  exact SupplySpan_of_letter _ _ _ h

/-- **THE DIAGONAL-AND-SWAP CALCULUS IS INSUFFICIENT AT THE QUADRIC.**  Even if both
ruling projectors `E_00`, `E_11` were realized, with the realized swap letter they do NOT
supply the quadric fold (`foldLetter_not_mem_diagSwap_span` at the quadric ruling basis). -/
theorem quadric_foldLetter_not_mem_diagSwap_span :
    foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) ∉
      Submodule.span ℚ (Set.range (![diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0,
        diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1,
        swapLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)] :
        Fin 3 → Module.End ℚ (ClassicalHodgeFiber (quadricWorld m) (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m))) :=
  foldLetter_not_mem_diagSwap_span _

/-- **THE QUADRIC KÜNNETH ROW.**  If the two ruling projectors are realized, the identity
is in the quadric supply span (`diagLetter_sum_eq_id`): the projector identity
decomposition is NOT the missing piece — the off-diagonal ruling letter is. -/
theorem quadric_identity_supply_of_projectors
    (h0 : ∃ R : RealizedFiniteClosedCorrespondence (quadricWorld m) (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m, ∃ hR : R.HodgeCompatible,
      R.hodgeOperator hR = diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0)
    (h1 : ∃ R : RealizedFiniteClosedCorrespondence (quadricWorld m) (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m, ∃ hR : R.HodgeCompatible,
      R.hodgeOperator hR = diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1) :
    (LinearMap.id : Module.End ℚ (ClassicalHodgeFiber (quadricWorld m) (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)) ∈
      SupplySpan (quadricWorld m) (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m := by
  have e0 := SupplySpan_of_letter _ _ _ h0
  have e1 := SupplySpan_of_letter _ _ _ h1
  rw [← diagLetter_sum_eq_id (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)]
  exact Submodule.add_mem _ e0 e1

end Quadric

/-! ## Receipts -/
#check finite_world_supply
#check quadric_swapLetter_eq
#check quadric_supply_of_rulingLetter
#print axioms quadric_swapLetter_eq
#print axioms quadric_supply_of_rulingLetter
#print axioms quadric_foldLetter_not_mem_diagSwap_span

end GSTQuadricSupplyDischarge
end -- noncomputable section
