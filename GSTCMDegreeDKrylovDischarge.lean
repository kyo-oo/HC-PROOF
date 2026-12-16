import GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
import Mathlib.Tactic.Module

/-! # The rank-3 cubic CM discharge (Wave 4, deliverable D7)

A single Hodge-compatible realized closed correspondence whose Hodge
operator satisfies a cubic polynomial with NO rational root, on a
3-dimensional rational Hodge fiber, with a nonzero algebraic seed: the
single-letter word certificate is then Krylov cyclic.

The proof is completely elementary — no polynomial-ring Bézout, no
irreducibility machinery:

* §1 (eigen case): a nonzero eigenvector of the operator would make its
  eigenvalue a rational root of the cubic (evaluate the operator identity
  on the eigenvector) — forbidden.
* §2 (quadratic relation killer): if the seed satisfied a quadratic
  relation `T²w + βTw + αw = 0`, then substituting the cubic identity
  gives `(β²−α+s₂β+s₁)•Tw + (αβ+s₂α−s₀)•w = 0`. If the `Tw`-coefficient
  is nonzero this is an eigenvector (§1); if it is zero, both
  coefficients vanish, and then `s₂+β` is a rational root of the cubic —
  the identity
  `(s₂+β)³ − s₂(s₂+β)² + s₁(s₂+β) − s₀ = (s₂+β)·(β²−α+s₂β+s₁) + (αβ+s₂α−s₀)`
  is pure ring arithmetic.
* §3 (main): linear independence of `![orbit 0, orbit 1, orbit 2]` by
  the case cascade (quadratic → §2, linear → §1, constant → seed ≠ 0),
  then `card = finrank = 3` closes the span, template-verbatim from the
  CI-green rank-two module.

The rank-free word algebra of `GSTCMRankTwoKrylovDischarge` is restated
locally (§0, verbatim bodies) because that module imports
`GSTNativeSingleFoldOrbitLawLanding`, which sits outside the active
import cone. -/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale

namespace GSTCMDegreeDKrylovDischarge

variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}
variable {p : Nat}

/-! ## §0 The single-letter word algebra (local restatement, verbatim) -/

/-- The single-letter word `[(1, R)]` has exactly R's cohomological
operator. -/
theorem realizedWordPair_singleton_cohomology
    (R : RealizedFiniteClosedCorrespondence V H p) :
    (realizedWordPair [(1, R)]).cohomologyOperator = R.cohomologyOperator := by
  simp [realizedWordPair, CycleClassOperatorPair.zero, CycleClassOperatorPair.smul,
    CycleClassOperatorPair.add]

/-- **The CM word certificate** (rank-free): one genuine realized closed
correspondence as a single-letter word with a genuine algebraic seed. -/
noncomputable def cmWordCertificate
    (R : RealizedFiniteClosedCorrespondence V H p)
    (hR : R.HodgeCompatible)
    (Z : codimensionCycles V.X p)
    (hZhodge : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)) :
    RealizedCorrespondenceKrylovCertificate V H p where
  word := [(1, R)]
  word_hodge := by
    intro alpha
    rw [realizedWordPair_singleton_cohomology]
    exact hR alpha
  seedCycle := Z
  seed_hodge := hZhodge

/-- The certificate's Hodge operator IS R's Hodge operator, pointwise. -/
theorem cmWordCertificate_hodgeOperator_apply
    (R : RealizedFiniteClosedCorrespondence V H p)
    (hR : R.HodgeCompatible)
    (Z : codimensionCycles V.X p)
    (hZhodge : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (alpha : ClassicalHodgeFiber V H p) :
    (cmWordCertificate R hR Z hZhodge).hodgeOperator alpha
      = R.hodgeOperator hR alpha := by
  apply Subtype.ext
  show (realizedWordPair [(1, R)]).cohomologyOperator alpha.1
      = R.cohomologyOperator alpha.1
  rw [realizedWordPair_singleton_cohomology]

/-! ## §1 The eigen case -/

/-- **NO EIGENVECTOR.** If `w ≠ 0` and `A • T w = -(B • w)` with `A ≠ 0`
(`T` the letter's Hodge operator), then `w` is an eigenvector of `T`
with eigenvalue `-B * A⁻¹`, and evaluating the cubic operator identity
on `w` forces that eigenvalue to be a rational root of
`c³ − s₂c² + s₁c − s₀` — contradiction. -/
theorem no_eigenvector_of_cubic_no_root
    (R : RealizedFiniteClosedCorrespondence V H p) (hR : R.HodgeCompatible)
    (s0 s1 s2 : ℚ)
    (hT : ∀ w : ClassicalHodgeFiber V H p,
      R.hodgeOperator hR (R.hodgeOperator hR (R.hodgeOperator hR w))
        = s2 • R.hodgeOperator hR (R.hodgeOperator hR w)
          - s1 • R.hodgeOperator hR w + s0 • w)
    (hnoroot : ∀ c : ℚ, c*c*c - s2*c*c + s1*c - s0 ≠ 0)
    (w : ClassicalHodgeFiber V H p) (hw : w ≠ 0)
    (A B : ℚ) (hA : A ≠ 0)
    (hAB : A • R.hodgeOperator hR w = -(B • w)) : False := by
  classical
  have hlam : R.hodgeOperator hR w = (-B * A⁻¹) • w := by
    have hX : R.hodgeOperator hR w = ((A⁻¹ * A) • R.hodgeOperator hR w) := by
      rw [inv_mul_cancel₀ hA, one_smul]
    have hstep : ((A⁻¹ * A) • R.hodgeOperator hR w)
        = A⁻¹ • (A • R.hodgeOperator hR w) :=
      (smul_smul A⁻¹ A (R.hodgeOperator hR w)).symm
    have hY : ((A⁻¹ * A) • R.hodgeOperator hR w) = ((-B * A⁻¹) • w) := by
      rw [hstep, hAB]
      module
    exact hX.trans hY
  have hT2 : R.hodgeOperator hR (R.hodgeOperator hR w)
      = ((-B * A⁻¹) * (-B * A⁻¹)) • w := by
    simp only [hlam, map_smul, smul_smul]
  have hT3 : R.hodgeOperator hR (R.hodgeOperator hR (R.hodgeOperator hR w))
      = ((-B * A⁻¹) * (-B * A⁻¹) * (-B * A⁻¹)) • w := by
    simp only [hlam, map_smul, smul_smul]
  have hfin : ((-B * A⁻¹) * (-B * A⁻¹) * (-B * A⁻¹)
      - s2 * ((-B * A⁻¹) * (-B * A⁻¹)) + s1 * (-B * A⁻¹) - s0) • w = 0 := by
    have h' := hT w
    rw [hT3, hT2, hlam] at h'
    have hX : ((-B * A⁻¹) * (-B * A⁻¹) * (-B * A⁻¹)
        - s2 * ((-B * A⁻¹) * (-B * A⁻¹)) + s1 * (-B * A⁻¹) - s0) • w
        = ((-B * A⁻¹) * (-B * A⁻¹) * (-B * A⁻¹)) • w
          - (s2 • (((-B * A⁻¹) * (-B * A⁻¹)) • w)
             - s1 • ((-B * A⁻¹) • w) + s0 • w) := by
      module
    rw [hX, sub_eq_zero]
    exact h'
  rcases smul_eq_zero.mp hfin with h0 | hw0
  · exact hnoroot (-B * A⁻¹) (by linear_combination h0)
  · exact hw hw0

/-! ## §2 The quadratic-relation killer -/

/-- **NO QUADRATIC RELATION.** If `w ≠ 0` satisfies
`T²w + β•Tw + α•w = 0`, then either the induced `Tw`-coefficient
`β²−α+s₂β+s₁` is nonzero — and §1 fires on the resulting eigenvector
shape — or both coefficients vanish, and then `s₂+β` is a rational root
of the cubic by the ring identity
`(s₂+β)³ − s₂(s₂+β)² + s₁(s₂+β) − s₀ = (s₂+β)·(β²−α+s₂β+s₁) + (αβ+s₂α−s₀)`.
Both exits are contradictions. -/
theorem no_quadratic_relation_of_cubic_no_root
    (R : RealizedFiniteClosedCorrespondence V H p) (hR : R.HodgeCompatible)
    (s0 s1 s2 : ℚ)
    (hT : ∀ w : ClassicalHodgeFiber V H p,
      R.hodgeOperator hR (R.hodgeOperator hR (R.hodgeOperator hR w))
        = s2 • R.hodgeOperator hR (R.hodgeOperator hR w)
          - s1 • R.hodgeOperator hR w + s0 • w)
    (hnoroot : ∀ c : ℚ, c*c*c - s2*c*c + s1*c - s0 ≠ 0)
    (w : ClassicalHodgeFiber V H p) (hw : w ≠ 0)
    (α β : ℚ)
    (hq : R.hodgeOperator hR (R.hodgeOperator hR w)
      + β • R.hodgeOperator hR w + α • w = 0) : False := by
  classical
  -- Rewrite the relation as T²w = -(β•Tw + α•w).
  have e2 : R.hodgeOperator hR (R.hodgeOperator hR w)
      = -(β • R.hodgeOperator hR w + α • w) := by
    have hreg : R.hodgeOperator hR (R.hodgeOperator hR w)
        + (β • R.hodgeOperator hR w + α • w) = 0 := by
      rw [← add_assoc]
      exact hq
    exact eq_neg_of_add_eq_zero_left hreg
  -- Iterate the operator once: T³w = β²•Tw + αβ•w − α•Tw.
  have hL : R.hodgeOperator hR (R.hodgeOperator hR (R.hodgeOperator hR w))
      = (β*β) • R.hodgeOperator hR w + (α*β) • w
        - α • R.hodgeOperator hR w := by
    calc R.hodgeOperator hR (R.hodgeOperator hR (R.hodgeOperator hR w))
        = R.hodgeOperator hR (-(β • R.hodgeOperator hR w + α • w)) := by
            rw [← e2]
      _ = -(β • R.hodgeOperator hR (R.hodgeOperator hR w))
          - α • R.hodgeOperator hR w := by
            simp only [map_neg, map_add, map_smul]
            module
      _ = -(β • (-(β • R.hodgeOperator hR w + α • w)))
          - α • R.hodgeOperator hR w := by rw [e2]
      _ = (β*β) • R.hodgeOperator hR w + (α*β) • w
          - α • R.hodgeOperator hR w := by
            module
  -- Substitute both into the cubic identity: the key linear relation.
  have hkey : (β*β - α + s2*β + s1) • R.hodgeOperator hR w
      + (α*β + s2*α - s0) • w = 0 := by
    have h' := hT w
    rw [hL, e2] at h'
    have hX : (β*β - α + s2*β + s1) • R.hodgeOperator hR w
        + (α*β + s2*α - s0) • w
        = ((β*β) • R.hodgeOperator hR w + (α*β) • w
           - α • R.hodgeOperator hR w)
          - (s2 • (-(β • R.hodgeOperator hR w + α • w))
             - s1 • R.hodgeOperator hR w + s0 • w) := by
      module
    rw [hX, sub_eq_zero]
    exact h'
  rcases eq_or_ne (β*β - α + s2*β + s1) 0 with hA | hA
  · -- Both coefficients vanish: s₂ + β is a rational root.
    have hB : (α*β + s2*α - s0) • w = 0 := by
      have hX : (α*β + s2*α - s0) • w
          = ((β*β - α + s2*β + s1) • R.hodgeOperator hR w
            + (α*β + s2*α - s0) • w)
            - (β*β - α + s2*β + s1) • R.hodgeOperator hR w := by
        module
      rw [hX, hkey, hA]
      simp
    rcases smul_eq_zero.mp hB with hB0 | hw0
    · exact hnoroot (s2 + β) (by linear_combination (s2+β)*hA + hB0)
    · exact hw hw0
  · -- Eigenvector shape: §1 fires.
    have hAB : (β*β - α + s2*β + s1) • R.hodgeOperator hR w
        = -((α*β + s2*α - s0) • w) := eq_neg_of_add_eq_zero_left hkey
    exact no_eigenvector_of_cubic_no_root R hR s0 s1 s2 hT hnoroot w hw
      (β*β - α + s2*β + s1) (α*β + s2*α - s0) hA hAB

/-! ## §3 The main discharge -/

/-- **CYCLICITY AT A RANK-THREE CUBIC CM WEIGHT.** If the rational Hodge
fiber at `p` is three-dimensional, `R` is a Hodge-compatible realized
closed correspondence whose Hodge operator satisfies the cubic operator
identity `T³ = s₂T² − s₁T + s₀` with NO rational root of
`c³ − s₂c² + s₁c − s₀`, and `Z` is a genuine algebraic cycle whose class
is nonzero, then the single-letter CM word certificate is Krylov cyclic:
the first three orbit vectors are independent (any relation is a
quadratic, linear, or constant annihilator of the seed, each killed by
§2, §1, or the seed's nonvanishing), and three independent vectors in a
three-dimensional fiber span everything. -/
theorem isKrylovCyclic_of_cubic_CM_word
    (R : RealizedFiniteClosedCorrespondence V H p) (hR : R.HodgeCompatible)
    (s0 s1 s2 : ℚ)
    (hT : ∀ z : ClassicalHodgeFiber V H p,
      R.hodgeOperator hR (R.hodgeOperator hR (R.hodgeOperator hR z))
        = s2 • R.hodgeOperator hR (R.hodgeOperator hR z)
          - s1 • R.hodgeOperator hR z + s0 • z)
    (hnoroot : ∀ c : ℚ, c*c*c - s2*c*c + s1*c - s0 ≠ 0)
    [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (hrank : Module.finrank ℚ (ClassicalHodgeFiber V H p) = 3)
    (Z : codimensionCycles V.X p)
    (hZhodge : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (hZ : H.cycleClass p Z ≠ 0) :
    (cmWordCertificate R hR Z hZhodge).IsKrylovCyclic := by
  classical
  -- The seed orbit vector is nonzero: its underlying class is Z's class.
  have horb0ne : (cmWordCertificate R hR Z hZhodge).hodgeOrbit 0 ≠ 0 := by
    intro h0
    apply hZ
    have hval : Subtype.val ((cmWordCertificate R hR Z hZhodge).hodgeOrbit 0)
        = Subtype.val (0 : ClassicalHodgeFiber V H p) :=
      congrArg Subtype.val h0
    exact hval
  -- The orbit steps are the letter's operator (single-letter bridge).
  have hop : ∀ k : ℕ, (cmWordCertificate R hR Z hZhodge).hodgeOrbit (k + 1)
      = R.hodgeOperator hR ((cmWordCertificate R hR Z hZhodge).hodgeOrbit k) := by
    intro k
    show (cmWordCertificate R hR Z hZhodge).hodgeOperator
        ((cmWordCertificate R hR Z hZhodge).hodgeOrbit k)
      = R.hodgeOperator hR ((cmWordCertificate R hR Z hZhodge).hodgeOrbit k)
    rw [cmWordCertificate_hodgeOperator_apply]
  -- Independence of the first three orbit vectors.
  have hLI : LinearIndependent ℚ
      ![(cmWordCertificate R hR Z hZhodge).hodgeOrbit 0,
        (cmWordCertificate R hR Z hZhodge).hodgeOrbit 1,
        (cmWordCertificate R hR Z hZhodge).hodgeOrbit 2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons] at hg
    rw [hop 1, hop 0] at hg
    -- Quadratic exit.
    have hg2 : g 2 = 0 := by
      by_contra hgne
      have hreg : (g 2) • R.hodgeOperator hR (R.hodgeOperator hR
            ((cmWordCertificate R hR Z hZhodge).hodgeOrbit 0))
          + ((g 0) • (cmWordCertificate R hR Z hZhodge).hodgeOrbit 0
            + (g 1) • R.hodgeOperator hR
              ((cmWordCertificate R hR Z hZhodge).hodgeOrbit 0)) = 0 := by
        rw [add_comm ((g 2) • R.hodgeOperator hR (R.hodgeOperator hR
            ((cmWordCertificate R hR Z hZhodge).hodgeOrbit 0)))
            ((g 0) • (cmWordCertificate R hR Z hZhodge).hodgeOrbit 0
            + (g 1) • R.hodgeOperator hR
              ((cmWordCertificate R hR Z hZhodge).hodgeOrbit 0))]
        exact hg
      have h3 := eq_neg_of_add_eq_zero_left hreg
      have hq : R.hodgeOperator hR (R.hodgeOperator hR
            ((cmWordCertificate R hR Z hZhodge).hodgeOrbit 0))
          + (g 1 * (g 2)⁻¹) • R.hodgeOperator hR
            ((cmWordCertificate R hR Z hZhodge).hodgeOrbit 0)
          + (g 0 * (g 2)⁻¹) • (cmWordCertificate R hR Z hZhodge).hodgeOrbit 0
          = 0 := by
        have h1 : R.hodgeOperator hR (R.hodgeOperator hR
              ((cmWordCertificate R hR Z hZhodge).hodgeOrbit 0))
            = ((g 2)⁻¹) • ((g 2) • R.hodgeOperator hR (R.hodgeOperator hR
                ((cmWordCertificate R hR Z hZhodge).hodgeOrbit 0))) := by
          rw [smul_smul, inv_mul_cancel₀ hgne, one_smul]
        rw [h1, h3]
        rw [smul_neg, smul_add, smul_smul, smul_smul]
        module
      exact no_quadratic_relation_of_cubic_no_root R hR s0 s1 s2 hT hnoroot
        ((cmWordCertificate R hR Z hZhodge).hodgeOrbit 0) horb0ne
        (g 0 * (g 2)⁻¹) (g 1 * (g 2)⁻¹) hq
    -- Linear exit.
    have hg1 : g 1 = 0 := by
      by_contra hgne1
      have hg' : (g 0) • (cmWordCertificate R hR Z hZhodge).hodgeOrbit 0
          + (g 1) • R.hodgeOperator hR
            ((cmWordCertificate R hR Z hZhodge).hodgeOrbit 0) = 0 := by
        have hthis := hg
        simp only [hg2, zero_smul, add_zero] at hthis
        exact hthis
      have hreg : (g 1) • R.hodgeOperator hR
            ((cmWordCertificate R hR Z hZhodge).hodgeOrbit 0)
          + (g 0) • (cmWordCertificate R hR Z hZhodge).hodgeOrbit 0 = 0 := by
        rw [add_comm ((g 1) • R.hodgeOperator hR
            ((cmWordCertificate R hR Z hZhodge).hodgeOrbit 0))
            ((g 0) • (cmWordCertificate R hR Z hZhodge).hodgeOrbit 0)]
        exact hg'
      exact no_eigenvector_of_cubic_no_root R hR s0 s1 s2 hT hnoroot
        ((cmWordCertificate R hR Z hZhodge).hodgeOrbit 0) horb0ne
        (g 1) (g 0) hgne1 (eq_neg_of_add_eq_zero_left hreg)
    -- Constant exit.
    have hg0 : g 0 = 0 := by
      have hg' : (g 0) • (cmWordCertificate R hR Z hZhodge).hodgeOrbit 0 = 0 := by
        have hthis := hg
        simp only [hg2, hg1, zero_smul, add_zero] at hthis
        exact hthis
      rcases smul_eq_zero.mp hg' with h0 | hw0
      · exact h0
      · exact absurd hw0 horb0ne
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  -- Three independent vectors in a three-dimensional fiber span everything.
  have htop : Submodule.span ℚ
      (Set.range (![(cmWordCertificate R hR Z hZhodge).hodgeOrbit 0,
        (cmWordCertificate R hR Z hZhodge).hodgeOrbit 1,
        (cmWordCertificate R hR Z hZhodge).hodgeOrbit 2] :
        Fin 3 → ClassicalHodgeFiber V H p)) = ⊤ :=
    hLI.span_eq_top_of_card_eq_finrank' (by simpa [hrank])
  -- The orbit range contains the spanning triple (indices 0, 1, 2).
  have hsub : Set.range (![(cmWordCertificate R hR Z hZhodge).hodgeOrbit 0,
      (cmWordCertificate R hR Z hZhodge).hodgeOrbit 1,
      (cmWordCertificate R hR Z hZhodge).hodgeOrbit 2] :
      Fin 3 → ClassicalHodgeFiber V H p)
      ⊆ Set.range (cmWordCertificate R hR Z hZhodge).hodgeOrbit := by
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  show Submodule.span ℚ
      (Set.range (cmWordCertificate R hR Z hZhodge).hodgeOrbit) = ⊤
  have hle : ⊤ ≤ Submodule.span ℚ
      (Set.range (cmWordCertificate R hR Z hZhodge).hodgeOrbit) := by
    rw [← htop]
    exact Submodule.span_le.mpr
      (hsub.trans
        (Submodule.subset_span
          (s := Set.range (cmWordCertificate R hR Z hZhodge).hodgeOrbit)))
  exact top_le_iff.mp hle

#print axioms realizedWordPair_singleton_cohomology
#print axioms cmWordCertificate_hodgeOperator_apply
#print axioms no_eigenvector_of_cubic_no_root
#print axioms no_quadratic_relation_of_cubic_no_root
#print axioms isKrylovCyclic_of_cubic_CM_word

end GSTCMDegreeDKrylovDischarge
