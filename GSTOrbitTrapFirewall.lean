import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
import GSTClassicalHodgeRankFreeArsenalIrreducibility
import GSTClassicalHodgeDiagonalIdentityCorrespondence
import GSTPersistentHilbertReturn

/-!
# GST ORBIT-TRAP FIREWALL

The orbit trap (Wave-2 verdict 1): every Hodge-compatible realized letter
preserves the algebraic Hodge subspace `W := AlgebraicHodgeSubspace V H p`,
because its native/cohomology square is genuine
(`RealizedFiniteClosedCorrespondence.maps_algebraicHodgeSubspace`), and hence
every operator in the rational span of such letters preserves `W` by
linearity. Consequently:

* a FULL realized letter span (the operator-supply hypothesis of
  `weight_of_full_realized_span`) forces `W = ⊤` as soon as ONE nonzero
  algebraic Hodge class exists — the full-realized-span hypothesis secretly
  contains the Hodge statement at that weight;
* a dual native frame driven by a successor fold inside the realized span
  stays entirely inside `W` once its first vector does.

The nonzero algebraic seed hypothesis in
`fiber_eq_algebraic_of_full_realized_span` is necessary and mirrors the
corpus pattern `algebraicHodgeSubspace_eq_top_of_seed_and_arsenal`: when
`W = ⊥` every endomorphism trivially preserves `W`, and a one-dimensional
fiber already has full realized span from the (always available, always
Hodge-compatible) diagonal letter alone, while a degenerate cycle-class map
keeps `W = ⊥`. The rank-one witness is built exactly like the corpus matrix
units `hodgeMatrixUnit` (`LinearMap.smulRight` of a scaled `hodgeCoordinate`):
reading a nonzero coordinate of the algebraic seed and writing a Hodge class
outside `W`. An annihilator functional killing `W` would instead produce a
rank-one map that PRESERVES `W` and is useless here.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeAtomicSpan
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeDiagonalIdentityCorrespondence
open GSTPersistentHilbertReturn

namespace GSTOrbitTrapFirewall

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
variable {p : ℕ}

/-- A submodule is not the bottom submodule exactly when it contains a
nonzero vector. -/
theorem exists_mem_ne_zero_of_ne_bot
    {M : Type*} [AddCommGroup M] [Module ℚ M]
    {U : Submodule ℚ M} (hU : U ≠ ⊥) :
    ∃ x : M, x ∈ U ∧ x ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  refine hU ?_
  refine le_antisymm ?_ bot_le
  intro x hx
  rw [hcon x hx]
  exact Submodule.zero_mem _

#print axioms exists_mem_ne_zero_of_ne_bot

/-- **LINEARITY HALF OF THE ORBIT TRAP.** Every operator in the rational
span of the Hodge operators of Hodge-compatible realized letters preserves
the algebraic Hodge subspace. -/
theorem realized_span_preserves_algebraic
    {ι : Type*} (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible)
    (T : Module.End ℚ (ClassicalHodgeFiber V H p))
    (hT : T ∈ Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))))
    {w : ClassicalHodgeFiber V H p}
    (hw : w ∈ AlgebraicHodgeSubspace V H p) :
    T w ∈ AlgebraicHodgeSubspace V H p := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hT
  · intro A hA
    obtain ⟨i, rfl⟩ := hA
    exact (R i).maps_algebraicHodgeSubspace (hR i) w hw
  · simpa using (AlgebraicHodgeSubspace V H p).zero_mem
  · intro A B _ _ hA hB
    rw [LinearMap.add_apply]
    exact (AlgebraicHodgeSubspace V H p).add_mem hA hB
  · intro q A _ hA
    rw [LinearMap.smul_apply]
    exact (AlgebraicHodgeSubspace V H p).smul_mem q hA

#print axioms realized_span_preserves_algebraic

/-- **THE ORBIT-TRAP FIREWALL (seed form).** If the rational span of the
Hodge operators of Hodge-compatible realized letters is the full
endomorphism algebra of the Hodge fiber, then one nonzero algebraic Hodge
class already forces every Hodge class of the fiber to be algebraic.

The proof: every endomorphism preserves `W` (span = ⊤ and
`realized_span_preserves_algebraic`); if `W ⊊ F`, pick `v ∉ W`, and let `i`
be a basis direction with nonzero coordinate on the seed. The rank-one map
`(hodgeCoordinate i seed)⁻¹ • hodgeCoordinate i ⊗ v` sends the seed to
`v ∉ W`, so it does not preserve `W` — yet it must, being an
endomorphism. Contradiction. -/
theorem fiber_eq_algebraic_of_full_realized_span_of_seed
    {ι : Type*} (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible)
    (hfull : Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤)
    (seed : ClassicalHodgeFiber V H p)
    (hseedmem : seed ∈ AlgebraicHodgeSubspace V H p)
    (hseedne : seed ≠ 0) :
    AlgebraicHodgeSubspace V H p = ⊤ := by
  have hpres : ∀ T : Module.End ℚ (ClassicalHodgeFiber V H p),
      ∀ w : ClassicalHodgeFiber V H p, w ∈ AlgebraicHodgeSubspace V H p →
        T w ∈ AlgebraicHodgeSubspace V H p := by
    intro T w hw
    exact realized_span_preserves_algebraic R hR T
      (by rw [hfull]; exact Submodule.mem_top) w hw
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v : ClassicalHodgeFiber V H p,
      v ∉ AlgebraicHodgeSubspace V H p := by
    by_contra hcon
    push_neg at hcon
    exact hne (by
      apply top_unique
      intro x _
      exact hcon x)
  obtain ⟨i, hi⟩ := exists_nonzero_hodgeCoordinate hseedne
  have hE : (LinearMap.smulRight ((hodgeCoordinate i seed)⁻¹ • hodgeCoordinate i) v) seed
      = v := by
    rw [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
      inv_mul_cancel₀ hi, one_smul]
  have hmem : (LinearMap.smulRight ((hodgeCoordinate i seed)⁻¹ • hodgeCoordinate i) v) seed
      ∈ AlgebraicHodgeSubspace V H p :=
    hpres _ seed hseedmem
  rw [hE] at hmem
  exact hv hmem

#print axioms fiber_eq_algebraic_of_full_realized_span_of_seed

/-- **THE ORBIT-TRAP FIREWALL.** If the rational span of the Hodge operators
of Hodge-compatible realized letters is the full endomorphism algebra of the
Hodge fiber, then, provided the algebraic Hodge subspace is nonzero, every
Hodge class of the fiber is algebraic.

The nonzero-seed hypothesis is necessary: with `W = ⊥` every endomorphism
trivially preserves `W`, and a one-dimensional fiber already has full
realized span from the diagonal letter alone. This is the letter-span
analogue of the certificate form
`RealizedCorrespondenceKrylovCertificate.algebraicHodgeSubspace_eq_top`
(cyclicity contains the seed in `W`; a full letter span does not, so the
seed must be supplied). -/
theorem fiber_eq_algebraic_of_full_realized_span
    {ι : Type*} (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible)
    (hfull : Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤)
    (hseed : AlgebraicHodgeSubspace V H p ≠ ⊥) :
    AlgebraicHodgeSubspace V H p = ⊤ := by
  obtain ⟨seed, hseedmem, hseedne⟩ := exists_mem_ne_zero_of_ne_bot hseed
  exact fiber_eq_algebraic_of_full_realized_span_of_seed R hR hfull seed hseedmem hseedne

#print axioms fiber_eq_algebraic_of_full_realized_span

/-- **ORBIT-TRAP DISCHARGE OF THE FULL-REALIZED-SPAN SETUP.** In the exact
hypothesis configuration of `weight_of_full_realized_span` (full realized
letter span, native seed cycle `Z`, and a finite Hodge basis whose first
vector is the seed class), the algebraic Hodge subspace is automatically
nonzero — the basis seed is a nonzero algebraic class — so the Hodge
statement at that weight already holds. The operator-supply hypothesis
secretly contains the Hodge conclusion. -/
theorem fiber_eq_algebraic_of_full_realized_span_of_basis_seed
    {ι : Type*} (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible)
    (hfull : Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤)
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (d : ℕ) (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (hseed : b 0 = ⟨H.cycleClass p Z, hZ⟩) :
    AlgebraicHodgeSubspace V H p = ⊤ := by
  refine fiber_eq_algebraic_of_full_realized_span_of_seed R hR hfull (b 0) ?_ ?_
  · rw [mem_AlgebraicHodgeSubspace_iff,
      ← smoothProjective_cycleClass_range_eq_atomic_span V H p]
    exact ⟨Z, (congrArg Subtype.val hseed).symm⟩
  · exact b.ne_zero 0

#print axioms fiber_eq_algebraic_of_full_realized_span_of_basis_seed

/-- **THE ORBIT-TRAP FIREWALL (frame form).** If the dual successor fold of
a finite native frame lies in the realized span of Hodge-compatible letters,
then the whole frame is algebraic as soon as its first vector is: every
realized-span operator preserves the algebraic subspace, and the fold maps
each `v j` exactly to `v (j + 1)` on the dual frame. -/
theorem frame_mem_algebraic_of_successorFold_span
    (d : ℕ) (v : Fin (d + 1) → ClassicalHodgeFiber V H p)
    (ell : Fin (d + 1) → ClassicalHodgeFiber V H p →ₗ[ℚ] ℚ)
    (hdual : ∀ i j, ell i (v j) = if i = j then 1 else 0)
    {ι : Type*} (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible)
    (hT : successorFold d v ell ∈
      Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))))
    (h0 : v 0 ∈ AlgebraicHodgeSubspace V H p) :
    ∀ j : Fin (d + 1), v j ∈ AlgebraicHodgeSubspace V H p := by
  have hstep : ∀ x : ClassicalHodgeFiber V H p, x ∈ AlgebraicHodgeSubspace V H p →
      successorFold d v ell x ∈ AlgebraicHodgeSubspace V H p :=
    fun x hx => realized_span_preserves_algebraic R hR _ hT x hx
  have key : ∀ n : ℕ, ∀ j : Fin (d + 1), j.val ≤ n →
      v j ∈ AlgebraicHodgeSubspace V H p := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have hj0 : j.val = 0 := by omega
      have hje : j = (⟨0, by omega⟩ : Fin (d + 1)) := Fin.ext hj0
      rw [hje]
      simpa using h0
    | succ n ih =>
      intro j hj
      by_cases hjn : j.val ≤ n
      · exact ih j hjn
      · have hislt := j.isLt
        have hj1 : j.val = n + 1 := by omega
        have hlt : n + 1 < d + 1 := by omega
        have hprev : n < d + 1 := by omega
        have hgen : successorFold d v ell (v ⟨n, hprev⟩) =
            if h : n + 1 < d + 1 then v ⟨n + 1, h⟩ else 0 :=
          successorFold_generator d v ell hdual ⟨n, hprev⟩
        rw [dif_pos hlt] at hgen
        have hmem : successorFold d v ell (v ⟨n, hprev⟩) ∈ AlgebraicHodgeSubspace V H p :=
          hstep _ (ih ⟨n, hprev⟩ (Nat.le_refl n))
        rw [hgen] at hmem
        have hje : j = (⟨n + 1, hlt⟩ : Fin (d + 1)) := Fin.ext hj1
        rw [hje]
        exact hmem
  intro j
  exact key j.val j (Nat.le_refl j.val)

#print axioms frame_mem_algebraic_of_successorFold_span

/-- The genuine diagonal correspondence is Hodge-compatible: its cohomology
operator is literally the identity, which preserves every Hodge class. This
letter is available on every smooth projective variety and in every weight. -/
theorem diagonalRealized_hodgeCompatible :
    (diagonalRealized (V := V) (H := H) (p := p)).HodgeCompatible := by
  intro alpha
  rw [diagonalRealized_cohomologyOperator]
  exact alpha.2

#print axioms diagonalRealized_hodgeCompatible

/-- The diagonal letter's Hodge operator is literally the identity on the
Hodge fiber. -/
theorem diagonalRealized_hodgeOperator_eq_id :
    (diagonalRealized (V := V) (H := H) (p := p)).hodgeOperator
      diagonalRealized_hodgeCompatible = LinearMap.id := by
  apply LinearMap.ext
  intro alpha
  rfl

@[simp] theorem diagonalRealized_hodgeOperator_apply
    (alpha : ClassicalHodgeFiber V H p) :
    (diagonalRealized (V := V) (H := H) (p := p)).hodgeOperator
      diagonalRealized_hodgeCompatible alpha = alpha := rfl

#print axioms diagonalRealized_hodgeOperator_eq_id
#print axioms diagonalRealized_hodgeOperator_apply

end GSTOrbitTrapFirewall
