import GSTNativeSingularDetectorChain
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Finite actual singular detector packets

The genuinely closed rational singular detector of the native cohomology
pairing has a finite simplex expansion.  Clearing exactly those finitely many
denominators yields an integer-weighted simplex packet, whose rational
realization is still a cycle and scales every prescribed detector read by the
same strictly positive integer.  No algebraic-cycle class or global contact
nonvanishing is supplied here. -/

noncomputable section
open CategoryTheory Limits AlgebraicTopology
open scoped Simplicial BigOperators
namespace GSTNativeSingularChainPacket
open GSTNativeSingularDetectorChain

abbrev Simplex (X : TopCat) (n : ℕ) := (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)

/-- The owner's literal singular-chain object is the coproduct of one
rational coefficient module for each genuine singular simplex. -/
noncomputable def chainCoefficients (X : TopCat) (n : ℕ) :
    ↥((singularChainsOf X).X n) ≃ₗ[ℚ] (Simplex X n →₀ ℚ) := by
  classical
  change ↥(∐ fun _ : Simplex X n => ModuleCat.of ℚ ℚ) ≃ₗ[ℚ] _
  exact (ModuleCat.coprodIsoDirectSum (fun _ : Simplex X n => ModuleCat.of ℚ ℚ)).toLinearEquiv.trans
    (finsuppLequivDFinsupp ℚ).symm

/-- A genuine simplex summand, not an arbitrary label. -/
noncomputable def generator (X : TopCat) (n : ℕ) (σ : Simplex X n) :
    (singularChainsOf X).X n :=
  (Sigma.ι (fun _ : Simplex X n => ModuleCat.of ℚ ℚ) σ).hom 1

theorem coeff_generator (X : TopCat) (n : ℕ) (σ : Simplex X n) :
    chainCoefficients X n (generator X n σ) = Finsupp.single σ 1 := by
  classical
  have h := ModuleCat.ι_coprodIsoDirectSum_hom
    (fun _ : Simplex X n => ModuleCat.of ℚ ℚ) σ
  have he := congrArg (fun f => f.hom (1 : ℚ)) h
  change (ModuleCat.coprodIsoDirectSum _).hom.hom (generator X n σ) =
    DirectSum.lof ℚ (Simplex X n) (fun _ => ℚ) σ 1 at he
  change (finsuppLequivDFinsupp ℚ).symm
    ((ModuleCat.coprodIsoDirectSum _).hom.hom (generator X n σ)) = _
  rw [he]
  apply (finsuppLequivDFinsupp ℚ).injective
  simp [DirectSum.lof]
  rfl

/-- The finite actual simplex packet realizes back in the actual singular chain. -/
def realize (X : TopCat) (n : ℕ) (w : Simplex X n →₀ ℚ) : (singularChainsOf X).X n :=
  (chainCoefficients X n).symm w

theorem realize_sum (X : TopCat) (n : ℕ) (w : Simplex X n →₀ ℚ) :
    realize X n w = w.sum (fun σ a => a • generator X n σ) := by
  classical
  apply (chainCoefficients X n).injective
  unfold realize
  rw [LinearEquiv.apply_symm_apply]
  rw [Finsupp.sum, map_sum]
  simp_rw [map_smul, coeff_generator]
  simpa only [Finsupp.sum, Finsupp.smul_single, smul_eq_mul, mul_one] using (Finsupp.sum_single w).symm

/-- A finite rational packet has a common positive integral denominator. -/
theorem clear_finite_denominators {I : Type} (w : I →₀ ℚ) :
    ∃ (D : ℕ) (v : I →₀ ℤ), 0 < D ∧
      ∀ i, (D : ℚ) * w i = (v i : ℚ) := by
  classical
  let D := ∏ i ∈ w.support, (w i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => Rat.den_pos _
  have hv : ∀ i, ∃ a : ℤ, (D : ℚ) * w i = (a : ℚ) := by
    intro i
    by_cases hi : i ∈ w.support
    · obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun j => (w j).den) hi
      have hn : ((w i).den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos (w i)).ne'
      refine ⟨(k : ℤ) * (w i).num, ?_⟩
      change D = (w i).den * k at hk
      have hm : ((w i).den : ℚ) * w i = (w i).num := by
        calc
          ((w i).den : ℚ) * w i =
              ((w i).den : ℚ) * ((w i).num / (w i).den : ℚ) :=
            congrArg (fun a : ℚ => ((w i).den : ℚ) * a) (w i).num_div_den.symm
          _ = _ := by field_simp
      rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      calc
        _ = (k : ℚ) * (((w i).den : ℚ) * w i) := by ring
        _ = _ := by rw [hm]
    · refine ⟨0, ?_⟩
      have hz : w i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [hz]
  choose v hv using hv
  let z : I →₀ ℤ := Finsupp.onFinset w.support v (by
    intro i hi
    by_contra h
    have hz := Finsupp.notMem_support_iff.mp h
    have hzero : (v i : ℚ) = 0 := (hv i).symm.trans (by simp [hz])
    exact hi (by exact_mod_cast hzero))
  exact ⟨D,z,hD,fun i => by simpa [z] using hv i⟩

/-- A genuine finite integer-weighted packet of actual singular simplices,
with rational realization still closed and the exact rescaled detector read. -/
theorem actual_integral_weight_detector (X : TopCat) (n : ℕ)
    [FiniteDimensional ℚ (singularCohomologyOf X n)]
    (q : singularCohomologyOf X n →ₗ[ℚ] ℚ) :
    ∃ (D : ℕ) (v : Simplex X n →₀ ℤ) (z : cycles X n),
      0 < D ∧
      (∀ σ, (chainCoefficients X n z.val σ) = (v σ : ℚ)) ∧
      (∀ φ : cocycles X n, φ.val.hom z =
        (D : ℚ) * q (classOfCocycle X n φ)) := by
  obtain ⟨u,hu⟩ := actual_singular_detector X n q
  obtain ⟨D,v,hD,hv⟩ := clear_finite_denominators (chainCoefficients X n u.val)
  refine ⟨D,v,(D : ℚ) • u,hD, ?_, ?_⟩
  · intro σ
    change chainCoefficients X n ((D : ℚ) • u.val) σ = _
    rw [map_smul]
    exact hv σ
  · intro φ
    change φ.val.hom ((D : ℚ) • u.val) = _
    rw [map_smul, ← hu φ, smul_eq_mul]

#print axioms chainCoefficients
#print axioms coeff_generator
#print axioms realize_sum
#print axioms clear_finite_denominators
#print axioms actual_integral_weight_detector
end GSTNativeSingularChainPacket
