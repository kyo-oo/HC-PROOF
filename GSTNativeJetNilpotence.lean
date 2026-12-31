import GSTNativeFiniteJetQuotient
import GSTNativeResidueRootLift
import Mathlib.RingTheory.Ideal.Quotient.Operations
open scoped BigOperators
noncomputable section
namespace GSTNativeJetNilpotence
open GSTNativeFiniteJetQuotient MvPolynomial Polynomial GSTNativeRationalSelector
variable {σ K:Type*} [CommRing K]

theorem jet_mul (i j:ℕ) : (jetIdeal (σ:=σ) (K:=K) i)*(jetIdeal j)≤jetIdeal (i+j+1) := by
  classical
  apply Ideal.mul_le.mpr
  intro p hp q hq a ha
  change ∀ z:σ→₀ℕ, z.sum (fun _ n=>n)≤ i → p.coeff z=0 at hp
  change ∀ z:σ→₀ℕ, z.sum (fun _ n=>n)≤ j → q.coeff z=0 at hq
  change (p*q).coeff a=0
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro b hb
  have he : b.1+b.2=a := Finset.mem_antidiagonal.mp hb
  have hs : b.1.sum (fun _ n=>n)+b.2.sum (fun _ n=>n)=a.sum (fun _ n=>n) := by
    rw [←he,Finsupp.sum_add_index'] <;> simp
  by_cases h:b.1.sum (fun _ n=>n)≤ i
  · rw [hp _ h,zero_mul]
  · rw [hq _ (by omega),mul_zero]

theorem jet_power (D:ℕ) : (jetIdeal (σ:=σ) (K:=K) 0)^(D+1)≤jetIdeal D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih le_rfl).trans (by simpa using jet_mul (σ:=σ) (K:=K) D 0)

def residual (D:ℕ) : Ideal (MvPolynomial σ K ⧸ jetIdeal D) :=
  (jetIdeal 0).map (jetMap D)

theorem residual_nilpotent (D:ℕ) : (residual (σ:=σ) (K:=K) D)^(D+1)=⊥ := by
  unfold residual
  rw [←Ideal.map_pow]
  apply (Ideal.map_eq_bot_iff_le_ker _).mpr
  intro p hp
  exact RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (jet_power D hp))

/-- The owner's finite Newton law now applies on the actual total-degree
jet quotient. The residual simple-root inverse is a genuine scalar
receipt; no analytic continuation or unknown factor is assumed. -/
theorem simple_root_lift (D:ℕ) (P:Polynomial (MvPolynomial σ K))
    (x₀ v : MvPolynomial σ K ⧸ jetIdeal D)
    (hf:P.eval₂ (jetMap D) x₀ ∈ residual D)
    (hder:1-v*difference P.natDegree (fun j=>jetMap D (P.coeff j)) x₀ x₀ ∈ residual D) :
    ∃! y, y-x₀∈residual D ∧ P.eval₂ (jetMap D) y=0 := by
  have hv : value P.natDegree (fun j=>jetMap D (P.coeff j)) x₀∈residual D := by
    rwa [GSTNativeResidueRootLift.native_value_eq_eval]
  simpa only [GSTNativeResidueRootLift.native_value_eq_eval] using
    (nativeNewton_nilpotent_lift (residual D) P.natDegree
      (fun j=>jetMap D (P.coeff j)) x₀ v (D+1) (residual_nilpotent D) hv hder)

#print axioms jet_mul
#print axioms jet_power
#print axioms residual_nilpotent
#print axioms simple_root_lift
end GSTNativeJetNilpotence
