import GSTOwnerWorldtraceSubgroupFusion
import GSTOwnerPrimitiveCollision
import Mathlib.Data.Nat.Totient

/-!
# GST cyclic cardinal spectral collision

An actual cyclic quotient tower of the grouped conic geometry supplies
the invariant defect counts b+(r-1)*P. Möbius inversion in the ordered
cardinal divisor lattice forces the exact rational spectrum. This
arithmetic checks the spectral count and a strictly weaker one-character
source budget; the invariant geometry is established separately.
-/
noncomputable section
open scoped BigOperators
namespace GSTOwnerCyclotomicCollision

/-- Rational cyclotomic dimension d has totient d slots. The
trivial character carries the unaffected base defect. -/
def spectrum (b P d : ℕ) : ℕ := if d=1 then b else d.totient * P

theorem spectrum_sum (b P d : ℕ) (hd : d≠0) :
    (∑ i ∈ d.divisors, spectrum b P i) = b+(d-1)*P := by
  have h1 := Nat.one_mem_divisors.mpr hd
  rw [← Finset.add_sum_erase _ _ h1]
  simp only [spectrum,if_true]
  have htail : (∑ i ∈ d.divisors.erase 1, if i=1 then b else i.totient*P) =
      (∑ i ∈ d.divisors.erase 1, i.totient)*P := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_neg (Finset.ne_of_mem_erase hi)]
  rw [htail]
  have ht := Nat.sum_totient d
  rw [← Finset.add_sum_erase _ _ h1,Nat.totient_one] at ht
  have he : (∑ i ∈ d.divisors.erase 1, i.totient) = d-1 := by
    omega
  rw [he]

/-- The invariant-count equation determines every spectral sector.
This is an all-orders divisor-lattice theorem, not an extrapolation
from finitely many root-of-unity samples. -/
theorem spectrum_unique (m b P : ℕ) (R : ℕ → ℕ)
    (h : ∀ d≠0, d∣m → (∑ i ∈ d.divisors,R i) = b+(d-1)*P) :
    ∀ d≠0, d∣m → R d = spectrum b P d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hdm
    have hs : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,hd⟩
    have hR := h d hd hdm
    have hS := spectrum_sum b P d hd
    rw [← Finset.add_sum_erase _ _ hs] at hR hS
    have hrest : (∑ i ∈ d.divisors.erase d,R i) =
        ∑ i ∈ d.divisors.erase d,spectrum b P i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hi)
      have hip := Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hd)
      exact ih i (lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdiv)
        (Finset.ne_of_mem_erase hi)) hip.ne' (hdiv.trans hdm)
    omega

theorem nontrivial_sector_rank (m b P : ℕ) (R : ℕ → ℕ)
    (h : ∀ d≠0, d∣m → (∑ i ∈ d.divisors,R i) = b+(d-1)*P)
    (d : ℕ) (hd : 1<d) (hdm : d∣m) : R d = d.totient*P := by
  rw [spectrum_unique m b P R h d (by omega) hdm,spectrum,if_neg (by omega)]

/-- A single nontrivial rational character sector with defect smaller
than its cyclotomic degree forces the whole primitive quotient to die. -/
theorem primitive_zero_of_small_sector (m b P : ℕ) (R : ℕ → ℕ)
    (h : ∀ d≠0, d∣m → (∑ i ∈ d.divisors,R i) = b+(d-1)*P)
    (d : ℕ) (hd : 1<d) (hdm : d∣m) (hsmall : R d < d.totient) : P=0 := by
  rw [nontrivial_sector_rank m b P R h d hd hdm] at hsmall
  by_contra hp
  have hb := Nat.mul_le_mul_left d.totient (Nat.one_le_iff_ne_zero.mpr hp)
  rw [Nat.mul_one] at hb
  omega

theorem primitive_complete_of_small_sector
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (L : Submodule ℚ V) (m b : ℕ) (R : ℕ → ℕ)
    (h : ∀ d≠0, d∣m → (∑ i ∈ d.divisors,R i) =
      b+(d-1)*Module.finrank ℚ (V ⧸ L))
    (d : ℕ) (hd : 1<d) (hdm : d∣m) (hsmall : R d < d.totient) : L=⊤ := by
  have hz := primitive_zero_of_small_sector m b (Module.finrank ℚ (V ⧸ L)) R h d hd hdm hsmall
  have : Subsingleton (V ⧸ L) := Module.finrank_zero_iff.mp hz
  apply top_unique
  intro x _
  exact (Submodule.Quotient.mk_eq_zero L).mp (Subsingleton.elim (L.mkQ x) 0)

/-- One combined spectral budget can discharge every indexed weight
simultaneously, without separate target-wise cardinal estimates. -/
theorem all_primitive_zero_of_total_sector {I : Type*} [Fintype I]
    (m : ℕ) (b P : I → ℕ) (R : I → ℕ → ℕ)
    (h : ∀ i d, d≠0 → d∣m →
      (∑ j ∈ d.divisors,R i j) = b i+(d-1)*P i)
    (d : ℕ) (hd : 1<d) (hdm : d∣m)
    (hsmall : (∑ i, R i d)<d.totient) : ∀ i, P i=0 := by
  classical
  intro i
  apply primitive_zero_of_small_sector m (b i) (P i) (R i) (h i) d hd hdm
  have hi : R i d ≤ ∑ j, R j d :=
    Finset.single_le_sum (f := fun j => R j d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hi.trans_lt hsmall

section Chart
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTOwnerNumericalStage2G GSTOwnerPrimitiveCollision

/-- The one-character geometric budget returns the exact original
source theorem recursively, with actual native raising cycles. -/
theorem chart_family_of_small_character
    {Y : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData Y)
    (hclass : ∀ p z, H.cycleClass p z ∈ Fiber H p)
    (up : ∀ p, Fiber H p →ₗ[ℚ] Fiber H (p+1))
    (upNative : ∀ p, codimensionCycles Y.X p →ₗ[ℚ] codimensionCycles Y.X (p+1))
    (hnat : ∀ p a, nativeClass H (p+1) (hclass (p+1)) (upNative p a) =
      up p (nativeClass H p (hclass p) a))
    (hzero : Function.Surjective (nativeClass H 0 (hclass 0)))
    (hfin : ∀ p, FiniteDimensional ℚ (Fiber H p))
    (m b d : ℕ → ℕ) (R : ℕ → ℕ → ℕ)
    (hcounts : ∀ p r, r≠0 → r∣m p →
      (∑ j ∈ r.divisors,R p j) = b p+(r-1)*
        Module.finrank ℚ
          ((Fiber H (p+1) ⧸ LinearMap.range (nativeClass H (p+1) (hclass (p+1)))) ⧸
            LinearMap.range
              ((LinearMap.range (nativeClass H (p+1) (hclass (p+1)))).mkQ.comp (up p))))
    (hd : ∀ p, 1<d p) (hdm : ∀ p, d p∣m p)
    (hsmall : ∀ p, R p (d p)<(d p).totient) :
    BigradedBettiHodgeStatement Y H := by
  have hs : ∀ p, Function.Surjective (nativeClass H p (hclass p)) := by
    apply graded_source_return (fun p => nativeClass H p (hclass p)) up upNative hnat hzero
    intro p
    let _ := hfin (p+1)
    apply native_sup_of_lower_defect_top
    exact primitive_complete_of_small_sector _ (m p) (b p) (R p)
      (hcounts p) (d p) (hd p) (hdm p) (hsmall p)
  intro p x hx
  obtain ⟨a,ha⟩ := hs p ⟨x,hx⟩
  exact ⟨a,congrArg Subtype.val ha⟩

end Chart

section Native
open GSTOwnerAffineQuotientWave
variable {G A X : Type*} [Group G] [Fintype G] [DecidableEq G]
  [AddCommGroup A] [Module ℚ A] [AddCommGroup X] [Module ℚ X]

/-- The complement of the actual finite group average is natural
under the original native class map. These signed waves can be
used on Chow spaces even when those have infinite dimension. -/
theorem signed_average_native (cl : A →ₗ[ℚ] X)
    (actA : G → A →ₗ[ℚ] A) (actX : G → X →ₗ[ℚ] X)
    (hnat : ∀ g a, cl (actA g a) = actX g (cl a)) (a : A) :
    cl (a-waveAverage actA a) = cl a-waveAverage actX (cl a) := by
  classical
  simp [waveAverage,LinearMap.sum_apply,map_sum,map_smul,hnat]

theorem anti_average_zero (act : G →* Module.End ℚ X) (x : X) :
    waveAverage act (x-waveAverage act x) = 0 := by
  rw [map_sub,waveAverage_idempotent,sub_self]

/-- Exact prime-order augmentation count from the genuine invariant
rank. The geometric chart supplies both ranks, not a presumed
surjectivity of the source map. -/
theorem augmentation_rank [FiniteDimensional ℚ X]
    (act : G →* Module.End ℚ X) (b P m : ℕ)
    (htotal : Module.finrank ℚ X = b+(m-1)*P)
    (hfixed : Module.finrank ℚ (LinearMap.range (waveAverage act)) = b) :
    Module.finrank ℚ (LinearMap.ker (waveAverage act)) = (m-1)*P := by
  have h := (waveAverage act).finrank_range_add_finrank_ker
  rw [htotal,hfixed] at h
  omega

end Native

#print axioms spectrum_sum
#print axioms spectrum_unique
#print axioms nontrivial_sector_rank
#print axioms primitive_zero_of_small_sector
#print axioms primitive_complete_of_small_sector
#print axioms all_primitive_zero_of_total_sector
#print axioms chart_family_of_small_character
#print axioms signed_average_native
#print axioms anti_average_zero
#print axioms augmentation_rank
end GSTOwnerCyclotomicCollision
