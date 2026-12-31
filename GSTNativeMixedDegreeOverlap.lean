import GSTNativeLinearAxisChart
import Mathlib.Tactic
noncomputable section
namespace GSTNativeMixedDegreeOverlap
set_option backward.isDefEq.respectTransparency false
open MvPolynomial HomogeneousLocalization GSTNativeLinearAxisChart
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ K : Type*} [CommRing K]
abbrev Overlap (a b : MvPolynomial σ K) := Away (grade (σ:=σ) (K:=K)) (a*b)
def leftMap (a b : MvPolynomial σ K) (N : ℕ) (hb : b.IsHomogeneous N) : Chart a →+* Overlap a b := awayMap _ hb rfl
def rightMap (a b : MvPolynomial σ K) (ha : a.IsHomogeneous 1) : Chart b →+* Overlap a b := awayMap _ ha (mul_comm _ _)
def degreeRatio (b : MvPolynomial σ K) (N : ℕ) (hb : b.IsHomogeneous N) (g : MvPolynomial σ K) (hg : g.IsHomogeneous N) : Chart b := Away.mk _ hb 1 g (by simpa using hg)
def unitForward (a b : MvPolynomial σ K) (N : ℕ) (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous N) : Overlap a b := leftMap a b N hb (frac a ha N b hb)
def unitBackward (a b : MvPolynomial σ K) (N : ℕ) (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous N) : Overlap a b := rightMap a b ha (degreeRatio b N hb (a^N) (by simpa using ha.pow N))
theorem unit_mul_inv (a b : MvPolynomial σ K) (N : ℕ) (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous N) : unitForward a b N ha hb * unitBackward a b N ha hb = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [unitForward,unitBackward,leftMap,rightMap,degreeRatio,frac,grade]
  rw [awayMap_mk,awayMap_mk]
  simp only [Away.val_mk,val_mul,val_one,Localization.mk_mul,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul,SubmonoidClass.coe_pow,Subtype.coe_mk,pow_one]
  simp only [mul_pow]
  ring
theorem transition (a b : MvPolynomial σ K) (N : ℕ) (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous N) (g : MvPolynomial σ K) (hg : g.IsHomogeneous N) : leftMap a b N hb (frac a ha N g hg) = unitForward a b N ha hb * rightMap a b ha (degreeRatio b N hb g hg) := by
  apply HomogeneousLocalization.val_injective
  simp only [unitForward,leftMap,rightMap,degreeRatio,frac,grade]
  rw [awayMap_mk,awayMap_mk,awayMap_mk]
  simp only [Away.val_mk,val_mul,val_pow,Localization.mk_mul,Localization.mk_pow,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul,SubmonoidClass.coe_pow,Subtype.coe_mk,pow_one]
  simp only [mul_pow]
  ring
section Transport
variable {R I : Type*} [CommRing R]
theorem spans_equal_of_inverse (u v : R) (huv : u*v=1) (f g : I → R) (h : ∀ i, f i = u*g i) : Ideal.span (Set.range f) = Ideal.span (Set.range g) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    rw [h i]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
  · rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    have hh : g i = v*f i := by rw [h i,← mul_assoc,mul_comm v u,huv,one_mul]
    rw [hh]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
theorem mapped_overlap_ideal_eq (a b : MvPolynomial σ K) (N : ℕ) (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous N) (g : I → MvPolynomial σ K) (hg : ∀ i,(g i).IsHomogeneous N) (ρ : Overlap a b →+* R) :
    Ideal.span (Set.range (fun i => ρ (leftMap a b N hb (frac a ha N (g i) (hg i))))) = Ideal.span (Set.range (fun i => ρ (rightMap a b ha (degreeRatio b N hb (g i) (hg i))))) := by
  apply spans_equal_of_inverse (ρ (unitForward a b N ha hb)) (ρ (unitBackward a b N ha hb))
  · rw [← map_mul,unit_mul_inv,map_one]
  · intro i
    rw [transition,map_mul]
end Transport
#print axioms mapped_overlap_ideal_eq
#print axioms unit_mul_inv
#print axioms transition
end GSTNativeMixedDegreeOverlap
