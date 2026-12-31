import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic
noncomputable section
namespace GSTNativeBinaryProjection
open MvPolynomial
open scoped BigOperators
variable {K I J : Type*} [Field K] [Fintype I]
def coordinates (a : Option K) : Bool → K := match a with
| none => fun b => if b then 1 else 0
| some x => fun b => if b then x else 1
def factor (a : Option K) : MvPolynomial Bool K := match a with
| none => X false
| some x => X true - C x * X false
theorem factor_homogeneous (a : Option K) : (factor a).IsHomogeneous 1 := by
  cases a with
  | none => exact isHomogeneous_X K _
  | some x => exact (isHomogeneous_X K _).sub (isHomogeneous_C_mul_X x false)
theorem factor_contact (a b : Option K) : eval (coordinates b) (factor a) = 0 ↔ a=b := by
  cases a <;> cases b <;> simp [factor,coordinates,sub_eq_zero,eq_comm]
theorem factor_ne_zero (a : Option K) : factor a ≠ 0 := by
  intro h
  cases a with
  | none => have hh := congrArg (eval (coordinates (some (0:K)))) h; simp [factor,coordinates] at hh
  | some x => have hh := congrArg (eval (coordinates none)) h; simp [factor,coordinates] at hh
def binary (a : I → Option K) : MvPolynomial Bool K := ∏ i,factor (a i)
theorem binary_homogeneous (a : I→Option K) : (binary a).IsHomogeneous (Fintype.card I) := by
  unfold binary
  simpa using (IsHomogeneous.prod Finset.univ (fun i=>factor (a i)) (fun _ : I=>1) (fun i _=>factor_homogeneous (a i)))
theorem binary_ne_zero (a : I→Option K) : binary a ≠ 0 := by
  unfold binary
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>factor_ne_zero (a i))
theorem binary_contact (a : I→Option K) (b : Option K) : eval (coordinates b) (binary a)=0 ↔ ∃ i,a i=b := by
  unfold binary
  rw [eval_prod,Finset.prod_eq_zero_iff]
  simp [factor_contact]
theorem linear_plane_branches (a : I→Option K) (roots : J→Option K) (hr : Function.Injective roots) :
    (∀ j,eval (coordinates (roots j)) (binary a)=0) ↔ ∃ f : J→I, Function.Injective f ∧ ∀ j,a (f j)=roots j := by
  constructor
  · intro h
    choose f hf using fun j => (binary_contact a (roots j)).mp (h j)
    refine ⟨f,?_,hf⟩
    intro j k hfg
    apply hr
    rw [←hf j,←hf k,hfg]
  · rintro ⟨f,_,hf⟩ j
    exact (binary_contact a (roots j)).mpr ⟨f j,hf j⟩
def pairDet (a b : Option K) : K :=
  coordinates a true * coordinates b false - coordinates a false * coordinates b true
theorem pairDet_zero (a b : Option K) : pairDet a b = 0 ↔ a=b := by
  cases a <;> cases b <;> simp [pairDet,coordinates,sub_eq_zero,eq_comm]
def collisionProduct [DecidableEq I] (a : I→Option K) : K :=
  ∏ ij ∈ Finset.univ.filter (fun ij : I×I => ij.1 ≠ ij.2), pairDet (a ij.1) (a ij.2)
theorem collisionProduct_ne_zero_iff [DecidableEq I] (a : I→Option K) :
    collisionProduct a ≠ 0 ↔ Function.Injective a := by
  unfold collisionProduct
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h i j hij
    by_contra hn
    exact h (i,j) (by simp [hn]) ((pairDet_zero _ _).mpr hij)
  · intro h ij hij he
    exact (Finset.mem_filter.mp hij).2 (h ((pairDet_zero _ _).mp he))
#print axioms binary_homogeneous
#print axioms binary_ne_zero
#print axioms binary_contact
#print axioms linear_plane_branches
#print axioms pairDet_zero
#print axioms collisionProduct_ne_zero_iff
end GSTNativeBinaryProjection
