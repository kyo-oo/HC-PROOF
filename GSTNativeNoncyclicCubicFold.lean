import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic
open MvPolynomial
open scoped BigOperators
noncomputable section
namespace GSTNativeNoncyclicCubicFold
attribute [local instance] Classical.decEq
variable {I K : Type*} [CommRing K]
abbrev Vars (I : Type*) := Bool ⊕ (I ⊕ I)
def w : Vars I := Sum.inl false
def z : Vars I := Sum.inl true
def xi (i:I) : Vars I := Sum.inr (Sum.inl i)
def yi (i:I) : Vars I := Sum.inr (Sum.inr i)
def ell (t:K) (i:I) : MvPolynomial (Vars I) K := C t*X w-X (xi i)-X (yi i)
def cubic [Fintype I] (t : K) : MvPolynomial (Vars I) K := X w^3-X z^3+∑ i,X (xi i)*X (yi i)*ell t i
noncomputable def replacement (t:K) (i:I) (v:Vars I) : MvPolynomial (Vars I) K := by
  classical
  exact if v=xi i then ell t i else X v
noncomputable def fold (t:K) (i:I) : MvPolynomial (Vars I) K →ₐ[K] MvPolynomial (Vars I) K := bind₁ (replacement t i)
@[simp] theorem fold_w (t:K) (i:I) : fold t i (X w) = X w := by simp [fold,replacement,w,xi]
@[simp] theorem fold_z (t:K) (i:I) : fold t i (X z) = X z := by simp [fold,replacement,z,xi]
@[simp] theorem fold_y (t:K) (i j:I) : fold t i (X (yi j)) = X (yi j) := by simp [fold,replacement,xi,yi]
theorem fold_x (t:K) (i j:I) : fold t i (X (xi j)) = if j=i then ell t j else X (xi j) := by
  classical
  by_cases h:j=i
  · subst j; simp [fold,replacement]
  · simp [fold,replacement,xi,h]
theorem fold_ell (t:K) (i j:I) : fold t i (ell t j) = if j=i then X (xi j) else ell t j := by
  classical
  by_cases h:j=i
  · subst j
    simp [ell,fold_x]
    ring
  · simp [ell,fold_x,h]
theorem fold_involutive (t:K) (i:I) : Function.Involutive (fold t i) := by
  classical
  have h : (fold t i).comp (fold t i) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro v
    change fold t i (fold t i (X v))=X v
    by_cases hv:v=xi i
    · subst v
      simp [fold_x,fold_ell]
    · have hv' : fold t i (X v)=X v := by simp [fold,replacement,hv]
      rw [hv',hv']
  intro p
  exact DFunLike.congr_fun h p

theorem fold_preserves_cubic [Fintype I] (t:K) (i:I) : fold t i (cubic t)=cubic t := by
  classical
  simp only [cubic,map_add,map_sub,map_pow,fold_w,fold_z,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  by_cases he:j=i
  · subst j; simp [fold_x,fold_ell]; ring
  · simp [fold_x,fold_ell,he]

theorem replacement_homogeneous (t : K) (i : I) (v : Vars I) : (replacement t i v).IsHomogeneous 1 := by
  classical
  by_cases hv:v=xi i
  · simp only [replacement,hv,if_pos]
    exact ((isHomogeneous_C_mul_X t w).sub (isHomogeneous_X K (xi i))).sub (isHomogeneous_X K (yi i))
  · simpa [replacement,hv] using isHomogeneous_X K v

theorem fold_homogeneous {n:ℕ} {p:MvPolynomial (Vars I) K} (hp:p.IsHomogeneous n) (t:K) (i:I) : (fold t i p).IsHomogeneous n := by
  have h:=hp.aeval (replacement t i) (replacement_homogeneous t i)
  simpa [aeval_eq_bind₁,fold,one_mul] using h
#print axioms fold_involutive
#print axioms fold_preserves_cubic
#print axioms fold_homogeneous
end GSTNativeNoncyclicCubicFold
