import GSTNativeFiniteRootNavigation
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic
open scoped BigOperators
noncomputable section
namespace GSTNativePrimitiveNavigation
open Polynomial GSTNativeFiniteRootNavigation
variable {F A E:Type*} [Field F] [CommRing A] [Algebra F A] [Field E] [CharZero E] [Algebra F E]

/-- Exact polynomial separating two genuinely different embeddings of
actual finite-algebra generator rows. -/
def sepPoly {m:ℕ} (g:Fin m→A) (s t:A→ₐ[F]E) : E[X] :=
  ∑ k:Fin m, Polynomial.monomial k.val (s (g k)-t (g k))

theorem sepPoly_ne {m:ℕ} (g:Fin m→A) (s t:A→ₐ[F]E)
    (h:∃ k,s (g k)≠t (g k)) : sepPoly g s t≠0 := by
  classical
  obtain ⟨k,hk⟩:=h
  intro hz
  have hh:=congrArg (fun p:E[X]=>p.coeff k.val) hz
  apply hk
  apply sub_eq_zero.mp
  simpa [sepPoly,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Fin.val_inj,Finset.sum_ite_eq'] using hh

theorem sepPoly_eval {m:ℕ} (g:Fin m→A) (s t:A→ₐ[F]E) (n:ℕ) :
    (sepPoly g s t).eval (n:E)=
    s (∑ k:Fin m,(n:F)^k.val • g k)-t (∑ k:Fin m,(n:F)^k.val • g k) := by
  simp [sepPoly,Polynomial.eval_finsetSum,Polynomial.eval_monomial,Finset.sum_sub_distrib,Algebra.smul_def,mul_comm]

theorem deterministic_embeddings {r m:ℕ} (g:Fin m→A) (s:Fin r→A→ₐ[F]E)
    (hsep:∀ i j,i≠j→∃ k,s i (g k)≠s j (g k)) :
    ∃ n:ℕ, Function.Injective (fun i=>s i (∑ k:Fin m,(n:F)^k.val • g k)) := by
  classical
  let I := {p:Fin r×Fin r // p.1≠p.2}
  let P (p:I) := sepPoly g (s p.val.1) (s p.val.2)
  have hp:∀ p,P p≠0 := fun p => sepPoly_ne g _ _ (hsep _ _ p.property)
  obtain ⟨n,_,hn⟩:=finite_root_navigation P hp
  refine ⟨n,?_⟩
  intro i j he
  by_contra hne
  apply hn ⟨(i,j),hne⟩
  change (sepPoly g (s i) (s j)).eval (n:E)=0
  rw [sepPoly_eval]
  exact sub_eq_zero.mpr he

#print axioms sepPoly_ne
#print axioms sepPoly_eval
#print axioms deterministic_embeddings
end GSTNativePrimitiveNavigation
