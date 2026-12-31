import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic

/-! Native binary mask of genuine weighted branch pulses. Each axis uses
literal weights 1 or 2 with unimodular optional-two kernel. The tensor inverse ensures no branch signal is
lost to cancellation across the family of whole pulses. -/
namespace GSTNativeForcedTwoTensor
open scoped BigOperators
noncomputable section
variable {R : Type*} [CommRing R]

def pulseKernel (a b : Bool) : R := if a && b then 2 else 1
def inverseKernel (a b : Bool) : R := if a then (if b then 1 else -1) else (if b then -1 else 2)

def tensorRead (K : Bool → Bool → R) {n : ℕ}
    (c : (Fin n → Bool) → R) (s : Fin n → Bool) : R :=
  ∑ t : Fin n → Bool, (∏ i, K (s i) (t i)) * c t

theorem tensor_cons (K : Bool → Bool → R) {n : ℕ}
    (c : (Fin (n+1) → Bool) → R) (a : Bool) (s : Fin n → Bool) :
    tensorRead K c (Fin.cons a s) =
      K a false * tensorRead K (fun t => c (Fin.cons false t)) s +
      K a true * tensorRead K (fun t => c (Fin.cons true t)) s := by
  classical
  unfold tensorRead
  calc
    _ = ∑ z : Bool × (Fin n → Bool),
        K a z.1 * ((∏ i, K (s i) (z.2 i)) * c (Fin.cons z.1 z.2)) := by
      symm
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Bool))
      intro z
      rcases z with ⟨b,t⟩
      change K a b * ((∏ i, K (s i) (t i)) * c (Fin.cons b t)) =
        (∏ i : Fin (n+1), K ((Fin.cons a s : Fin (n+1) → Bool) i) ((Fin.cons b t : Fin (n+1) → Bool) i)) * c (Fin.cons b t)
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
      simp

theorem tensor_linear (K : Bool → Bool → R) {n : ℕ}
    (c d : (Fin n → Bool) → R) (a b : R) (s : Fin n → Bool) :
    tensorRead K (fun t => a*c t+b*d t) s =
      a*tensorRead K c s+b*tensorRead K d s := by
  classical
  unfold tensorRead
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem forced_two_tensor_inverse (n : ℕ) (c : (Fin n → Bool) → R)
    (b : Fin n → Bool) :
    tensorRead inverseKernel (tensorRead pulseKernel c) b = c b := by
  classical
  induction n with
  | zero =>
      simp [tensorRead]
      exact congrArg c (Subsingleton.elim _ _)
  | succ n ih =>
      obtain ⟨⟨a,s⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective b
      change tensorRead inverseKernel (tensorRead pulseKernel c) (Fin.cons a s) =
        c (Fin.cons a s)
      rw [tensor_cons]
      have h0 : (fun t => tensorRead pulseKernel c (Fin.cons false t)) =
          fun t => 1*tensorRead pulseKernel (fun u => c (Fin.cons false u)) t +
                    1*tensorRead pulseKernel (fun u => c (Fin.cons true u)) t := by
        funext t
        rw [tensor_cons]
        simp [pulseKernel]
      have h1 : (fun t => tensorRead pulseKernel c (Fin.cons true t)) =
          fun t => 1*tensorRead pulseKernel (fun u => c (Fin.cons false u)) t +
                    2*tensorRead pulseKernel (fun u => c (Fin.cons true u)) t := by
        funext t
        rw [tensor_cons]
        simp [pulseKernel]
      rw [h0,h1,tensor_linear,tensor_linear]
      simp only [ih]
      cases a <;> simp [inverseKernel,pow_succ] <;> ring

theorem forced_two_detects {n : ℕ} (c : (Fin n → Bool) → R)
    (b : Fin n → Bool) (hb : c b ≠ 0) :
    ∃ s, tensorRead pulseKernel c s ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  have hz : tensorRead inverseKernel (tensorRead pulseKernel c) b = 0 := by
    change (∑ t, (∏ i, inverseKernel (b i) (t i)) * tensorRead pulseKernel c t) = 0
    simp [h]
  rw [forced_two_tensor_inverse] at hz
  exact hb hz
end
end GSTNativeForcedTwoTensor
