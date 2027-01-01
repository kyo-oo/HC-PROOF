import Mathlib.Tactic
namespace GSTNativeBlowupGradeSplit
open scoped BigOperators
variable {A V S R E L M : Type*}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup R] [Module ℚ R]
  [AddCommGroup E] [Module ℚ E] [AddCommGroup L] [Module ℚ L]
  [AddCommGroup M] [Module ℚ M]
theorem relative_extension
    (ry : A →ₗ[ℚ] S) (rx : V →ₗ[ℚ] R) (p : S →ₗ[ℚ] R)
    (dy : S →ₗ[ℚ] L) (dx : R →ₗ[ℚ] M) (cmp : L →ₗ[ℚ] M)
    (hi : Function.Injective cmp) (hc : ∀ s, cmp (dy s) = dx (p s))
    (hclose : ∀ v, dx (rx v) = 0)
    (hex : ∀ s, dy s = 0 → ∃ a, ry a = s)
    (v : V) (s : S) (hr : rx v = p s) : ∃ a, ry a = s := by
  apply hex
  apply hi
  rw [hc, ← hr, hclose, map_zero]
theorem split_exists
    (f : A →ₗ[ℚ] V) (ry : A →ₗ[ℚ] S) (rx : V →ₗ[ℚ] R)
    (p : S →ₗ[ℚ] R) (i : E →ₗ[ℚ] R) (ex : E →ₗ[ℚ] V)
    (hf : ∀ a, rx (f a) = p (ry a)) (he : ∀ e, rx (ex e) = i e)
    (hcoeff : ∀ v, ∃ s e, rx v = p s + i e)
    (hbare : ∀ v, rx v = 0 → ∃ a, f a = v)
    (hext : ∀ v s, rx v = p s → ∃ a, ry a = s) (v : V) :
    ∃ a e, v = f a + ex e := by
  obtain ⟨s,e,hs⟩ := hcoeff v
  have hres : rx (v - ex e) = p s := by
    rw [map_sub, hs, he, add_sub_cancel_right]
  obtain ⟨a,ha⟩ := hext (v-ex e) s hres
  have hz : rx (v-ex e-f a) = 0 := by
    rw [map_sub,hres,hf,ha,sub_self]
  obtain ⟨b,hb⟩ := hbare _ hz
  refine ⟨a+b,e,?_⟩
  rw [map_add,hb]
  abel
theorem split_zero_unique
    (f : A →ₗ[ℚ] V) (ry : A →ₗ[ℚ] S) (rx : V →ₗ[ℚ] R)
    (p : S →ₗ[ℚ] R) (i : E →ₗ[ℚ] R) (ex : E →ₗ[ℚ] V)
    (hf : ∀ a, rx (f a) = p (ry a)) (he : ∀ e, rx (ex e) = i e)
    (hinj : Function.Injective f)
    (hsep : ∀ s e, p s + i e = 0 → e = 0)
    (a : A) (e : E) (h : f a + ex e = 0) : a=0 ∧ e=0 := by
  have hr := congrArg rx h
  rw [map_add,map_zero,hf,he] at hr
  have hzero := hsep _ _ hr
  have ha : f a=0 := by simpa [hzero] using h
  exact ⟨hinj (by simpa using ha),hzero⟩
theorem exceptional_read_exit (f : A →ₗ[ℚ] V) (ex : E →ₗ[ℚ] V)
    (q : V →ₗ[ℚ] ℚ) (hqf : ∀ a, q (f a) = 0)
    (a : A) (e : E) (v : V) (h : v=f a+ex e) (hq : q v ≠ 0) : q (ex e) ≠ 0 := by
  rwa [h,map_add,hqf,zero_add] at hq
section Triangular
variable {W : Type*} [AddCommGroup W]
theorem triangular_zero (n : ℕ) (T : Fin n → Fin n → W →+ W)
    (hd : ∀ i, T i i = AddMonoidHom.id W) (hl : ∀ i j, j < i → T i j = 0)
    (z : Fin n → W) (hz : ∀ i, (∑ j, T i j (z j))=0) : ∀ i, z i=0 := by
  classical
  have H (k : ℕ) : ∀ i : Fin n, n-i.val=k → z i=0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      have hrow : (∑ j, T i j (z j)) = z i := by
        rw [Finset.sum_eq_single i]
        · rw [hd]; rfl
        · intro j _ hji
          rcases lt_or_gt_of_ne hji with hj | hj
          · rw [hl i j hj]; rfl
          · have hjv : i.val < j.val := hj
            have hnk : n-j.val<k := by omega
            rw [ih (n-j.val) hnk j rfl,map_zero]
        · simp
      exact hrow.symm.trans (hz i)
  intro i
  exact H (n-i.val) i rfl
end Triangular
end GSTNativeBlowupGradeSplit
