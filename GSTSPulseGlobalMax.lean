import GSTSPulseWord
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! DOT's finite global test, using repeated pulse differences.
The search tests sums with repetitions and unit positive weights. -/

noncomputable section
namespace GSTPermanentDivision.S.Global
variable {G H K L : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] [AddCommGroup L]

def wave (f : G → H) (a : G) (x : G) := f (x+a) - f x

def bound : ℕ → (G → H) → Prop
  | 0, f => ∀ x y, f x = f y
  | n+1, f => ∀ a, bound n (wave f a)

theorem constant (n : ℕ) (v : H) : bound n (fun _ : G => v) := by
  induction n generalizing v with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [bound]
    intro a
    exact ih (v-v)

theorem plus {n : ℕ} {f g : G → H} (a : bound n f) (b : bound n g) :
    bound n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero =>
    rw [bound] at *
    intro x y
    rw [a x y,b x y]
  | succ n ih =>
    rw [bound] at *
    intro v
    have h := ih (a v) (b v)
    change bound n (fun x => f (x+v) + g (x+v) - (f x + g x))
    simp only [add_sub_add_comm]
    exact h

variable [Module ℚ G] [Module ℚ H] [Module ℚ K] [Module ℚ L]

theorem grid {n : ℕ} {f : G → ℚ} (b : bound n f) (S : Set G)
    (test : ∀ w : List G, w.length ≤ n → (∀ v ∈ w, v ∈ S) → f w.sum = 0) :
    ∀ x ∈ Submodule.span ℚ S, f x = 0 := by
  have zero : f 0 = 0 := test [] (by simp) (by simp)
  induction n generalizing f with
  | zero =>
    rw [bound] at b
    exact fun x _ => (b x 0).trans zero
  | succ n ih =>
    rw [bound] at b
    let P := Submodule.span ℚ S
    have atom (v : G) (hv : v ∈ S) : ∀ x ∈ P, wave f v x = 0 := by
      have small (w : List G) (hw : w.length ≤ n) (good : ∀ v ∈ w, v ∈ S) :
          wave f v w.sum = 0 := by
        unfold wave
        rw [add_comm]
        have e := test (v::w) (by simp [hw]) (by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | h
          · exact hv
          · exact good u h)
        rw [List.sum_cons] at e
        rw [e,test w (by omega) good,sub_zero]
      exact ih (b v) small (small [] (by simp) (by simp))
    have add (x y : G) (hx : x ∈ P) (hy : y ∈ P) : f (x+y) = f x + f y := by
      have wt (w : List G) (hw : w.length ≤ n) (good : ∀ v ∈ w, v ∈ S) :
          wave f y w.sum - f y = 0 := by
        have keep (z : G) (hz : z ∈ P) : f (w.sum + z) = f z := by
          clear hw
          induction w with
          | nil => simp
          | cons a w rec =>
            have ha := good a (by simp)
            have htail : ∀ v ∈ w, v ∈ S := fun v h => good v (List.mem_cons_of_mem _ h)
            have mem : w.sum ∈ P := P.list_sum_mem (fun v h => Submodule.subset_span (htail v h))
            rw [List.sum_cons,add_assoc,add_comm a]
            exact (sub_eq_zero.mp (atom a ha _ (P.add_mem mem hz))).trans (rec htail)
        have k := keep 0 P.zero_mem
        rw [add_zero,zero] at k
        rw [wave,keep y hy,k,sub_zero,sub_self]
      have small : bound n (fun z => wave f y z - f y) := by
        simp only [sub_eq_add_neg]
        exact plus (b y) (constant n _)
      have h := ih small wt (wt [] (by simp) (by simp)) x hx
      exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h)
    let F : P →+ ℚ :=
      { toFun := fun x => f x
        map_zero' := zero
        map_add' := fun x y => add _ _ x.2 y.2 }
    intro x hx
    induction hx using Submodule.span_induction with
    | mem v hv =>
      have e := atom v hv 0 P.zero_mem
      simpa [wave,zero] using e
    | zero => exact zero
    | add x y hx hy ax ay => rw [add x y hx hy,ax,ay,add_zero]
    | smul q v hv av =>
      change F (q • (⟨v,hv⟩ : P)) = 0
      rw [map_rat_smul]
      exact (congrArg (fun z : ℚ => q • z) av).trans (smul_zero q)

omit [Module ℚ G] in
theorem mapped {n : ℕ} {f : G → H} (b : bound n f) (T : H →ₗ[ℚ] K) :
    bound n (fun x => T (f x)) := by
  induction n generalizing f with
  | zero =>
    rw [bound] at *
    intro x y
    rw [b x y]
  | succ n ih =>
    rw [bound] at *
    intro v
    have h := ih (b v)
    change bound n (fun x => T (f (x+v)) - T (f x))
    simpa only [wave,map_sub] using h

omit [Module ℚ G] [Module ℚ H] in
theorem shifted {n : ℕ} {f : G → H} (b : bound n f) (v : G) :
    bound n (fun x => f (x+v)) := by
  induction n generalizing f with
  | zero =>
    rw [bound] at *
    exact fun _ _ => b _ _
  | succ n ih =>
    rw [bound] at *
    intro a
    have h := ih (b a)
    have e : wave (fun x => f (x+v)) a = fun x => wave f a (x+v) := by
      funext x
      simp only [wave,add_right_comm x a v]
    rw [e]
    exact h

theorem paired (T : H →ₗ[ℚ] K →ₗ[ℚ] L)
    {n m : ℕ} {f : G → H} {g : G → K} (a : bound n f) (b : bound m g) :
    bound (n+m) (fun x => T (f x) (g x)) := by
  induction n generalizing m f g with
  | zero =>
    rw [bound] at a
    rw [Nat.zero_add,show f = fun _ => f 0 from funext (fun x => a x 0)]
    exact mapped b (T (f 0))
  | succ n ih =>
    induction m generalizing g with
    | zero =>
      rw [bound] at b
      rw [show g = fun _ => g 0 from funext (fun x => b x 0)]
      exact mapped a (T.flip (g 0))
    | succ m rec =>
      rw [Nat.add_succ,bound]
      intro v
      have e : wave (fun x => T (f x) (g x)) v =
          fun x => T (wave f v x) (g (x+v)) + T (f x) (wave g v x) := by
        funext x
        simp only [wave,map_sub,LinearMap.sub_apply,sub_add_sub_cancel]
      rw [e]
      have c := ih (show bound n (wave f v) from a v) (shifted b v)
      rw [Nat.add_succ,← Nat.succ_add] at c
      exact plus c (rec (show bound m (wave g v) from b v))

theorem ticks (z : H) (i : ℕ) :
    bound i (fun A : H →ₗ[ℚ] H => A^[i] z) := by
  induction i with
  | zero => exact constant 0 z
  | succ i ih =>
    have a : bound 1 (fun A : H →ₗ[ℚ] H => A) := by
      rw [bound]
      intro v
      rw [bound]
      intro x y
      simp [wave]
    simp only [Function.iterate_succ_apply']
    exact paired (LinearMap.applyₗ (R := ℚ) (M := H) (M₂ := H)) ih a

theorem product {I : Type*} (s : Finset I) (d : I → ℕ) (f : I → G → ℚ)
    (a : ∀ i, bound (d i) (f i)) :
    bound (∑ i ∈ s, d i) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.prod_empty]
    exact constant _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact paired (LinearMap.lsmul ℚ ℚ) (a i) ih

omit [Module ℚ G] in
theorem total {I : Type*} (s : Finset I) (n : ℕ) (f : I → G → ℚ)
    (a : ∀ i, bound n (f i)) :
    bound n (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact constant _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact plus (a i) ih

variable {r : ℕ} (z : H) (read : Fin r → H →ₗ[ℚ] ℚ)

def receipt (A : H →ₗ[ℚ] H) :=
  (Matrix.of fun i j : Fin r => read i (A^[j.val] z)).det

theorem receipt_bound :
    bound (∑ j : Fin r, j.val) (receipt z read) := by
  unfold receipt
  simp only [Matrix.det_apply',Matrix.of_apply]
  refine total Finset.univ _ (fun σ : Equiv.Perm (Fin r) => fun A : H →ₗ[ℚ] H =>
    ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i : Fin r, read (σ i) (A^[i.val] z)) ?_
  intro σ
  have h := product Finset.univ (fun j : Fin r => j.val)
    (fun j (A : H →ₗ[ℚ] H) => read (σ j) (A^[j.val] z))
    (fun j => mapped (ticks z j.val) (read (σ j)))
  exact mapped h (LinearMap.lsmul ℚ ℚ ((Equiv.Perm.sign σ : ℤ) : ℚ))

theorem global_test (S : Set (H →ₗ[ℚ] H)) :
    (∃ A ∈ Submodule.span ℚ S, receipt z read A ≠ 0) ↔
    ∃ w : List (H →ₗ[ℚ] H), w.length ≤ ∑ j : Fin r, j.val ∧
      (∀ B ∈ w, B ∈ S) ∧ receipt z read w.sum ≠ 0 := by
  classical
  constructor
  · rintro ⟨A,hA,live⟩
    by_contra dead
    apply live
    apply grid (receipt_bound z read) S _ A hA
    intro w hw good
    by_contra ok
    exact dead ⟨w,hw,good,ok⟩
  · rintro ⟨w,_,good,ok⟩
    exact ⟨w.sum,(Submodule.span ℚ S).list_sum_mem
      (fun v hv => Submodule.subset_span (good v hv)),ok⟩

#print axioms global_test

#print axioms grid
end GSTPermanentDivision.S.Global
end
