import GSTSJointSearch

/-! Exact-length pulse search. Shift the origin to one bank entry,
then spend each unused position on that entry. -/
noncomputable section
namespace GSTPermanentDivision.S.Global
variable {G : Type*} [AddCommGroup G] [Module ℚ G]

theorem shift_sum (w : List G) (a : G) :
    (w.map (fun x => x+a)).sum = w.sum + (w.length : ℚ) • a := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_add,
      Nat.cast_one,add_smul,one_smul]
    ac_rfl

theorem exact_grid {n : ℕ} {f : G → ℚ} (b : bound n f)
    (scale : ∀ (c : ℚ) x, f (c • x) = c^n * f x) (S : Set G)
    (hit : ∃ x ∈ Submodule.span ℚ S, f x ≠ 0) :
    ∃ w : List G, w.length = n ∧ (∀ v ∈ w, v ∈ S) ∧ f w.sum ≠ 0 := by
  classical
  obtain ⟨x,hx,hf⟩ := hit
  by_cases hn : n = 0
  · subst n
    rw [bound] at b
    exact ⟨[],rfl,by simp,fun h => hf ((b _ _).trans h)⟩
  have f0 : f 0 = 0 := by simpa [zero_pow hn] using scale 0 0
  have short : ∃ w : List G, w.length ≤ n ∧ (∀ v ∈ w, v ∈ S) ∧ f w.sum ≠ 0 := by
    by_contra no
    apply hf
    apply grid b S _ x hx
    intro w hw good
    by_contra h
    exact no ⟨w,hw,good,h⟩
  obtain ⟨w,_,good,live⟩ := short
  have hw : w.length ≠ 0 := by
    intro h
    rw [List.length_eq_zero_iff.mp h,List.sum_nil] at live
    exact live f0
  obtain ⟨a,ha⟩ : ∃ a, a ∈ S := by
    cases w with
    | nil => exact False.elim (hw rfl)
    | cons a w => exact ⟨a,good a (by simp)⟩
  let D := {y : G | y+a ∈ S}
  let P := Submodule.span ℚ D
  have own (v : List G) (ok : ∀ u ∈ v, u ∈ S) : v.sum - (v.length:ℚ) • a ∈ P := by
    induction v with
    | nil => simp
    | cons y v ih =>
      have h : y-a ∈ P := Submodule.subset_span
        (show y-a+a ∈ S by rw [sub_add_cancel]; exact ok y (by simp))
      have e := ih (fun u hu => ok u (List.mem_cons_of_mem _ hu))
      simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
      rw [add_comm ((v.length:ℚ) • a) a,add_sub_add_comm]
      exact P.add_mem h e
  let c : ℚ := (n:ℚ) / (w.length:ℚ)
  have wc : (w.length:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hw
  have nc : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have cn : c ≠ 0 := div_ne_zero nc wc
  have e : c * (w.length:ℚ) = n := div_mul_cancel₀ _ wc
  have pay : c • w.sum - (n:ℚ) • a ∈ P := by
    have h := P.smul_mem c (own w good)
    rwa [smul_sub,smul_smul,e] at h
  by_contra no
  have small (v : List G) (hv : v.length ≤ n) (ok : ∀ y ∈ v, y ∈ D) :
      f (v.sum + (n:ℚ) • a) = 0 := by
    let u := v.map (fun y => y+a) ++ List.replicate (n-v.length) a
    have len : u.length = n := by simp [u,Nat.add_sub_of_le hv]
    have all : ∀ y ∈ u, y ∈ S := by
      intro y hy
      rcases List.mem_append.mp hy with h | h
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
        exact ok z hz
      · exact (List.mem_replicate.mp h).2.symm ▸ ha
    have eq : u.sum = v.sum + (n:ℚ) • a := by
      unfold u
      rw [List.sum_append,shift_sum,List.sum_replicate,← Nat.cast_smul_eq_nsmul ℚ,
        add_assoc,← add_smul,← Nat.cast_add,Nat.add_sub_of_le hv]
    by_contra h
    exact no ⟨u,len,all,by rwa [eq]⟩
  have h := grid (shifted b ((n:ℚ) • a)) D small _ pay
  rw [sub_add_cancel,scale] at h
  exact (mul_ne_zero (pow_ne_zero _ cn) live) h

variable {H Z : Type*} [AddCommGroup H] [Module ℚ H] [AddCommGroup Z] [Module ℚ Z]
  {r : ℕ} (F : Z →ₗ[ℚ] H) (read : Fin r → H →ₗ[ℚ] ℚ)

theorem scale_columns (x y : Fin r → H) (d : Fin r → ℕ) (c : ℚ)
    (e : ∀ j, y j = c^(d j) • x j) :
    (Matrix.of fun i j => read i (y j)).det =
      c^(∑ j, d j) * (Matrix.of fun i j => read i (x j)).det := by
  have powers (s : Finset (Fin r)) : ∏ i ∈ s, c^(d i) = c^(∑ i ∈ s, d i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h ih => rw [Finset.prod_insert h,Finset.sum_insert h,ih,pow_add]
  rw [Matrix.det_apply',Matrix.det_apply',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply,e,map_smul,smul_eq_mul,Finset.prod_mul_distrib,powers]
  ac_rfl

theorem homogeneous_seed (A : H →ₗ[ℚ] H) (c : ℚ) (z : Z) :
    receipt (F (c • z)) read A = c^r * receipt (F z) read A := by
  have tick (n : ℕ) : A^[n] (F (c • z)) = c^(1:ℕ) • A^[n] (F z) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,map_smul]
  have h := scale_columns read (fun j => A^[j.val] (F z))
    (fun j => A^[j.val] (F (c • z))) (fun _ => 1) c (fun j => tick j.val)
  rw [show (∑ _ : Fin r, (1:ℕ)) = r from by simp] at h
  exact h

theorem homogeneous_word (z : H) (c : ℚ) (A : H →ₗ[ℚ] H) :
    receipt z read (c • A) = c^(∑ j : Fin r, j.val) * receipt z read A := by
  have tick (n : ℕ) : (c • A)^[n] z = c^n • A^[n] z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
        LinearMap.smul_apply,map_smul,smul_smul,pow_succ']
  exact scale_columns read (fun j => A^[j.val] z) (fun j => (c • A)^[j.val] z)
    (fun j => j.val) c (fun j => tick j.val)

theorem exact_joint (D : Set Z) (S : Set (H →ₗ[ℚ] H)) :
    (∃ z ∈ Submodule.span ℚ D, ∃ A ∈ Submodule.span ℚ S, receipt (F z) read A ≠ 0) ↔
    ∃ (v : List Z) (w : List (H →ₗ[ℚ] H)),
      v.length = r ∧ (∀ a ∈ v, a ∈ D) ∧
      w.length = ∑ j : Fin r, j.val ∧ (∀ B ∈ w, B ∈ S) ∧
      receipt (F v.sum) read w.sum ≠ 0 := by
  constructor
  · rintro ⟨z,hz,A,hA,h⟩
    obtain ⟨v,hv,good,ok⟩ := exact_grid (seed_bound F read A)
      (homogeneous_seed F read A) D ⟨z,hz,h⟩
    obtain ⟨w,hw,letters,test⟩ := exact_grid (receipt_bound (F v.sum) read)
      (homogeneous_word read (F v.sum)) S ⟨A,hA,ok⟩
    exact ⟨v,w,hv,good,hw,letters,test⟩
  · rintro ⟨v,w,hv,good,hw,letters,test⟩
    exact (joint_test F read D S).mpr ⟨v,w,hv.le,good,hw.le,letters,test⟩

#print axioms exact_joint

#print axioms exact_grid
end GSTPermanentDivision.S.Global
end
