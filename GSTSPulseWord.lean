module
public import GSTSReverseFold

/-! S word construction. A request can be answered by any allowed word
whose next read leaves the old pulses. Reserve all past pulses, permit
feedback into that reserve and forbid jumps over the next pulse. -/

public noncomputable section
namespace GSTPermanentDivision.S
variable {H : Type*} [AddCommGroup H] [Module ℚ H]

def past (x : ℕ → H) (i : ℕ) : Submodule ℚ H :=
  Submodule.span ℚ {y | ∃ j ≤ i, x j = y}

def respects (x : ℕ → H) (m : ℕ) (A : H →ₗ[ℚ] H) : Prop :=
  ∀ i < m, ∃ q : ℚ, A (x i) - q • x (i+1) ∈ past x i

theorem reserve_scale {P : Submodule ℚ H} {q : ℚ} (hq : q ≠ 0)
    {v : H} (hv : q • v ∈ P) : v ∈ P := by
  simpa only [smul_smul,inv_mul_cancel₀ hq,one_smul] using P.smul_mem q⁻¹ hv

theorem keep_request (P : Submodule ℚ H) (v w : H)
    (live : v ∉ P ∨ w ∉ P) :
    ∃ b : ℕ, ∀ k : ℕ, b ≤ k → v + (k:ℚ) • w ∉ P := by
  by_cases bad : ∃ j : ℕ, v + (j:ℚ) • w ∈ P
  · obtain ⟨j,hj⟩ := bad
    refine ⟨j+1, ?_⟩
    intro k hk he
    have hne : (k:ℚ) - (j:ℚ) ≠ 0 :=
      sub_ne_zero.mpr (fun h => (show k ≠ j by omega) (Nat.cast_injective h))
    have hw : w ∈ P := by
      apply reserve_scale hne
      rw [sub_smul]
      simpa only [add_sub_add_left_eq_sub] using P.sub_mem he hj
    have hv : v ∈ P := by
      simpa only [add_sub_cancel_right] using P.sub_mem hj (P.smul_mem (j:ℚ) hw)
    exact live.elim (fun h => h hv) (fun h => h hw)
  · exact ⟨0,fun k _ h => bad ⟨k,h⟩⟩

theorem mix_requests (x : ℕ → H) (A B : H →ₗ[ℚ] H) (m : ℕ)
    (h : ∀ i < m, A (x i) ∉ past x i ∨ B (x i) ∉ past x i) :
    ∃ b : ℕ, ∀ k : ℕ, b ≤ k →
      ∀ i < m, (A + (k:ℚ) • B) (x i) ∉ past x i := by
  induction m with
  | zero => exact ⟨0,fun _ _ _ hi => by omega⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨b,hb⟩ := keep_request _ _ _ (h m (by omega))
    refine ⟨max a b,?_⟩
    intro k hk i hi
    by_cases e : i = m
    · subst i
      exact hb k (by omega)
    exact ha k (by omega) i (by omega)

theorem respects.combine {x : ℕ → H} {m : ℕ} {A B : H →ₗ[ℚ] H}
    (h : respects x m A) (g : respects x m B) (k : ℚ) :
    respects x m (A + k • B) := by
  intro i hi
  obtain ⟨q,hq⟩ := h i hi
  obtain ⟨r,hr⟩ := g i hi
  refine ⟨q+k*r,?_⟩
  have e := (past x i).add_mem hq ((past x i).smul_mem k hr)
  rw [LinearMap.add_apply,LinearMap.smul_apply,add_smul,mul_smul]
  rw [smul_sub,sub_add_sub_comm] at e
  exact e

/-- Either one specific link is inaccessible to every permitted word
respecting the pulse order, or a single word reaches every link. -/
theorem one_word (x : ℕ → H) (m : ℕ) (R : (H →ₗ[ℚ] H) → Prop)
    (empty : R 0)
    (join : ∀ A B, R A → R B → ∀ q : ℚ, R (A + q • B)) :
    (∃ i < m, ∀ A, R A → respects x m A → A (x i) ∈ past x i) ∨
    ∃ A, R A ∧ respects x m A ∧ ∀ i < m, A (x i) ∉ past x i := by
  classical
  by_cases stop : ∃ i < m, ∀ A, R A → respects x m A → A (x i) ∈ past x i
  · exact Or.inl stop
  right
  have run (l : ℕ) (hl : l ≤ m) :
      ∃ A, R A ∧ respects x m A ∧ ∀ i < l, A (x i) ∉ past x i := by
    induction l with
    | zero =>
      refine ⟨0,empty,?_,fun _ hi => by omega⟩
      intro i _
      exact ⟨0,by simp⟩
    | succ l ih =>
      obtain ⟨A,ha,ra,la⟩ := ih (by omega)
      have req : ∃ B, R B ∧ respects x m B ∧ B (x l) ∉ past x l := by
        by_contra no
        apply stop
        refine ⟨l,hl,?_⟩
        intro B hb rb
        by_contra live
        exact no ⟨B,hb,rb,live⟩
      obtain ⟨B,hb,rb,lb⟩ := req
      have live : ∀ i < l+1, A (x i) ∉ past x i ∨ B (x i) ∉ past x i := by
        intro i hi
        by_cases e : i = l
        · exact Or.inr (e.symm ▸ lb)
        exact Or.inl (la i (by omega))
      obtain ⟨k,hk⟩ := mix_requests x A B _ live
      exact ⟨_,join A B ha hb k,ra.combine rb k,hk k le_rfl⟩
  exact run m le_rfl

theorem advance {x : ℕ → H} {m : ℕ} {A : H →ₗ[ℚ] H}
    (r : respects x m A) (live : ∀ i < m, A (x i) ∉ past x i)
    (P : Submodule ℚ H) (seed : x 0 ∈ P) (step : ∀ y ∈ P, A y ∈ P) :
    ∀ i ≤ m, x i ∈ P := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact seed
    | succ i =>
      obtain ⟨q,hq⟩ := r i hi
      have hne : q ≠ 0 := by
        intro e
        apply live i hi
        simpa only [e,zero_smul,sub_zero] using hq
      have le : past x i ≤ P := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,hj,rfl⟩
        exact ih j (by omega) (by omega)
      apply reserve_scale hne
      simpa only [sub_sub_cancel] using
        P.sub_mem (step _ (ih i (by omega) (by omega))) (le hq)

/-- Choose the next pulse from the words themselves. No target columns,
pulse order or dimension bound are inputs. The stopping alternative only
concerns words respecting the order actually grown. -/
theorem grow (a : H) (R : (H →ₗ[ℚ] H) → Prop) (empty : R 0)
    (join : ∀ A B, R A → R B → ∀ q : ℚ, R (A + q • B)) (budget : ℕ) :
    ∃ (n : ℕ) (x : ℕ → H) (A : H →ₗ[ℚ] H),
      n ≤ budget ∧ x 0 = a ∧ R A ∧ respects x n A ∧
      (∀ i < n, A (x i) ∉ past x i) ∧
      (n = budget ∨ ∀ B, R B → respects x n B → B (x n) ∈ past x n) := by
  classical
  induction budget with
  | zero =>
    exact ⟨0,fun _ => a,0,le_rfl,rfl,empty,fun _ hi => by omega,
      fun _ hi => by omega,Or.inl rfl⟩
  | succ b ih =>
    obtain ⟨n,x,A,hn,hx,ha,r,l,term⟩ := ih
    by_cases stop : ∀ B, R B → respects x n B → B (x n) ∈ past x n
    · exact ⟨n,x,A,by omega,hx,ha,r,l,Or.inr stop⟩
    have nb := term.resolve_right stop
    have req : ∃ B, R B ∧ respects x n B ∧ B (x n) ∉ past x n := by
      by_contra no
      exact stop (fun B hb rb => by
        by_contra live
        exact no ⟨B,hb,rb,live⟩)
    have next : ∃ T, R T ∧ respects x n T ∧ ∀ i < n+1, T (x i) ∉ past x i := by
      obtain ⟨B,hb,rb,lb⟩ := req
      have live : ∀ i < n+1, A (x i) ∉ past x i ∨ B (x i) ∉ past x i := by
        intro i hi
        by_cases e : i = n
        · exact Or.inr (e.symm ▸ lb)
        exact Or.inl (l i (by omega))
      obtain ⟨k,hk⟩ := mix_requests x A B _ live
      exact ⟨_,join A B ha hb k,r.combine rb k,hk k le_rfl⟩
    obtain ⟨T,ht,rt,lt⟩ := next
    let y := fun i => if i ≤ n then x i else T (x n)
    have keep (i : ℕ) (hi : i ≤ n) : y i = x i := if_pos hi
    have same (i : ℕ) (hi : i ≤ n) : past y i = past x i := by
      unfold past
      congr 1
      ext v
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact ⟨j,hj,(keep j (by omega)).symm⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨j,hj,keep j (by omega)⟩
    refine ⟨n+1,y,T,by omega,(keep _ (by omega)).trans hx,ht,?_,?_,Or.inl (by omega)⟩
    · intro i hi
      rw [keep i (by omega),same i (by omega)]
      by_cases e : i = n
      · subst i
        refine ⟨1,?_⟩
        rw [show y (n+1) = T (x n) from if_neg (by omega),one_smul,sub_self]
        exact Submodule.zero_mem _
      rw [keep (i+1) (by omega)]
      exact rt i (by omega)
    · intro i hi
      rw [keep i (by omega),same i (by omega)]
      exact lt i hi

#print axioms grow
#print axioms one_word
#print axioms advance
end GSTPermanentDivision.S
end
