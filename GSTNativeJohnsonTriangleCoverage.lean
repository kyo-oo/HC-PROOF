import Mathlib.Tactic
namespace GSTNativeJohnsonTriangleCoverage
variable {I : Type*} [Fintype I] [DecidableEq I]
def Adjacent (S T : Finset I) : Prop :=
  ∃ (C : Finset I) (a b : I), a ∉ C ∧ b ∉ C ∧ a ≠ b ∧
    S = insert a C ∧ T = insert b C
private theorem swap_card (S : Finset I) (a b : I)
    (ha : a ∈ S) (hb : b ∉ S) : (insert b (S.erase a)).card = S.card := by
  have hb' : b ∉ S.erase a := by simp [hb]
  calc
    _ = (S.erase a).card + 1 := by simp [hb']
    _ = (insert a (S.erase a)).card := by simp
    _ = S.card := by rw [Finset.insert_erase ha]

theorem triangle_coverage (S : Finset I)
    (hsize : 2 < Fintype.card I) (hpos : 0 < S.card)
    (hproper : S.card < Fintype.card I) :
    ∃ T U : Finset I, T.card = S.card ∧ U.card = S.card ∧
      Adjacent S T ∧ Adjacent S U ∧ Adjacent T U := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hpos
  have hout : ∃ b : I, b ∉ S := by
    by_contra! hn
    have he : S = Finset.univ := by ext i; simp [hn i]
    rw [he,Finset.card_univ] at hproper
    omega
  obtain ⟨b,hb⟩ := hout
  have hab : a ≠ b := by intro h; exact hb (h ▸ ha)
  have hthird : ∃ c : I, c ≠ a ∧ c ≠ b := by
    by_contra! hn
    have hsub : (Finset.univ : Finset I) ⊆ {a,b} := by
      intro c _
      by_cases h : c = a
      · simp [h]
      · have hc := hn c h
        simp [hc]
    have hle := Finset.card_le_card hsub
    simp [hab] at hle
    omega
  obtain ⟨c,hca,hcb⟩ := hthird
  let C := S.erase a
  let T := insert b C
  have hS : S = insert a C := (Finset.insert_erase ha).symm
  have haC : a ∉ C := by simp [C]
  have hbC : b ∉ C := by simp [C,hb]
  have ht : T.card = S.card := swap_card S a b ha hb
  have hST : Adjacent S T := ⟨C,a,b,haC,hbC,hab,hS,rfl⟩
  by_cases hc : c ∈ S
  · let C' := S.erase c
    let U := insert b C'
    let D := insert b ((S.erase a).erase c)
    have hU : U.card = S.card := swap_card S c b hc hb
    have hcC' : c ∉ C' := by simp [C']
    have hbC' : b ∉ C' := by simp [C',hb]
    have hSU : Adjacent S U := ⟨C',c,b,hcC',hbC',hcb,(Finset.insert_erase hc).symm,rfl⟩
    have hcD : c ∉ D := by simp [D,hcb]
    have haD : a ∉ D := by simp [D,hab]
    have hTD : T = insert c D := by
      ext i
      by_cases hi : i = c
      · subst i; simp [T,C,D,hca,hcb,hc]
      · simp [T,C,D,hi] <;> tauto
    have hUD : U = insert a D := by
      ext i
      by_cases hi : i = a
      · subst i; simp [U,C',D,hab,Ne.symm hca,ha]
      · simp [U,C',D,hi] <;> tauto
    exact ⟨T,U,ht,hU,hST,hSU,D,c,a,hcD,haD,hca,hTD,hUD⟩
  · let U := insert c C
    have hcC : c ∉ C := by simp [C,hc]
    have hU : U.card = S.card := swap_card S a c ha hc
    exact ⟨T,U,ht,hU,hST,⟨C,a,c,haC,hcC,Ne.symm hca,hS,rfl⟩,
      C,b,c,hbC,hcC,Ne.symm hcb,rfl,rfl⟩

theorem hit_adjacent_of_nonzero (S : Finset I) (q : Finset I → ℚ)
    (hsize : 2 < Fintype.card I) (hpos : 0 < S.card)
    (hproper : S.card < Fintype.card I) (hq : q S ≠ 0) :
    ∃ T U : Finset I, T.card = S.card ∧ U.card = S.card ∧
      Adjacent T U ∧ q T + q U ≠ 0 := by
  obtain ⟨T,U,ht,hu,hST,hSU,hTU⟩ := triangle_coverage S hsize hpos hproper
  by_cases hst : q S + q T ≠ 0
  · exact ⟨S,T,rfl,ht,hST,hst⟩
  by_cases hsu : q S + q U ≠ 0
  · exact ⟨S,U,rfl,hu,hSU,hsu⟩
  refine ⟨T,U,ht,hu,hTU,?_⟩
  intro htu
  have h₁ : q S + q T = 0 := by simpa using hst
  have h₂ : q S + q U = 0 := by simpa using hsu
  exact hq (by linarith)
#print axioms triangle_coverage
#print axioms hit_adjacent_of_nonzero
end GSTNativeJohnsonTriangleCoverage
