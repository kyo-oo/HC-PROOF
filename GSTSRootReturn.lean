module
public import GSTSPhysicalRepair
import all GSTSPhysicalRepair

/-! A preliminary permanent run on the packets with zero native read.
Reuse its corrections first, so a global boundary repair descends to
the original cycle carrier even when the boundary sees other addresses. -/
public noncomputable section
namespace GSTPermanentDivision.S
variable {D A K H I J : Type*}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup K] [Module ℚ K]
  [AddCommGroup H] [Module ℚ H]

variable (G : Packet D →ₗ[ℚ] A) (B : Packet D →ₗ[ℚ] K)
  (cl : A →ₗ[ℚ] H)

/-- Use only actual reserve packets that die before passing to classes. -/
abbrev Silent := {a : Packet D // G a = 0}

def unpack : Packet (Silent G) →ₗ[ℚ] Packet D :=
  Finsupp.linearCombination ℚ (fun a : Silent G => a.val)

theorem silent_unpack (a : Packet (Silent G)) : G (unpack G a) = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | single d c =>
    rw [unpack,Finsupp.linearCombination_single,map_smul,d.property,smul_zero]

/-- Each step of this first run corrects a boundary using no original
cycle. Exhaustion handles the boundary of every zero-read packet. -/
theorem silent_first (q : I → K →ₗ[ℚ] ℚ) (s : Finset I) (sep : Separates q s) :
    ∃ L : K →ₗ[ℚ] Packet D, (∀ k, G (L k) = 0) ∧
      ∀ a, G a = 0 → B (L (B a)) = B a := by
  obtain ⟨W,_,hw⟩ := replay_all (B.comp (unpack G)) q s sep 0
  refine ⟨(unpack G).comp W,fun k => silent_unpack G (W k),?_⟩
  intro a ha
  let d : Silent G := ⟨a,ha⟩
  have e : unpack G (Finsupp.single d 1) = a := by
    rw [unpack,Finsupp.linearCombination_single,one_smul]
  have hh := hw (Finsupp.single d 1)
  simp only [LinearMap.comp_apply,e] at hh
  exact hh

/-- U pays only the part of the boundary left after the silent run. -/
def prefer (L U : K →ₗ[ℚ] Packet D) : K →ₗ[ℚ] Packet D :=
  L + U.comp (LinearMap.id - B.comp L)

theorem root_field (q : I → K →ₗ[ℚ] ℚ) (s : Finset I) (sep : Separates q s)
    (p : J → H →ₗ[ℚ] ℚ) (t : Finset J) (det : Separates p t) (x : H) :
    ∃ (U : K →ₗ[ℚ] Packet D) (V : H →ₗ[ℚ] Packet D),
      Field B (cl.comp G) U V ∧
      ∀ a, G a = 0 → G (repair B (cl.comp G) U V a) = 0 := by
  obtain ⟨L,hL,h0⟩ := silent_first G B q s sep
  obtain ⟨U,W,_,_,_,h⟩ := construct B (cl.comp G) q s sep p t det x
  let V := (LinearMap.id - U.comp B).comp W
  have hf : Field B (cl.comp G) U V := h
  refine ⟨prefer B L U,V,⟨?_,hf.closed,hf.keep⟩,?_⟩
  · intro a
    change B (L (B a) + U (B a - B (L (B a)))) = B a
    rw [map_add,← map_sub,hf.replay,map_sub,add_sub_cancel]
  · intro a ha
    have eu : prefer B L U (B a) = L (B a) := by
      change L (B a) + U (B a - B (L (B a))) = _
      rw [h0 a ha,sub_self,map_zero,add_zero]
    change G (a - (prefer B L U (B a) - V (cl (G (prefer B L U (B a)))))) = 0
    rw [eu,hL,map_zero,map_zero,sub_zero,map_sub,ha,hL,sub_zero]

/-- The read of a repaired packet is independent of its encoding.
The encoder need not be linear. -/
theorem descend (P : Packet D →ₗ[ℚ] Packet D)
    (hz : ∀ a, G a = 0 → G (P a) = 0)
    (enc : A → Packet D) (he : ∀ a, G (enc a) = a) :
    ∃ R : A →ₗ[ℚ] A, ∀ a, R (G a) = G (P a) := by
  have e (a b : Packet D) (h : G a = G b) : G (P a) = G (P b) := by
    have v := hz (a-b) (by rw [map_sub,h,sub_self])
    rwa [map_sub,map_sub,sub_eq_zero] at v
  let R : A →ₗ[ℚ] A :=
    { toFun := fun a => G (P (enc a))
      map_add' := by
        intro a b
        rw [e (enc (a+b)) (enc a + enc b) (by rw [he,map_add,he,he]),map_add,map_add]
      map_smul' := by
        intro c a
        rw [e (enc (c • a)) (c • enc a) (by rw [he,map_smul,he]),map_smul,map_smul]
        rfl }
  exact ⟨R,fun a => e _ _ (he (G a))⟩

end GSTPermanentDivision.S
#print axioms GSTPermanentDivision.S.silent_unpack
#print axioms GSTPermanentDivision.S.silent_first
#print axioms GSTPermanentDivision.S.root_field
#print axioms GSTPermanentDivision.S.descend
