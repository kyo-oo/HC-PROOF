import Mathlib.Tactic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
namespace GSTNativeSeamInformationBudget
theorem seam_not_sufficient {T C R : Type*} (seam : T → C) (value : T → R)
    {x y : T} (hs : seam x = seam y) (hv : value x ≠ value y) :
    ¬ ∃ read : C → R, ∀ z, read (seam z) = value z := by
  rintro ⟨read, h⟩
  apply hv
  rw [← h x, ← h y, hs]
theorem finite_bank_cardinality {r : ℕ} {S : Type*} [Fintype S]
    (sig : (Fin r → Bool) → S) (read : S → Fin r → ℤ)
    (h : ∀ b i, read (sig b) i = if b i then 1 else 0) :
    2 ^ r ≤ Fintype.card S := by
  have hi : Function.Injective sig := by
    intro b c e
    funext i
    have hv := congrArg (fun s => read s i) e
    rw [h b i, h c i] at hv
    cases hb : b i <;> cases hc : c i <;> simp_all
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective sig hi
theorem infinite_degree_no_finite_signature {S : Type*} [Finite S]
    (sig : ℕ → S) (read : S → ℤ) (h : ∀ d, read (sig d) = (d : ℤ)) : False := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  let f : Fin (Fintype.card S + 1) → S := fun a => sig a.val
  have hi : Function.Injective f := by
    intro a b e
    apply Fin.ext
    have hv : (a.val : ℤ) = (b.val : ℤ) := by
      change sig a.val = sig b.val at e
      simpa only [h] using congrArg read e
    exact_mod_cast hv
  have hh := Fintype.card_le_of_injective f hi
  have hh' : Fintype.card S + 1 ≤ Fintype.card S := by simpa using hh
  omega
end GSTNativeSeamInformationBudget
