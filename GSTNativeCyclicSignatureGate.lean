import GSTNativeBinaryPhaseCode
import Mathlib.Tactic
namespace GSTNativeCyclicSignatureGate
variable {A S : Type*} [AddCommGroup A] [AddCommGroup S]
theorem shared_signature_eq (v : A →+ S) (h : Function.Injective v)
    (a b : A) (hmatch : v a + v b = 0) : a = -b := by
  apply h
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left hmatch
theorem shared_sector_only (v : A →+ S) (P Q : AddSubgroup A)
    (h : Function.Injective v)
    (hdis : ∀ a ∈ P, ∀ b ∈ Q, v a = v b → v a = 0)
    (a : A) (ha : a∈P) (hb : a∈Q) : a=0 := by
  apply h
  rw [map_zero]
  exact hdis a ha a hb rfl
theorem residual_signature (v : A →+ S) (P Q : AddSubgroup A)
    (hdis : ∀ a ∈ P, ∀ b ∈ Q, v a = v b → v a = 0)
    (a : A) (ha : a∈P) (hb : a∈Q) : a∈ v.ker := by
  exact hdis a ha a hb rfl
end GSTNativeCyclicSignatureGate
