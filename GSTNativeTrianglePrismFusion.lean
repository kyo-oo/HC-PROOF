import Mathlib.Tactic
namespace GSTNativeTrianglePrismFusion
variable {V W C : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup C]
variable (P : V → V → C) (left right : V → V → V → W) (neg swap : V → V → W)
def exchangeWave (e₁ e₂ f₁ f₂ : V) : W :=
  left e₁ f₂ (f₁ + -e₂) + right e₁ f₁ (-e₂) +
    right f₂ f₁ (-e₂) + neg e₁ e₂ + swap f₂ f₁ + neg f₂ e₂ - swap f₂ e₂
theorem exact_exchange (d : W →+ C)
    (hleft : ∀ u v w, d (left u v w) = P (u+v) w - P u w - P v w)
    (hright : ∀ u v w, d (right u v w) = P u (v+w) - P u v - P u w)
    (hneg : ∀ u v, d (neg u v) = P u (-v) + P u v)
    (hswap : ∀ u v, d (swap u v) = P u v + P v u)
    (e₁ e₂ f₁ f₂ : V) :
    d (exchangeWave left right neg swap e₁ e₂ f₁ f₂) =
      P e₁ e₂ + P f₁ f₂ - (P e₁ f₁ + P e₂ f₂ - P (e₁+f₂) (f₁ + -e₂)) := by
  simp only [exchangeWave, map_add, map_sub, hleft, hright, hneg, hswap]
  abel
theorem period_conserved (d : W →+ C) (q : C →+ ℚ) (hq : ∀ w, q (d w) = 0)
    (w : W) (source terminal : C) (hw : d w = source - terminal) :
    q source = q terminal := by
  have h := congrArg q hw
  rw [hq, map_sub] at h
  exact sub_eq_zero.mp h.symm
end GSTNativeTrianglePrismFusion
