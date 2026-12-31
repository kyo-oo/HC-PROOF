import Mathlib.Tactic
namespace GSTNativeTorusFiberShear
variable {K U V : Type*} [Field K] [AddGroup V]
theorem block_shear
    (A : U → U → K) (B : V → V → K) (C : U → V → K) (L : U → V)
    (hBL : ∀ x y z, B (x+y) z = B x z + B y z)
    (hBR : ∀ x y z, B x (y+z) = B x y + B x z)
    (hCR : ∀ a x y, C a (x+y) = C a x + C a y)
    (hskew : ∀ x y, B x y = -B y x)
    (hL : ∀ a b, B (L a) b = -C a b)
    (a a' : U) (b b' : V) :
    A a a' + C a (b'+L a') - C a' (b+L a) + B (b+L a) (b'+L a') =
      A a a' + C a (L a') + B b b' := by
  have h1 : B b (L a') = C a' b := by rw [hskew b (L a'), hL]; ring
  have h2 : C a' (L a) = -C a (L a') := by
    calc
      C a' (L a) = -B (L a') (L a) := by rw [hL, neg_neg]
      _ = B (L a) (L a') := by rw [hskew (L a') (L a), neg_neg]
      _ = -C a (L a') := hL _ _
  simp only [hCR, hBL, hBR, hL, h1, h2]
  ring
end GSTNativeTorusFiberShear
