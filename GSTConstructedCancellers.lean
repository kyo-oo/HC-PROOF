import GSTReadInvisibleCanceller
import GSTQuadricRulingInvolution
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# The first genuinely constructed canceller (round-3, obligation C)
The quadric ruling involution (quadSwapEquiv, an involutive permutation)
induces an additive action on the coordinate read layer; every vector
forms a canceller pair with its image. The involution and its read
preservation are PROVEN from the corpus; the charge layer at this
combinatorial level is trivial (named residual: the cohomological
charge-antisymmetry).
-/

noncomputable section
namespace GSTConstructedCancellers
open GSTReadInvisibleCanceller GSTQuadricRulingInvolution

/-- The coordinate action induced by the involutive ruling swap. -/
def sigmaAction (m : ℕ) : (Fin (2 * m + 2) → ℤ) →+ (Fin (2 * m + 2) → ℤ) where
  toFun v i := v (quadSwapEquiv m i)
  map_add' v w := by
    funext i
    show (v + w) (quadSwapEquiv m i) = v (quadSwapEquiv m i) + w (quadSwapEquiv m i)
    rw [Pi.add_apply]
  map_zero' := by funext i; rfl

theorem sigma_apply (m : ℕ) (v : Fin (2 * m + 2) → ℤ) (i : Fin (2 * m + 2)) :
    sigmaAction m v i = v (quadSwapEquiv m i) := rfl

theorem sigma_invol (m : ℕ) (v : Fin (2 * m + 2) → ℤ) :
    sigmaAction m (sigmaAction m v) = v := by
  funext i
  rw [sigma_apply, sigma_apply, quadSwapEquiv_sq]

/-- The total read is preserved by the involution (a permutation sum). -/
theorem sigma_sum_preserved (m : ℕ) (v : Fin (2 * m + 2) → ℤ) :
    ∑ i, sigmaAction m v i = ∑ i, v i := by
  simp only [sigma_apply]
  exact Equiv.sum_comp (quadSwapEquiv m) v

/-- The involution is nontrivial: the coordinate swap `j |-> 2m+1-j`
moves the first index (`quadSwapFn m 0 = <2*m+1, _>` by `quadSwapFn_val`,
and `<2*m+1, _> = 0` would force the parity impossibility
`2 * x = 2 * m + 1`), so the induced action differs from the identity
homomorphism already on the single-letter vector `Pi.single 0 1` at
coordinate 0: the swap reads `v (quadSwapEquiv m 0) = 0` there while the
identity reads `v 0 = 1`. -/
theorem sigma_ne_id (m : ℕ) : sigmaAction m ≠ AddMonoidHom.id _ := by
  intro h
  -- the involution moves the first index: quadSwapEquiv m 0 != 0
  have hne : quadSwapEquiv m (0 : Fin (2 * m + 2)) ≠ (0 : Fin (2 * m + 2)) := by
    intro hcon
    have hv : (quadSwapEquiv m (0 : Fin (2 * m + 2))).val
        = (0 : Fin (2 * m + 2)).val := congrArg Fin.val hcon
    rw [quadSwapEquiv_val] at hv
    omega
  -- the single-letter vector reads 0 at the first coordinate under the swap
  have h0 : sigmaAction m (Pi.single (0 : Fin (2 * m + 2)) (1 : ℤ)) 0 = (0 : ℤ) := by
    rw [sigma_apply, Pi.single_apply, if_neg hne]
  -- while the identity homomorphism reads 1 there (transport along h)
  have h1 : sigmaAction m (Pi.single (0 : Fin (2 * m + 2)) (1 : ℤ)) 0 = (1 : ℤ) := by
    rw [h]
    exact Pi.single_eq_same (M := fun _ : Fin (2 * m + 2) => ℤ)
      (0 : Fin (2 * m + 2)) (1 : ℤ)
  omega

/-! ## Receipts (the audit law: `#print axioms` on every declaration) -/

#check sigmaAction
#check sigma_apply
#check sigma_invol
#check sigma_sum_preserved
#check sigma_ne_id

#print axioms sigmaAction
#print axioms sigma_apply
#print axioms sigma_invol
#print axioms sigma_sum_preserved
#print axioms sigma_ne_id

end GSTConstructedCancellers

end -- noncomputable section
