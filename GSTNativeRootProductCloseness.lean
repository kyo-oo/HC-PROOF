import Mathlib.Tactic
import Mathlib.Data.Real.Basic
namespace GSTNativeRootProductCloseness
open scoped BigOperators
variable {I : Type*} [Fintype I] [Nonempty I]
theorem product_lower (f : I → ℝ) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i, r ≤ f i) :
    r ^ Fintype.card I ≤ ∏ i, f i := by
  classical
  calc
    r ^ Fintype.card I = ∏ _i : I, r := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => hr) (fun i _ => h i)
theorem close_root_of_small_product (f : I → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∏ i, f i < r ^ Fintype.card I) : ∃ i, f i < r := by
  by_contra! hn
  exact (not_lt_of_ge (product_lower f r hr hn)) h
theorem bounded_product_root (f : I → ℝ) (r ε : ℝ) (hr : 0 ≤ r)
    (hprod : ∏ i, f i ≤ ε) (he : ε < r ^ Fintype.card I) :
    ∃ i, f i < r := close_root_of_small_product f r hr (hprod.trans_lt he)
end GSTNativeRootProductCloseness
