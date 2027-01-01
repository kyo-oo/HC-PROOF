import Mathlib.Tactic
import Mathlib.Data.Real.Basic
namespace GSTNativeResidualTrafficBound
theorem strip_traffic_lower (a C L ε M : ℝ) (ha : 0 < a)
    (hC : 0 < C) (hL : 0 < L) (he : 0 < ε)
    (h : a ≤ C*L*ε*M) : a/(C*L*ε) ≤ M := by
  apply (div_le_iff₀ (mul_pos (mul_pos hC hL) he)).2
  nlinarith
theorem monodromy_traffic_lower (r d vol K δ L W : ℝ)
    (hr : 0 < r) (hd : r < d) (hv : 0 < vol) (hK : 0 < K)
    (hδ : 0 < δ) (hL : 0 < L)
    (h : 2*r*(d-r)*vol*δ ≤ 2*d*K*L*W) :
    (r*(d-r)*vol*δ)/(d*K*L) ≤ W := by
  have hd' : 0 < d := hr.trans hd
  apply (div_le_iff₀ (mul_pos (mul_pos hd' hK) hL)).2
  nlinarith
end GSTNativeResidualTrafficBound
