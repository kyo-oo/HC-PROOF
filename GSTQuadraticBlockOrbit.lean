import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! GST block extraction: one rational eigenchannel and one quadratic
CM channel. A quadratic fold polynomial extracts the eigenchannel from
their sum; the remaining seed then generates the two CM channels. -/

namespace GSTQuadraticBlockOrbit

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

theorem span_of_eigen_quadratic_blocks
    (T : Module.End ℚ F) (orbit : ℕ → F) (b e : F) (l u v : ℚ)
    (horbit : ∀ n, orbit (n + 1) = T (orbit n))
    (hseed : orbit 0 = b + e)
    (hb : T b = l • b)
    (he : T (T e) = u • T e + v • e)
    (hgap : l * l - u * l - v ≠ 0)
    (hcover : Submodule.span ℚ ({b, e, T e} : Set F) = ⊤) :
    Submodule.span ℚ (Set.range orbit) = ⊤ := by
  let O := Submodule.span ℚ (Set.range orbit)
  have ho : ∀ n, orbit n ∈ O := fun n => Submodule.subset_span ⟨n, rfl⟩
  have hmap : O.map T ≤ O := by
    change Submodule.map T (Submodule.span ℚ (Set.range orbit)) ≤ O
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [← horbit n]
    exact ho (n + 1)
  have ht : ∀ x ∈ O, T x ∈ O :=
    fun x hx => hmap (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
  have hpolynomial :
      T (T (b + e)) - u • T (b + e) - v • (b + e) =
        (l * l - u * l - v) • b := by
    simp only [map_add, hb, map_smul, he]
    module
  have hs : b + e ∈ O := hseed ▸ ho 0
  have hbScaled : (l * l - u * l - v) • b ∈ O := by
    rw [← hpolynomial]
    exact O.sub_mem (O.sub_mem (ht _ (ht _ hs)) (O.smul_mem u (ht _ hs)))
      (O.smul_mem v hs)
  have hbMem : b ∈ O := by
    have hu := O.smul_mem (l * l - u * l - v)⁻¹ hbScaled
    rwa [smul_smul, inv_mul_cancel₀ hgap, one_smul] at hu
  have heMem : e ∈ O := by
    have hv := O.sub_mem hs hbMem
    rwa [add_sub_cancel_left] at hv
  have hspan : Submodule.span ℚ ({b, e, T e} : Set F) ≤ O := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hbMem
    · exact heMem
    · exact ht _ heMem
  exact top_unique (hcover ▸ hspan)

/-- The [2+i] GST discriminator: the polarization-square eigenvalue is 25
and the exceptional factor is t² + 14t + 625. The extraction scalar is
q(25) = 1600, so these two blocks do not collide. -/
theorem span_of_weil_discriminator
    (T : Module.End ℚ F) (orbit : ℕ → F) (b e : F)
    (horbit : ∀ n, orbit (n + 1) = T (orbit n))
    (hseed : orbit 0 = b + e)
    (hb : T b = (25 : ℚ) • b)
    (he : T (T e) = (-14 : ℚ) • T e + (-625 : ℚ) • e)
    (hcover : Submodule.span ℚ ({b, e, T e} : Set F) = ⊤) :
    Submodule.span ℚ (Set.range orbit) = ⊤ :=
  span_of_eigen_quadratic_blocks T orbit b e 25 (-14) (-625)
    horbit hseed hb he (by norm_num) hcover

/-- Uniformly separate the ambient eigenvalue q² from the Weil quadratic
factor from the existing GST all-d projector, q = m² + d. This is the exact
scalar used to recover the ambient seed from the sum of the two blocks. -/
theorem weil_ambient_quadratic_value (m d : ℚ) :
    ((m^2 + d)^2)^2 - (2 * (m^4 - 6 * m^2 * d + d^2)) * (m^2 + d)^2 +
      (m^2 + d)^4 = 16 * d * m^2 * (m^2 + d)^2 := by
  ring

theorem weil_ambient_quadratic_pos {m d : ℚ} (hm : 0 < m) (hd : 0 < d) :
    0 < ((m^2 + d)^2)^2 - (2 * (m^4 - 6 * m^2 * d + d^2)) * (m^2 + d)^2 +
      (m^2 + d)^4 := by
  rw [weil_ambient_quadratic_value]
  positivity

#print axioms span_of_eigen_quadratic_blocks
#print axioms span_of_weil_discriminator
#print axioms weil_ambient_quadratic_pos

end GSTQuadraticBlockOrbit
