import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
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

/-- A nonzero eigenvalue and nonzero constant term make the pullback
surjective on the three channels. In geometry this lets the degree
identity imply that the forward map preserves this Hodge fibre. -/
theorem surjective_of_eigen_quadratic_blocks
    (T : Module.End ℚ F) (b e : F) (l u v : ℚ)
    (hl : l ≠ 0) (hv : v ≠ 0)
    (hb : T b = l • b)
    (he : T (T e) = u • T e + v • e)
    (hcover : Submodule.span ℚ ({b, e, T e} : Set F) = ⊤) :
    Function.Surjective T := by
  have hbR : b ∈ T.range := by
    refine ⟨l⁻¹ • b, ?_⟩
    rw [map_smul, hb, smul_smul, inv_mul_cancel₀ hl, one_smul]
  have heR : e ∈ T.range := by
    refine ⟨v⁻¹ • (T e - u • e), ?_⟩
    rw [map_smul, map_sub, map_smul, he, add_sub_cancel_left,
      smul_smul, inv_mul_cancel₀ hv, one_smul]
  have hle : Submodule.span ℚ ({b, e, T e} : Set F) ≤ T.range := by
    apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hbR
    · exact heR
    · exact ⟨e, rfl⟩
  intro x
  have hx : x ∈ T.range := hle (hcover.symm ▸ Submodule.mem_top)
  exact hx

/-- Compare the exact Betti map attached to the forward letter using the
original GST top pairing. Adjointness and the top-degree similitude force
the degree identity even if the pairing is not symmetric. -/
theorem push_pull_eq_degree_of_top_pairing
    (S T : Module.End ℚ F) (D : ℚ) (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ)
    (hsep : Function.Injective B)
    (hadj : ∀ x y, B (S x) y = B x (T y))
    (hsimilitude : ∀ x y, B (T x) (T y) = D * B x y) :
    ∀ x, S (T x) = D • x := by
  intro x
  apply hsep
  ext y
  rw [hadj, hsimilitude, map_smul]
  rfl

/-- Transfer the three-channel calculation to the *forward* GST letter.
The reverse map T is used only on Betti classes. If S ∘ T is the nonzero
degree scalar there, no native transpose or pullback realization is needed
to obtain a cyclic orbit for the forward map S. -/
theorem span_of_forward_degree_dual
    (S T : Module.End ℚ F) (orbit : ℕ → F) (b e : F) (D l u v : ℚ)
    (hD : D ≠ 0) (hl : l ≠ 0) (hv : v ≠ 0)
    (hST : ∀ x, S (T x) = D • x)
    (horbit : ∀ n, orbit (n + 1) = S (orbit n))
    (hseed : orbit 0 = b + e)
    (hb : T b = l • b)
    (he : T (T e) = u • T e + v • e)
    (hgap : l * l - u * l - v ≠ 0)
    (hcover : Submodule.span ℚ ({b, e, T e} : Set F) = ⊤) :
    Submodule.span ℚ (Set.range orbit) = ⊤ := by
  have hrec : D • T e = (u * D) • e + v • S e := by
    calc
      _ = S (T (T e)) := (hST (T e)).symm
      _ = _ := by rw [he, map_add, map_smul, map_smul, hST, smul_smul]
  have ht : T e = D⁻¹ • ((u * D) • e + v • S e) := by
    rw [← hrec, smul_smul, inv_mul_cancel₀ hD, one_smul]
  have hbe : S b = (D / l) • b := by
    have hh := hST b
    rw [hb, map_smul] at hh
    calc
      S b = l⁻¹ • (l • S b) := by rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
      _ = (D / l) • b := by rw [hh, smul_smul, div_eq_mul_inv, mul_comm]
  have hse : S (S e) = (-(u * D) / v) • S e + (D * D / v) • e := by
    have hh := congrArg S hrec
    rw [map_smul, hST, map_add, map_smul, map_smul, smul_smul] at hh
    have hh' : v • S (S e) = (D * D) • e - (u * D) • S e := by
      rw [hh, add_sub_cancel_left]
    calc
      S (S e) = v⁻¹ • (v • S (S e)) := by
        rw [smul_smul, inv_mul_cancel₀ hv, one_smul]
      _ = (-(u * D) / v) • S e + (D * D / v) • e := by
        rw [hh', smul_sub, smul_smul, smul_smul]
        simp only [div_eq_mul_inv, neg_mul, mul_comm (v⁻¹)]
        module
  have hfactor :
      (D / l) * (D / l) - (-(u * D) / v) * (D / l) - D * D / v =
        (-(D * D) / (l * l * v)) * (l * l - u * l - v) := by
    field_simp
    ring
  have hgapS :
      (D / l) * (D / l) - (-(u * D) / v) * (D / l) - D * D / v ≠ 0 := by
    rw [hfactor]
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hD hD))
      (mul_ne_zero (mul_ne_zero hl hl) hv)) hgap
  have hcoverS : Submodule.span ℚ ({b, e, S e} : Set F) = ⊤ := by
    let U := Submodule.span ℚ ({b, e, S e} : Set F)
    have hbU : b ∈ U := Submodule.subset_span (by simp)
    have heU : e ∈ U := Submodule.subset_span (by simp)
    have hsU : S e ∈ U := Submodule.subset_span (by simp)
    have htU : T e ∈ U := by
      rw [ht]
      exact U.smul_mem _ (U.add_mem (U.smul_mem _ heU) (U.smul_mem _ hsU))
    have hle : Submodule.span ℚ ({b, e, T e} : Set F) ≤ U := by
      apply Submodule.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hbU
      · exact heU
      · exact htU
    exact top_unique (hcover ▸ hle)
  exact span_of_eigen_quadratic_blocks S orbit b e _ _ _
    horbit hseed hbe hse hgapS hcoverS

#print axioms span_of_eigen_quadratic_blocks
#print axioms surjective_of_eigen_quadratic_blocks
#print axioms push_pull_eq_degree_of_top_pairing
#print axioms span_of_forward_degree_dual
#print axioms span_of_weil_discriminator
#print axioms weil_ambient_quadratic_pos

end GSTQuadraticBlockOrbit
