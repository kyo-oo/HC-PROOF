import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-! Genuine real-tangent axis selection. Elementary algebra only: two
real-independent directions allow one complex normal row of real rank two.
Recursive elimination makes a complex p-axis normal map invertible on an
arbitrary real 2p-plane. This does not assert a geometric Hodge detector. -/
noncomputable section
namespace GSTNativeComplexAxisContact
open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
  [IsScalarTower ℝ ℂ V]

theorem axis_for_pair (u v : V) (hv : v ≠ 0)
    (hind : ∀ r : ℝ, r • v ≠ u) :
    ∃ f : V →ₗ[ℂ] ℂ, f v = 1 ∧ (f u).im ≠ 0 := by
  obtain ⟨f₀, hf₀⟩ := Projective.exists_dual_eq_one ℂ hv
  by_cases h : u ∈ Submodule.span ℂ {v}
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    refine ⟨f₀, hf₀, ?_⟩
    rw [← hc, map_smul, hf₀, smul_eq_mul, mul_one]
    intro hi
    apply hind c.re
    have he : (c.re : ℂ) = c := by
      apply Complex.ext <;> simp [hi]
    rw [← hc, ← he]
    exact (IsScalarTower.algebraMap_smul ℂ c.re v).symm
  · obtain ⟨g, hgu, hgspan⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    have hgv : g v = 0 := by
      have hm : g v ∈ (Submodule.span ℂ {v}).map g :=
        ⟨v, Submodule.subset_span (Set.mem_singleton _), rfl⟩
      rw [hgspan, Submodule.mem_bot] at hm
      exact hm
    let f := f₀ + ((Complex.I - f₀ u) / g u) • g
    refine ⟨f, ?_, ?_⟩
    · simp [f, hf₀, hgv]
    · have he : f u = Complex.I := by
        change f₀ u + ((Complex.I - f₀ u) / g u) * g u = Complex.I
        field_simp
        <;> ring
      rw [he, Complex.I_im]
      exact one_ne_zero

theorem one_axis_surjectivity (W : Submodule ℝ V)
    (u v : W) (f : V →ₗ[ℂ] ℂ) (hv : f v = 1)
    (hu : (f u).im ≠ 0) :
    Function.Surjective ((f.restrictScalars ℝ).comp W.subtype) := by
  intro z
  let s : ℝ := z.im / (f u).im
  let r : ℝ := z.re - s * (f u).re
  refine ⟨r • v + s • u, ?_⟩
  change f ((r • v + s • u : W) : V) = z
  change f ((r • (v : V)) + s • (u : V)) = z
  change (f.restrictScalars ℝ) (r • (v : V) + s • (u : V)) = z
  rw [map_add, map_smul, map_smul, LinearMap.restrictScalars_apply,
    LinearMap.restrictScalars_apply, hv]
  apply Complex.ext
  · simp [Complex.real_smul, Complex.mul_re, r]
  · simp only [Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.one_re,
      mul_zero, zero_mul, add_zero, zero_add]
    exact div_mul_cancel₀ _ hu

section Finite
variable [FiniteDimensional ℝ V]

theorem axis_of_plane (W : Submodule ℝ V)
    (hd : 1 < finrank ℝ W) :
    ∃ f : V →ₗ[ℂ] ℂ,
      Function.Surjective ((f.restrictScalars ℝ).comp W.subtype) := by
  haveI : Nontrivial W := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ W)
  obtain ⟨u, hu⟩ := exists_ne (0 : W)
  obtain ⟨v, hli⟩ := exists_linearIndependent_pair_of_one_lt_finrank hd hu
  have h : v ≠ 0 ∧ ∀ r : ℝ, r • v ≠ u := by
    simpa using (linearIndependent_fin2.mp hli)
  obtain ⟨f, hfv, hfu⟩ := axis_for_pair (u : V) (v : V)
    (by exact_mod_cast h.1) (by
      intro r he
      apply h.2 r
      apply Subtype.ext
      exact he)
  exact ⟨f, one_axis_surjectivity W u v f hfv hfu⟩

/-- Recursive exact dimension cut. It acts on the *literal* submodule
of the real tangent space killed by the preceding complex row. -/
theorem axis_bank :
    ∀ (p : ℕ) (W : Submodule ℝ V), finrank ℝ W = 2 * p →
      ∃ f : Fin p → (V →ₗ[ℂ] ℂ),
        ∀ x : W, (∀ i, f i x = 0) → x = 0 := by
  intro p
  induction p with
  | zero =>
    intro W hW
    have h0 : finrank ℝ W = 0 := hW.trans (Nat.mul_zero 2)
    haveI : Subsingleton W := Module.finrank_zero_iff.mp h0
    exact ⟨fun i => Fin.elim0 i, fun _ _ => Subsingleton.elim _ _⟩
  | succ p ih =>
    intro W hW
    obtain ⟨f, hf⟩ := axis_of_plane W (by omega)
    let F : W →ₗ[ℝ] ℂ := (f.restrictScalars ℝ).comp W.subtype
    let K : Submodule ℝ V := (LinearMap.ker F).map W.subtype
    have hr : finrank ℝ (LinearMap.range F) = 2 := by
      rw [LinearMap.range_eq_top.mpr hf, finrank_top, Complex.finrank_real_complex]
    have hn := F.finrank_range_add_finrank_ker
    have hd : finrank ℝ K = 2 * p := by
      have he := (W.equivSubtypeMap (LinearMap.ker F)).finrank_eq
      change finrank ℝ (LinearMap.ker F) = finrank ℝ K at he
      omega
    obtain ⟨g, hg⟩ := ih K hd
    refine ⟨Fin.cons f g, ?_⟩
    intro x hx
    have hx₀ : F x = 0 := hx 0
    have hxK : (x : V) ∈ K := ⟨x, hx₀, rfl⟩
    have he := hg ⟨x, hxK⟩ (fun i => hx i.succ)
    apply Subtype.ext
    exact congrArg (fun y : K => (y : V)) he

/-- The selected complex p-axis map is a real isomorphism on the
specified 2p-dimensional tangent plane. -/
theorem axis_contact_real_iso (p : ℕ) (W : Submodule ℝ V)
    (hW : finrank ℝ W = 2*p) :
    ∃ L : V →ₗ[ℂ] (Fin p → ℂ),
      Function.Bijective ((L.restrictScalars ℝ).comp W.subtype) := by
  obtain ⟨f, hf⟩ := axis_bank p W hW
  let L := LinearMap.pi f
  let T : W →ₗ[ℝ] (Fin p → ℂ) := (L.restrictScalars ℝ).comp W.subtype
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply hf x
    intro i
    exact congrFun (LinearMap.mem_ker.mp hx) i
  have hd : finrank ℝ W = finrank ℝ (Fin p → ℂ) := by
    rw [hW, Module.finrank_pi_fintype, Complex.finrank_real_complex]
    simp [Nat.mul_comm]
  exact ⟨L, hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

/-- The complex map itself is surjective (so its rows are independent),
and the restricted real map is exactly the displayed linear equivalence. -/
theorem axis_contact_equiv (p : ℕ) (W : Submodule ℝ V)
    (hW : finrank ℝ W = 2*p) :
    ∃ (L : V →ₗ[ℂ] (Fin p → ℂ)) (e : W ≃ₗ[ℝ] (Fin p → ℂ)),
      Function.Surjective L ∧ ∀ x : W, e x = L x := by
  obtain ⟨L, h⟩ := axis_contact_real_iso p W hW
  let e := LinearEquiv.ofBijective ((L.restrictScalars ℝ).comp W.subtype) h
  refine ⟨L, e, ?_, fun _ => rfl⟩
  intro y
  obtain ⟨x,hx⟩ := h.2 y
  exact ⟨x, hx⟩

end Finite
#print axioms axis_for_pair
#print axioms one_axis_surjectivity
#print axioms axis_bank
#print axioms axis_contact_real_iso
#print axioms axis_contact_equiv
end GSTNativeComplexAxisContact
