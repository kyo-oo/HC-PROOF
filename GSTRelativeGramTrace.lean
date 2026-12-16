import Mathlib

/-!
# GST H02 × H08: positive Gram trace for actual source frames

This formalizes the rational linear-algebra part of the relative Gram
construction in research/proof-assembly/gst-relative-gram-source-specialization.md.
The geometric relative Hilbert scheme, multisection, and cycle-class
compatibility are not constructed here. Source classes must be the given
actual images independently of this computation.
-/

open scoped BigOperators

namespace GSTRelativeGramTrace

theorem sum_squares_positive {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (h : ∃ i, a i ≠ 0) :
    0 < ∑ i, (a i)^2 := by
  classical
  obtain ⟨i, hi⟩ := h
  have hp : 0 < (a i)^2 := sq_pos_of_ne_zero hi
  have hle : (a i)^2 ≤ ∑ j, (a j)^2 :=
    Finset.single_le_sum (f := fun j => (a j)^2)
      (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
  exact lt_of_lt_of_le hp hle

theorem weighted_source_readout {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] ℚ) (z : ι → V) :
    f (∑ i, f (z i) • z i) = ∑ i, (f (z i))^2 := by
  classical
  simp only [map_sum, map_smul, smul_eq_mul, pow_two]

theorem weighted_source_positive {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] ℚ) (z : ι → V) (h : ∃ i, f (z i) ≠ 0) :
    0 < f (∑ i, f (z i) • z i) := by
  rw [weighted_source_readout]
  exact sum_squares_positive (fun i => f (z i)) h

/-- Gram contraction kills a functional exactly when all native
source periods vanish. Signed source periods cannot cancel here. -/
theorem gram_kernel_iff {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] ℚ) (z : ι → V) :
    (∑ i, f (z i) • z i) = 0 ↔ ∀ i, f (z i) = 0 := by
  classical
  constructor
  · intro h i
    by_contra hn
    have hp := weighted_source_positive f z ⟨i, hn⟩
    rw [h, map_zero] at hp
    exact (lt_irrefl (0 : ℚ)) hp
  · intro h
    simp [h]

/-- Weighted trace is the image of an actual rational native source
combination, not merely a cohomological vector manufactured after
taking periods. -/
theorem native_weighted_source {ι N V : Type*} [Fintype ι]
    [AddCommGroup N] [Module ℚ N] [AddCommGroup V] [Module ℚ V]
    (cl : N →ₗ[ℚ] V) (f : V →ₗ[ℚ] ℚ) (Z : ι → N)
    (h : ∃ i, f (cl (Z i)) ≠ 0) :
    ∃ Z' : N, 0 < f (cl Z') := by
  classical
  refine ⟨∑ i, f (cl (Z i)) • Z i, ?_⟩
  have heq : cl (∑ i, f (cl (Z i)) • Z i) =
      ∑ i, f (cl (Z i)) • cl (Z i) := by
    simp only [map_sum, map_smul]
  rw [heq]
  exact weighted_source_positive f (fun i => cl (Z i)) h

/-- The actual Gram map, from the algebraic dual to the source space.
No finite-dimensional assumption is needed beyond the finite source frame. -/
def gramOperator {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℚ V] (z : ι → V) :
    Module.Dual ℚ V →ₗ[ℚ] V where
  toFun f := ∑ i, f (z i) • z i
  map_add' f g := by
    classical
    simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    classical
    simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum, smul_smul]

/-- No source channel present in the frame is lost under Gram trace.
The range is exactly the span of the given physical source classes,
including rank-deficient and empty frames. -/
theorem gram_range_eq_span {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℚ V] (z : ι → V) :
    LinearMap.range (gramOperator z) = Submodule.span ℚ (Set.range z) := by
  classical
  apply le_antisymm
  · rintro x ⟨f, rfl⟩
    change (∑ i, f (z i) • z i) ∈ Submodule.span ℚ (Set.range z)
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro x hx
    by_contra hn
    obtain ⟨f, hfx, hmap⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have hkill (y : V) (hy : y ∈ LinearMap.range (gramOperator z)) :
        f y = 0 := by
      have hmem : f y ∈ (LinearMap.range (gramOperator z)).map f :=
        ⟨y, hy, rfl⟩
      rw [hmap] at hmem
      exact (Submodule.mem_bot ℚ).mp hmem
    have hzero : f (gramOperator z f) = 0 := hkill _ ⟨f, rfl⟩
    have hall : ∀ i, f (z i) = 0 := by
      intro i
      by_contra hi
      have hp := weighted_source_positive f z ⟨i, hi⟩
      change 0 < f (gramOperator z f) at hp
      rw [hzero] at hp
      exact (lt_irrefl (0 : ℚ)) hp
    have hspan : Submodule.span ℚ (Set.range z) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro y ⟨i, rfl⟩
      exact hall i
    exact hfx (hspan hx)

/-- A Gram trace can only recover native source classes. It cannot
create a new direction outside the native cycle-class range. -/
theorem gram_range_le_native {ι N V : Type*} [Fintype ι]
    [AddCommGroup N] [Module ℚ N] [AddCommGroup V] [Module ℚ V]
    (cl : N →ₗ[ℚ] V) (Z : ι → N) :
    LinearMap.range (gramOperator (fun i => cl (Z i))) ≤ LinearMap.range cl := by
  rw [gram_range_eq_span]
  apply Submodule.span_le.mpr
  rintro y ⟨i, rfl⟩
  exact ⟨Z i, rfl⟩

/-- The linear part of graph-trace source descent. The actual source and
the period-zero geometric support error are inputs. -/
theorem detector_of_trace_mod_zero_period
    {NX NY VX VY : Type*}
    [AddCommGroup NX] [Module ℚ NX] [AddCommGroup NY] [Module ℚ NY]
    [AddCommGroup VX] [Module ℚ VX] [AddCommGroup VY] [Module ℚ VY]
    (clX : NX →ₗ[ℚ] VX) (clY : NY →ₗ[ℚ] VY)
    (nativePush : NY →ₗ[ℚ] NX) (bettiPush : VY →ₗ[ℚ] VX)
    (beta : VY) (alpha err : VX) (degree : ℚ) (period : VX →ₗ[ℚ] ℚ)
    (hcompat : ∀ z, clX (nativePush z) = bettiPush (clY z))
    (hsource : ∃ z, clY z = beta)
    (htrace : bettiPush beta = degree • alpha + err)
    (hdegree : degree ≠ 0) (hperiod : period alpha ≠ 0)
    (herr : period err = 0) :
    ∃ z, period (clX z) ≠ 0 := by
  obtain ⟨z, hz⟩ := hsource
  refine ⟨nativePush z, ?_⟩
  rw [hcompat, hz, htrace, map_add, map_smul, herr, add_zero, smul_eq_mul]
  exact mul_ne_zero hdegree hperiod

/-- Once the geometric support error itself has an actual cycle, the
degree-normalized graph trace returns the exact original class. -/
theorem exact_source_of_trace_and_supported_source
    {NX NY VX VY : Type*}
    [AddCommGroup NX] [Module ℚ NX] [AddCommGroup NY] [Module ℚ NY]
    [AddCommGroup VX] [Module ℚ VX] [AddCommGroup VY] [Module ℚ VY]
    (clX : NX →ₗ[ℚ] VX) (clY : NY →ₗ[ℚ] VY)
    (nativePush : NY →ₗ[ℚ] NX) (bettiPush : VY →ₗ[ℚ] VX)
    (beta : VY) (alpha err : VX) (degree : ℚ)
    (hcompat : ∀ z, clX (nativePush z) = bettiPush (clY z))
    (hsource : ∃ z, clY z = beta) (herr : ∃ z, clX z = err)
    (htrace : bettiPush beta = degree • alpha + err)
    (hdegree : degree ≠ 0) :
    ∃ z, clX z = alpha := by
  obtain ⟨z, hz⟩ := hsource
  obtain ⟨w, hw⟩ := herr
  refine ⟨degree⁻¹ • (nativePush z - w), ?_⟩
  rw [map_smul, map_sub, hcompat, hz, htrace, hw, add_sub_cancel_right,
    smul_smul, inv_mul_cancel₀ hdegree, one_smul]

#print axioms detector_of_trace_mod_zero_period
#print axioms exact_source_of_trace_and_supported_source

#print axioms gram_range_eq_span
#print axioms gram_range_le_native
#print axioms sum_squares_positive
#print axioms weighted_source_readout
#print axioms weighted_source_positive
#print axioms gram_kernel_iff
#print axioms native_weighted_source

end GSTRelativeGramTrace
