import GSTNativeWorldtraceSourceReturn
import GSTHodgeProofSpine
import GSTHodgeOrbitFrontier
import GSTNativeCurvaturePath

/-!
# Native GST Worldtrace orbit landing

This adapter uses the exact unchanged single-fold certificate, its actual
native orbit, and the original owner's finite ternary source return. A
genuine modular orbit frame suffices for the original spanning claim;
neither an invented fold nor a new hypothesis definition is supplied.
-/

noncomputable section

open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTNativeWorldtraceSourceReturn

namespace GSTNativeWorldtraceCurvature

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]

/-- True modulo-three equality in the basis's integral address lattice. -/
def SameDigit (b : Module.Basis ι ℚ M) (x y : M) : Prop :=
  ∃ d : ι → ℤ, x = y + (3 : ℚ) • decode b d

/-- The same integral carries must also be transported by the actual fold. -/
def PreservesCarry (b : Module.Basis ι ℚ M) (T : Module.End ℚ M) : Prop :=
  ∀ d : ι → ℤ, ∃ e : ι → ℤ, T (decode b d) = decode b e

theorem decode_add (b : Module.Basis ι ℚ M) (a d : ι → ℤ) :
    decode b (fun i => a i + d i) = decode b a + decode b d := by
  unfold decode
  simp only [Int.cast_add, add_smul, Finset.sum_add_distrib]

theorem sameDigit_refl (b : Module.Basis ι ℚ M) (x : M) : SameDigit b x x := by
  exact ⟨fun _ => 0, by simp [decode]⟩

theorem sameDigit_trans (b : Module.Basis ι ℚ M) {x y z : M}
    (hxy : SameDigit b x y) (hyz : SameDigit b y z) : SameDigit b x z := by
  obtain ⟨d, hd⟩ := hxy
  obtain ⟨e, he⟩ := hyz
  refine ⟨fun i => e i + d i, ?_⟩
  rw [hd, he, decode_add, smul_add]
  abel

theorem sameDigit_add (b : Module.Basis ι ℚ M) {x y z w : M}
    (hxy : SameDigit b x y) (hzw : SameDigit b z w) :
    SameDigit b (x + z) (y + w) := by
  obtain ⟨d, hd⟩ := hxy
  obtain ⟨e, he⟩ := hzw
  refine ⟨fun i => d i + e i, ?_⟩
  rw [hd, he, decode_add, smul_add]
  abel

theorem sameDigit_map (b : Module.Basis ι ℚ M) (T : Module.End ℚ M)
    (hT : PreservesCarry b T) {x y : M} (hxy : SameDigit b x y) :
    SameDigit b (T x) (T y) := by
  obtain ⟨d, hd⟩ := hxy
  obtain ⟨e, he⟩ := hT d
  exact ⟨e, by rw [hd, map_add, map_smul, he]⟩

/-- Owner N-hole curvature carries with unit radix gap. Arbitrary
integer carry errors are allowed at EVERY local equation, provided
that the SAME actual fold transports the genuine address lattice. -/
theorem worldtrace_curvature_carry
    (b : Module.Basis ι ℚ M) (T : Module.End ℚ M) (hT : PreservesCarry b T)
    (seed : M) (v : ℕ → M) (r : ℕ)
    (hzero : v 0 = 0) (hseed : SameDigit b seed (v 1))
    (hedge : ∀ k, k < r → SameDigit b (T (v (k + 1)) + v k) (v (k + 2))) :
    ∀ k, k ≤ r →
      SameDigit b (GSTNativeCurvaturePath.carry T (fun _ => 1) seed k).1 (v k) ∧
      SameDigit b (GSTNativeCurvaturePath.carry T (fun _ => 1) seed k).2 (v (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro _
    constructor
    · simpa [GSTNativeCurvaturePath.carry, hzero] using sameDigit_refl b (0 : M)
    · exact hseed
  | succ k ih =>
    intro hk
    obtain ⟨hp, hc⟩ := ih (by omega)
    constructor
    · exact hc
    · have h := sameDigit_add b (sameDigit_map b T hT hc) hp
      have h' := sameDigit_trans b h (hedge k (by omega))
      simpa [GSTNativeCurvaturePath.carry] using h'

/-- The same owner carry consists of finite linear combinations of
the seed and its iterates in every invariant native sector. -/
theorem unit_carry_mem
    (T : Module.End ℚ M) (seed : M) (U : Submodule ℚ M)
    (hs : seed ∈ U) (hT : ∀ x ∈ U, T x ∈ U) :
    ∀ k, (GSTNativeCurvaturePath.carry T (fun _ => 1) seed k).1 ∈ U ∧
      (GSTNativeCurvaturePath.carry T (fun _ => 1) seed k).2 ∈ U := by
  intro k
  induction k with
  | zero => exact ⟨U.zero_mem, hs⟩
  | succ k ih =>
    constructor
    · exact ih.2
    · simpa [GSTNativeCurvaturePath.carry] using U.add_mem (hT _ ih.2) ih.1

#print axioms worldtrace_curvature_carry
#print axioms unit_carry_mem

end GSTNativeWorldtraceCurvature

namespace GSTHodgeProofSpine

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
variable {p : ℕ}

/-- One actual orbit source per unit digit suffices. The corrections
may have arbitrarily large integral coordinates and need not tend to
zero in the usual topology. -/
theorem cyclic_of_native_worldtrace_unit_orbit
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℚ (ClassicalHodgeFiber V H p))
    (hunit : ∀ j : ι, ∃ y ∈ Submodule.span ℚ (Set.range C.hodgeOrbit),
      ∃ d : ι → ℤ, y = b j + (3 : ℚ) • decode b d) :
    C.IsKrylovCyclic := by
  let U := Submodule.span ℚ (Set.range C.hodgeOrbit)
  have hs : Function.Surjective U.subtype := by
    apply actual_source_of_unit_digit_sources U.subtype b
    intro j
    obtain ⟨y, hy, d, hd⟩ := hunit j
    exact ⟨⟨y, hy⟩, d, hd⟩
  apply top_unique
  intro x hx
  obtain ⟨u, hu⟩ := hs x
  change (u : ClassicalHodgeFiber V H p) = x at hu
  exact hu ▸ u.property

/-- The old orbit channels already attained by the SAME certificate
are removed first. Only unit digits in the true residual are needed. -/
theorem cyclic_of_native_worldtrace_residual_orbit
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (W : Submodule ℚ (ClassicalHodgeFiber V H p))
    (hW : W ≤ Submodule.span ℚ (Set.range C.hodgeOrbit))
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℚ (ClassicalHodgeFiber V H p ⧸ W))
    (hunit : ∀ j : ι, ∃ y ∈ Submodule.span ℚ (Set.range C.hodgeOrbit),
      ∃ d : ι → ℤ, W.mkQ y = b j + (3 : ℚ) • decode b d) :
    C.IsKrylovCyclic := by
  let U := Submodule.span ℚ (Set.range C.hodgeOrbit)
  have hW' : W ≤ LinearMap.range U.subtype := by
    intro x hx
    exact ⟨⟨x, hW hx⟩, rfl⟩
  have hs : Function.Surjective U.subtype := by
    apply actual_source_of_residual_unit_digit_sources U.subtype W hW' b
    intro j
    obtain ⟨y, hy, d, hd⟩ := hunit j
    exact ⟨⟨y, hy⟩, d, hd⟩
  apply top_unique
  intro x hx
  obtain ⟨u, hu⟩ := hs x
  change (u : ClassicalHodgeFiber V H p) = x at hu
  exact hu ▸ u.property

/-- Direct use of finitely many actual iterates of the same word.
No exact equality to chosen Hodge basis vectors is required. -/
theorem cyclic_of_native_worldtrace_iterates
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℚ (ClassicalHodgeFiber V H p))
    (hunit : ∀ j : ι, ∃ (k : ℕ) (d : ι → ℤ),
      C.hodgeOrbit k = b j + (3 : ℚ) • decode b d) :
    C.IsKrylovCyclic := by
  apply cyclic_of_native_worldtrace_unit_orbit C b
  intro j
  obtain ⟨k, d, hd⟩ := hunit j
  exact ⟨C.hodgeOrbit k, Submodule.subset_span ⟨k, rfl⟩, d, hd⟩

/-- A genuine original-X curvature path needs only the owner's
ternary readout equations at each edge, not exact prescribed
cohomological vectors. The exact same strict word is retained. -/
theorem cyclic_of_native_worldtrace_curvature
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (r : ℕ) (b : Module.Basis (Fin (r+1)) ℚ (ClassicalHodgeFiber V H p))
    (v : ℕ → ClassicalHodgeFiber V H p)
    (haddr : ∀ j : Fin (r+1), v (j.val + 1) = b j)
    (hzero : v 0 = 0)
    (hT : GSTNativeWorldtraceCurvature.PreservesCarry b C.hodgeOperator)
    (hseed : GSTNativeWorldtraceCurvature.SameDigit b C.seed (v 1))
    (hedge : ∀ k, k < r → GSTNativeWorldtraceCurvature.SameDigit b
      (C.hodgeOperator (v (k + 1)) + v k) (v (k + 2))) :
    C.IsKrylovCyclic := by
  let U := Submodule.span ℚ (Set.range C.hodgeOrbit)
  have hs : C.seed ∈ U := Submodule.subset_span ⟨0, rfl⟩
  have hm : U.map C.hodgeOperator ≤ U := by
    change Submodule.map C.hodgeOperator (Submodule.span ℚ (Set.range C.hodgeOrbit)) ≤ U
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨n+1, rfl⟩
  have hstable : ∀ x ∈ U, C.hodgeOperator x ∈ U := fun x hx =>
    hm (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
  apply cyclic_of_native_worldtrace_unit_orbit C b
  intro j
  let y := (GSTNativeCurvaturePath.carry C.hodgeOperator (fun _ => 1) C.seed j.val).2
  have hy : y ∈ U :=
    (GSTNativeWorldtraceCurvature.unit_carry_mem C.hodgeOperator C.seed U hs hstable j.val).2
  have hh := (GSTNativeWorldtraceCurvature.worldtrace_curvature_carry b
    C.hodgeOperator hT C.seed v r hzero hseed hedge j.val (by omega)).2
  obtain ⟨d, hd⟩ := hh
  refine ⟨y, hy, d, ?_⟩
  change y = v (j.val+1) + (3 : ℚ) • decode b d at hd
  rw [haddr j] at hd
  exact hd

#print axioms cyclic_of_native_worldtrace_curvature

/-- Same original GST hypothesis, all weights and all X. The source
condition is on actual strict-word orbits, not abstract coordinate
vectors. The finite-digit criterion is sufficient, not a universal
construction of those strict words. -/
theorem GST_of_native_worldtrace_iterates
    (data : HodgeDataFamily)
    (h : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      ∃ (C : RealizedCorrespondenceKrylovCertificate V (data V) p)
        (n : ℕ) (b : Module.Basis (Fin n) ℚ (ClassicalHodgeFiber V (data V) p)),
      ∀ j : Fin n, ∃ (k : ℕ) (d : Fin n → ℤ),
        C.hodgeOrbit k = b j + (3 : ℚ) • decode b d) :
    GSTHypothesis data := by
  intro V p
  obtain ⟨C, n, b, hC⟩ := h V p
  exact ⟨C, cyclic_of_native_worldtrace_iterates C b hC⟩

#print axioms cyclic_of_native_worldtrace_unit_orbit
#print axioms cyclic_of_native_worldtrace_residual_orbit
#print axioms cyclic_of_native_worldtrace_iterates
#print axioms GST_of_native_worldtrace_iterates

end GSTHodgeProofSpine
