/-
GLMPairD.lean — GLM-PROPOSED, unchecked (worker W2-D-build, Wave 2, Pair D).

Typed against the repository's actual definitions. The imports are repository root modules;
checking them requires the repository's pinned Lean/Mathlib toolchain, which this worker was
not permitted to run. EVERY declaration below is GLM-PROPOSED: none is a statement of the
owner. The file contains no proof placeholder, no kernel-bridging tactic, no native decision
procedure, no new postulate, no changed target, no image-defined target and no renamed
completeness premise. The target `GSTHodgeProofSpine.GSTHypothesis` is not
redefined, restated or replaced; §4 proves one equivalence ABOUT it and introduces no
new target.

Question answered (W2-D-build.md): in the division / graph-transport / N-hole route, is the
correspondence word independent of the target (X, p), and does any N-hole "discharge"
produce a cycle on the original X?

The Lean-exact facts behind that answer:

* §1 `collision_hypotheses_force_top` — the hypothesis set of
  `GSTOwnerExoticGluing.source_birth_of_interface_collision` (the retraction `hδ`, the
  source stability `hr`, the gluing equation `hglue`, the surjective return `hreturn`, the
  width `hwidth`) already forces the algebraic-source subspace `U` of the abstract target
  chart to be everything (`U = ⊤`). The exotic N-hole birth does not add a cycle to a chart
  that lacks one: its hypotheses already contain the chart-level Hodge statement.
* §2 `chartRead_surjective_iff` — the conclusion `Function.Surjective (chartRead s κ)` of
  the division landing (`GSTHZColumnsDivision.owner_native_source_landing_of_division`) is
  a statement about hole coordinates alone: it is equivalent to `∀ i, κ i ≠ 0`.
* §3 `frame_fold_pow_apply`, `frame_fold_pow_mem`, `bettiFold_pow_cl`,
  `le_range_cl_of_cyclic_frame_fold` — the all-N-hole frame fold
  (`GSTHodgeWaveAllNGeometricLanding.GeometricWaveFrame.nativeFold`) has the
  target-independent eigenvalues `2 + channelShift s i`, its native orbit never leaves the
  span of the supplied frame atoms, its Betti orbit is the image under `cl` of the native
  orbit, and a cyclic frame-fold orbit forces the fibre it spans into `range cl`. For this
  fold, cyclicity IS the Hodge statement at the chart.
* §4 `GSTHypothesis_iff_word_function_first` — as a proposition, the target is equivalent to
  a "word function chosen before every target" form (by choice). So the owner's requirement
  of ONE word before the targets cannot be a quantifier-order distinction; its content is
  the CONSTRUCTION of the word from free data, which this file does not supply.
-/
import GSTHodgeProofSpine
import GSTOwnerExoticGluing
import GSTHZColumnsDivision
import GSTHodgeWaveAllNGeometricLanding

namespace GLMPairD

/-! ## §1 The exotic collision hypotheses already force the chart statement -/

section Collision

variable {X Y K I : Type*} [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] [AddCommGroup K] [Module ℚ K]
  [Fintype I] [DecidableEq I]

/-- GLM-PROPOSED. Applied at every point of the abstract target chart, the collision
theorem's conclusion `x ∈ U` holds for all `x`; hence `U = ⊤`. -/
theorem collision_hypotheses_force_top
    [FiniteDimensional ℚ Y] [FiniteDimensional ℚ K]
    (U : Submodule ℚ X) (W : Submodule ℚ Y)
    (e : I → X →ₗ[ℚ] Y) (r : I → Y →ₗ[ℚ] X)
    (hr : ∀ i, W ≤ U.comap (r i))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (F E : Y →ₗ[ℚ] Y) (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (hF : ∀ y, F y ∈ W)
    (hglue : ∀ y, y - E y = F y + B (C y))
    (hreturn : Function.Surjective ((LinearMap.id : Y →ₗ[ℚ] Y) - E))
    (hwidth : Module.finrank ℚ K < Fintype.card I) :
    U = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨c, i, z, -, -, -, -, hx⟩ :=
    GSTOwnerExoticGluing.source_birth_of_interface_collision U W e r hr hδ F E B C
      hF hglue hreturn hwidth x
  exact hx

end Collision

/-! ## §2 The division landing's conclusion is a statement about the gate alone -/

section ChartRead

/-- GLM-PROPOSED. `chartRead s κ c i = κ i * c i`
(`GSTHZColumnsDivision.chartRead_apply`), so its surjectivity on hole coordinates is
exactly the non-vanishing of every navigation constant. -/
theorem chartRead_surjective_iff (s : GSTNCohomology.NShape) (κ : Fin s.holes → ℚ) :
    Function.Surjective (GSTHZColumnsDivision.chartRead s κ) ↔ ∀ i, κ i ≠ 0 := by
  constructor
  · intro h i
    obtain ⟨c, hc⟩ := h (GSTNCohomologyV3.independentHoleBasis s i)
    have hi : GSTNCohomologyV3.independentHoleBasis s i i = (1 : ℚ) := by
      simp [GSTNCohomologyV3.independentHoleBasis]
    have hci := congrArg (fun v : GSTNCohomologyV3.HoleCoordinates s => v i) hc
    rw [GSTHZColumnsDivision.chartRead_apply s κ c i, hi] at hci
    intro h0
    rw [h0] at hci
    simp at hci
  · intro h y
    refine ⟨fun i => (κ i)⁻¹ * y i, ?_⟩
    funext i
    rw [GSTHZColumnsDivision.chartRead_apply s κ _ i, ← mul_assoc, mul_inv_cancel₀ (h i), one_mul]

end ChartRead

/-! ## §3 The all-N-hole frame fold: target-independent eigenvalues, frame-bound orbit -/

section Frame

variable {A B : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]

/-- GLM-PROPOSED. The `k`-th iterate of the frame fold on a frame combination is the frame
combination with coefficients `(2 + channelShift s i)^k * x i`. The eigenvalues depend only
on the N-shape's channel labels, never on the target. -/
theorem frame_fold_pow_apply
    {s : GSTNCohomology.NShape} {cl : A →ₗ[ℚ] B}
    (F : GSTHodgeWaveAllNGeometricLanding.GeometricWaveFrame s cl)
    (x : Fin s.holes → ℚ) (k : ℕ) :
    (F.nativeFold ^ k) (F.nativeCombination x) =
      F.nativeCombination
        (fun i => (2 + GSTGraphV2WaveNShapeCompiler.channelShift s i) ^ k * x i) := by
  induction k with
  | zero =>
      have h : (fun i => (2 + GSTGraphV2WaveNShapeCompiler.channelShift s i) ^ (0 : ℕ) * x i)
          = x := by
        funext i
        simp
      rw [h]
      simp [pow_zero, Module.End.one_apply]
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      show F.nativeCombination
          (GSTHodgeWaveAllNHoleReadout.coefficientFold s
            (F.nativeCoordinates (F.nativeCombination
              (fun i => (2 + GSTGraphV2WaveNShapeCompiler.channelShift s i) ^ k * x i)))) = _
      rw [F.nativeCoordinates_nativeCombination]
      have hf : GSTHodgeWaveAllNHoleReadout.coefficientFold s
          (fun i => (2 + GSTGraphV2WaveNShapeCompiler.channelShift s i) ^ k * x i)
          = (fun i => (2 + GSTGraphV2WaveNShapeCompiler.channelShift s i) ^ (k + 1) * x i) := by
        funext i
        show (2 + GSTGraphV2WaveNShapeCompiler.channelShift s i) *
            ((2 + GSTGraphV2WaveNShapeCompiler.channelShift s i) ^ k * x i) = _
        rw [pow_succ']
        ring
      rw [hf]

/-- GLM-PROPOSED. Every frame-fold iterate of a frame combination is again a frame
combination: the native orbit is confined to the span of the supplied atoms. -/
theorem frame_fold_pow_mem
    {s : GSTNCohomology.NShape} {cl : A →ₗ[ℚ] B}
    (F : GSTHodgeWaveAllNGeometricLanding.GeometricWaveFrame s cl)
    (x : Fin s.holes → ℚ) (k : ℕ) :
    (F.nativeFold ^ k) (F.nativeCombination x) ∈ LinearMap.range F.nativeCombination := by
  induction k with
  | zero =>
      have h : F.nativeCombination x ∈ LinearMap.range F.nativeCombination := ⟨x, rfl⟩
      simpa [pow_zero, Module.End.one_apply] using h
  | succ k ih =>
      obtain ⟨w, hw⟩ := LinearMap.mem_range.mp ih
      rw [pow_succ', Module.End.mul_apply, ← hw]
      exact LinearMap.mem_range.mpr
        ⟨GSTHodgeWaveAllNHoleReadout.coefficientFold s
          (F.nativeCoordinates (F.nativeCombination w)), rfl⟩

/-- GLM-PROPOSED. The Betti orbit of a class under `bettiFold` is the image under `cl` of
the native orbit (`GSTHodgeWaveAllNGeometricLanding.GeometricWaveFrame.nativeFold_cycleClass_square`). -/
theorem bettiFold_pow_cl
    {s : GSTNCohomology.NShape} {cl : A →ₗ[ℚ] B}
    (F : GSTHodgeWaveAllNGeometricLanding.GeometricWaveFrame s cl)
    (z : A) (k : ℕ) :
    (F.bettiFold ^ k) (cl z) = cl ((F.nativeFold ^ k) z) := by
  induction k with
  | zero => simp [pow_zero, Module.End.one_apply]
  | succ k ih =>
      have h1 : (F.bettiFold ^ (k + 1)) (cl z) = F.bettiFold ((F.bettiFold ^ k) (cl z)) := by
        rw [pow_succ', Module.End.mul_apply]
      have h2 : (F.nativeFold ^ (k + 1)) z = F.nativeFold ((F.nativeFold ^ k) z) := by
        rw [pow_succ', Module.End.mul_apply]
      rw [h1, ih, ← F.nativeFold_cycleClass, ← h2]

/-- GLM-PROPOSED. If the classes of the native orbit of ONE frame-fold from ONE frame
combination span a Betti fibre `Fib`, then `Fib` already lies in `range cl`: for the frame
fold, cyclicity is the Hodge statement at the chart. -/
theorem le_range_cl_of_cyclic_frame_fold
    {s : GSTNCohomology.NShape} {cl : A →ₗ[ℚ] B}
    (F : GSTHodgeWaveAllNGeometricLanding.GeometricWaveFrame s cl)
    (x : Fin s.holes → ℚ) (Fib : Submodule ℚ B)
    (hspan : Fib ≤ Submodule.span ℚ
      (Set.range (fun k : ℕ => cl ((F.nativeFold ^ k) (F.nativeCombination x))))) :
    Fib ≤ LinearMap.range cl := by
  have hmem : ∀ w : Fin s.holes → ℚ, cl (F.nativeCombination w) ∈ LinearMap.range cl := by
    intro w
    show cl (∑ i, w i • F.atom i) ∈ LinearMap.range cl
    rw [map_sum]
    refine Submodule.sum_mem _ ?_
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (LinearMap.mem_range.mpr ⟨F.atom i, rfl⟩)
  refine hspan.trans ?_
  rw [Submodule.span_le]
  rintro v ⟨k, rfl⟩
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (frame_fold_pow_mem F x k)
  show cl ((F.nativeFold ^ k) (F.nativeCombination x)) ∈ ↑LinearMap.range cl
  rw [← hw]
  exact hmem w

end Frame

/-! ## §4 The target's quantifier structure, and what "word before target" can mean -/

section Target

open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
  GSTGeometricRealizationStage2G GSTClassicalHodgeFiberedCosmology
  GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
  GSTClassicalHodgeRealizedCorrespondenceKrylovFinale

/-- GLM-PROPOSED. The target `GSTHypothesis data` is `∀ V, ∀ p, ∃ C, C.IsKrylovCyclic`.
As a proposition it is equivalent to the form in which a word FUNCTION on all charts,
together with its Hodge-compatibility, is exhibited before the seeds. The forward direction
uses choice on the per-chart certificates. So "one word before all targets" is not a
quantifier-order distinction at the level of propositions; the owner's requirement is a
demand on how the word is CONSTRUCTED, not on the statement. This theorem supplies no
construction. -/
theorem GSTHypothesis_iff_word_function_first
    (data : GSTHodgeProofSpine.HodgeDataFamily) :
    GSTHodgeProofSpine.GSTHypothesis data ↔
      ∃ (word : (V : SmoothProjectiveComplexScheme) → (p : ℕ) →
            RealizedCorrespondenceWord V (data V) p)
        (hword : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ)
          (alpha : ClassicalHodgeFiber V (data V) p),
          (realizedWordPair (word V p)).cohomologyOperator alpha.1 ∈
            rationalHodgeSubspace ((data V).hodgeBigrading p)),
        ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
          ∃ (Z : codimensionCycles V.X p)
            (hZ : (data V).cycleClass p Z ∈
              rationalHodgeSubspace ((data V).hodgeBigrading p)),
            (⟨word V p, hword V p, Z, hZ⟩ :
              RealizedCorrespondenceKrylovCertificate V (data V) p).IsKrylovCyclic := by
  constructor
  · intro h
    have h' : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
        ∃ C : RealizedCorrespondenceKrylovCertificate V (data V) p, C.IsKrylovCyclic := h
    choose C hcyc using h'
    exact ⟨fun V p => (C V p).word,
      fun V p alpha => (C V p).word_hodge alpha,
      fun V p => ⟨(C V p).seedCycle, (C V p).seed_hodge, hcyc V p⟩⟩
  · intro h V p
    obtain ⟨word, hword, hseed⟩ := h
    obtain ⟨Z, hZ, hcyc⟩ := hseed V p
    exact ⟨⟨word V p, hword V p, Z, hZ⟩, hcyc⟩

end Target

end GLMPairD
