/-
GLMPairC.lean — GLM-PROPOSED, unchecked (worker W2-C-BUILD, Wave 2, Pair C).

Typed against the repository's actual definitions. The imports below are repository root
modules; checking them requires the repository's pinned Lean/Mathlib toolchain, which this
worker was not permitted to run. Every declaration in this file is GLM-PROPOSED: none of
them is a statement of the owner. There is no `sorry`, `admit`, `native_decide`, axiom,
changed target, image-defined target or renamed completeness premise. The target
`GSTHodgeProofSpine.GSTHypothesis` is not redefined or restated here.

Question answered (W2-C-build.md §3): does the Čech / normal-chart cone
(GSTNativeCechNormalChartExact … GSTNativeGlobalOrientationCocycle) CONSTRUCT a native
algebraic cycle on the original X whose class is a given Hodge class?

Answer, made Lean-exact: NO, and no theorem of that cone can. Every theorem of the cone is
a statement about a bare topological space `X : TopCat.{0}` (an open cover, a closed
support, normal charts into `T × (Fin m → ℝ)`, singular chains, singular cocycles). No file
of the cone mentions `HodgeBigradedBettiData`, `codimensionCycles`, `cycleClass` or
`RealizedCorrespondenceKrylovCertificate`. The cycle-class map is a FIELD of
`HodgeBigradedBettiData` (GSTGeometricRealizationStage2G.lean:134-137) that is not
determined by the analytification's topological space. Below, two Hodge data on the same
`V` with identical analytification and identical Hodge bigrading are exhibited — `H`
itself and the zero-cycle-class datum `zeroDatum H` — and it is proved that:

* `zeroDatum_range`                       : the zero datum's cycle-class range is `⊥`;
* `zeroDatum_birth_iff_zero`              : for it, "a native cycle with class alpha exists"
                                           is equivalent to "alpha = 0";
* `space_only_premise_forces_trivial_fibre` : ANY premise `P` about the bare space that
                                           implied per-weight surjectivity of the cycle-class
                                           map uniformly for all Hodge data with that space
                                           would force the rational Hodge fibre to be trivial.
                                           (Every cone theorem is such a `P` after its cover,
                                           support and normal-bank parameters are closed
                                           existentially.) For a positive-dimensional
                                           smooth projective `V` the fibre is nontrivial, so
                                           no such premise exists: the cone's exactness
                                           transports nothing into `range (cycleClass)`.
-/
import GSTHodgeProofSpine
import GSTGeometricRealizationStage2G
import GSTGeometricRealizationStage2F
import GSTProjectiveOverC

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G GSTClassicalHodgeExactClayStatement

namespace GLMPairC

variable {V : SmoothProjectiveComplexScheme}

/-- GLM-PROPOSED: the Hodge datum on the same `V` whose cycle-class map is identically
zero, with the identical analytification and the identical Hodge bigrading. The owner
names this datum as a refuted G0 candidate
(`GSTCanonicalGenuineFamily.lean:248-250`, `noOrbitLawForZeroCycleClass`); here it serves
only as a witness that the cycle-class field is independent of the topological space.
`noncomputable`: `codimensionCycles` is the owner's noncomputable module. -/
noncomputable def zeroDatum (H : HodgeBigradedBettiData V) : HodgeBigradedBettiData V where
  analytification := H.analytification
  hodgeBigrading := H.hodgeBigrading
  cycleClass := fun p => 0

/-- GLM-PROPOSED: the zero datum has the very same analytification (definitionally). -/
theorem zeroDatum_analytification (H : HodgeBigradedBettiData V) :
    (zeroDatum H).analytification = H.analytification := rfl

/-- GLM-PROPOSED: the zero datum has the very same Hodge bigrading (definitionally), hence
the same rational Hodge subspace `rationalHodgeSubspace (H.hodgeBigrading p)` at every p. -/
theorem zeroDatum_hodgeBigrading (H : HodgeBigradedBettiData V) :
    (zeroDatum H).hodgeBigrading = H.hodgeBigrading := rfl

/-- GLM-PROPOSED: the only field on which the two data differ. -/
theorem zeroDatum_cycleClass (H : HodgeBigradedBettiData V) (p : ℕ) :
    (zeroDatum H).cycleClass p = 0 := rfl

/-- GLM-PROPOSED: the zero datum has the same singular chain complex, the same singular
cohomology and the same rational Hodge subspace as `H`; its cycle-class range is `⊥`. -/
theorem zeroDatum_range (H : HodgeBigradedBettiData V) (p : ℕ) :
    LinearMap.range ((zeroDatum H).cycleClass p) = ⊥ := by
  rw [zeroDatum_cycleClass, LinearMap.range_zero]

/-- GLM-PROPOSED: the zero datum's cycle class of every native cycle is zero. -/
theorem zeroDatum_apply (H : HodgeBigradedBettiData V) (p : ℕ)
    (Z : codimensionCycles V.X p) :
    (zeroDatum H).cycleClass p Z = 0 :=
  LinearMap.congr_fun (zeroDatum_cycleClass H p) Z

/-- GLM-PROPOSED: for the zero datum, "a native codimension-p cycle with class alpha
exists" is equivalent to "alpha is zero". -/
theorem zeroDatum_birth_iff_zero (H : HodgeBigradedBettiData V) (p : ℕ)
    (alpha : RationalSingularCohomology H.analytification (2 * p)) :
    (∃ Z : codimensionCycles V.X p, (zeroDatum H).cycleClass p Z = alpha) ↔ alpha = 0 := by
  constructor
  · rintro ⟨Z, hZ⟩
    rw [zeroDatum_apply] at hZ
    exact hZ.symm
  · intro h
    refine ⟨0, ?_⟩
    rw [zeroDatum_apply]
    exact h.symm

/-- GLM-PROPOSED (no birth from the space alone). Let `P` be ANY property of the bare
topological space (the analytification's space lives in `TopCat`, universe 0). If `P`
holds of the analytification of `H`, and if from `P` one could derive — uniformly for
every Hodge datum `Q` on the same `V` with the same analytification — the per-weight
surjectivity
`rationalHodgeSubspace (Q.hodgeBigrading p) ≤ LinearMap.range (Q.cycleClass p)`, then the
rational Hodge fibre of `H` at `p` is trivial. A derivation that inspects `Q.cycleClass`
is not a consequence of the Čech / normal-chart cone: no file of that cone mentions the
cycle-class map. -/
theorem space_only_premise_forces_trivial_fibre
    (P : TopCat → Prop) (H : HodgeBigradedBettiData V) (p : ℕ)
    (hP : P H.analytification.space)
    (himp : ∀ Q : HodgeBigradedBettiData V, Q.analytification = H.analytification →
        P Q.analytification.space →
        rationalHodgeSubspace (Q.hodgeBigrading p) ≤ LinearMap.range (Q.cycleClass p)) :
    rationalHodgeSubspace (H.hodgeBigrading p) = ⊥ := by
  have hP0 : P (zeroDatum H).analytification.space := by
    rw [zeroDatum_analytification]
    exact hP
  have hle := himp (zeroDatum H) (zeroDatum_analytification H) hP0
  rw [zeroDatum_hodgeBigrading, zeroDatum_cycleClass, LinearMap.range_zero] at hle
  exact le_antisymm hle bot_le

/-- GLM-PROPOSED: the same fact in the elementwise vocabulary of
`EveryHodgeClassIsRationalAlgebraic`. The zero datum satisfies the elementwise Hodge
statement at `p` exactly when the rational Hodge fibre at `p` is trivial. -/
theorem zeroDatum_algebraic_iff_trivial (H : HodgeBigradedBettiData V) (p : ℕ) :
    (∀ alpha : RationalSingularCohomology H.analytification (2 * p),
        alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
          ∃ Z : codimensionCycles V.X p, (zeroDatum H).cycleClass p Z = alpha) ↔
      rationalHodgeSubspace (H.hodgeBigrading p) = ⊥ := by
  constructor
  · intro h
    have hle : rationalHodgeSubspace ((zeroDatum H).hodgeBigrading p) ≤
        LinearMap.range ((zeroDatum H).cycleClass p) := by
      intro alpha halpha
      exact LinearMap.mem_range.mpr
        ⟨Classical.choose (h alpha halpha), Classical.choose_spec (h alpha halpha)⟩
    rw [zeroDatum_hodgeBigrading, zeroDatum_cycleClass, LinearMap.range_zero] at hle
    exact le_antisymm hle bot_le
  · intro h alpha halpha
    have hmem : alpha ∈ (⊥ : Submodule ℚ (RationalSingularCohomology H.analytification (2 * p))) := by
      rw [← h]
      exact halpha
    have h0 : alpha = 0 := by
      simpa using hmem
    refine ⟨0, ?_⟩
    rw [zeroDatum_cycleClass, LinearMap.zero_apply]
    exact h0.symm

end GLMPairC
