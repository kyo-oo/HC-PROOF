import GSTNativeActualPulseRange
import GSTGeometricRealizationStage2G

/-! Actual Quanta-Flux Source Law over genuine homogeneous Jacobian pulses.
This independent native source-law layer avoids the giant former proof spine.
The logical separation lemma is the owner's quotient-coordinate argument
from GSTClassicalHodgeAtomicAnnihilator; this module does not assume or prove
the existence of an arbitrary Hodge source. -/
noncomputable section
namespace GSTNativeActualQFSL
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTNativeActualPulseRange
universe u

theorem separating_read {M : Type u} [AddCommGroup M] [Module ℚ M]
    (W : Submodule ℚ M) (x : M) (hx : x ∉ W) :
    ∃ q : M →ₗ[ℚ] ℚ, (∀ w ∈ W, q w = 0) ∧ q x ≠ 0 := by
  let Q := M ⧸ W
  let z : Q := Submodule.Quotient.mk x
  have hz : z ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero W).mp h)
  let b := Module.Free.chooseBasis ℚ Q
  have hr : b.repr z ≠ 0 := fun h => hz (b.repr.injective (by simpa using h))
  have hs : (b.repr z).support.Nonempty := Finsupp.support_nonempty_iff.mpr hr
  let i := hs.choose
  have hi : (b.repr z) i ≠ 0 := Finsupp.mem_support_iff.mp hs.choose_spec
  let coord : Q →ₗ[ℚ] ℚ := (Finsupp.lapply i).comp b.repr.toLinearMap
  let q : M →ₗ[ℚ] ℚ := coord.comp (Submodule.mkQ W)
  refine ⟨q,?_,?_⟩
  · intro w hw
    change coord (Submodule.mkQ W w) = 0
    have h0 : W.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
    rw [h0]
    exact coord.map_zero
  · change coord z ≠ 0
    simpa [coord,z,i] using hi

variable {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V)

/-- Exact native source law: every rational detector of a Hodge direction
hits an independently authenticated actual global pulse on the original X. -/
def QFSL : Prop :=
  ∀ (p : ℕ) (q : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (a : RationalSingularCohomology H.analytification (2*p)),
    a ∈ rationalHodgeSubspace (H.hodgeBigrading p) → q a ≠ 0 →
    ∃ Z ∈ pulseSet V p, q (H.cycleClass p Z) ≠ 0

/-- No Hodge surjectivity is asserted. This is the exact logical relation
between the genuine pulse source theorem and the honest Hodge statement,
now using the verified geometric atom encoder for the converse. -/
theorem source_iff_hodge : QFSL H ↔ BigradedBettiHodgeStatement V H := by
  constructor
  · intro h p a ha
    by_contra hnot
    obtain ⟨q,hkill,hsee⟩ := separating_read (LinearMap.range (H.cycleClass p)) a hnot
    obtain ⟨Z,_,hz⟩ := h p q a ha hsee
    exact hz (hkill _ ⟨Z,rfl⟩)
  · intro h p q a ha hsee
    by_contra hno
    have hzero : ∀ Z ∈ pulseSet V p, q (H.cycleClass p Z) = 0 := by
      intro Z hZ
      by_contra hz
      exact hno ⟨Z,hZ,hz⟩
    have hk : Submodule.span ℚ ((H.cycleClass p) '' pulseSet V p) ≤ LinearMap.ker q := by
      apply Submodule.span_le.mpr
      rintro _ ⟨Z,hZ,rfl⟩
      exact hzero Z hZ
    have hm := h p ha
    rw [actual_pulse_range_eq V p (H.cycleClass p)] at hm
    exact hsee (hk hm)

theorem actual_q_hit_iff_atom_hit (p : ℕ)
    (q : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ) :
    (∃ Z ∈ pulseSet V p, q (H.cycleClass p Z) ≠ 0) ↔
    (∃ x : GSTNativeCodimensionCyclePresentation.CodimensionPoint V.X p,
      q (H.cycleClass p (GSTNativeCodimensionCyclePresentation.codimensionPointCycle V.X p x)) ≠ 0) := by
  constructor
  · rintro ⟨Z,hZ,hq⟩
    by_contra hno
    letI : CompactSpace V.X := GSTCompactNativeCyclePresentation.smoothProjectiveCompactSpace V
    rw [← packet_roundtrip V p Z, GSTNativeCodimensionCyclePresentation.linearMap_realizeFiniteCodimensionPresentation] at hq
    apply hq
    unfold Finsupp.sum
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro x hx
    have hx0 : q (H.cycleClass p (GSTNativeCodimensionCyclePresentation.codimensionPointCycle V.X p x)) = 0 := by
      by_contra hn
      exact hno ⟨x,hn⟩
    simp [hx0]
  · rintro ⟨x,hx⟩
    exact ⟨_,genuine_atom_mem V p x,hx⟩

/-- Exact universal modus-ponens bridge, with the converse kept explicit.
The source proposition uses certified global pulses but does not declare that
a prescribed arbitrary q is already detected. -/
theorem universal_source_iff_stage2g
    (D : (V : SmoothProjectiveComplexScheme) → HodgeBigradedBettiData V) :
    (∀ V, QFSL (D V)) ↔ (∀ V, BigradedBettiHodgeStatement V (D V)) := by
  constructor
  · intro h V
    exact (source_iff_hodge (D V)).mp (h V)
  · intro h V
    exact (source_iff_hodge (D V)).mpr (h V)

#print axioms universal_source_iff_stage2g
#print axioms source_iff_hodge
#print axioms actual_q_hit_iff_atom_hit
end GSTNativeActualQFSL
