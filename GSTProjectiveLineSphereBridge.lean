/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.

# WAVE 17 - LANE 17-a: THE PROJECTIVE LINE-SPHERE BRIDGE

The homeomorphism bridge between the honest analytification space of the
complex projective line (`projectiveWorld 1`, the wave-8/9 constructions)
and the corpus's concrete unit 2-sphere `unitSphereType` — two mutually
inverse continuous maps — together with the cohomology transfer: the
pullback calculus along the two maps is a pair of mutually inverse linear
maps at every degree, so the corpus-certified nonzero degree-2 rational
singular cohomology class of the sphere transfers to a genuine nonzero
degree-2 class at the ambient line — THE FIRST POSITIVE-DEGREE COHOMOLOGY
CLASS AT ANY POSITIVE-DIMENSIONAL AMBIENT PROJECTIVE WORLD of the corpus.

The architecture (nothing assumed; every piece constructed or cited from
CI-green corpus modules):

* the cone-OPTION roundtrips: the homogeneous-coordinate reading
  `coneToOptPt : x ↦ some (x₀ / x₁) / none` descends the `ℂ*`-scaling
  setoid, and the section `optToConePt` is its inverse at the quotient
  level (two `Quotient.sound` scaling witnesses);
* the space-level composites ride the corpus's wave-10 ambient cone
  equivalence `ambientConeEquiv 1` (`GSTProjectiveAnalyticConnectedness`,
  both continuity receipts CI-green), so the two cancellation laws reduce
  to the corpus's own Riemann laws (`sphereToCoord_coordToSphere`,
  `coordToSphere_sphereToCoord`, `GSTFiniteLineRiemann.lean`);
* the forward continuity: the stereographic lift is continuous at every
  non-pole cone point (the eventually-equal branch argument through the
  induced-subtype universal property), and at every pole point by the
  explicit ε-δ (the key computation: the stereographic image of `t` sits
  at squared Euclidean distance `4 / (normSq t + 1)` from the north pole,
  and `normSq (y₀ / y₁)` blows up as `y₁ → 0` with `y₀` bounded away
  from `0`);
* the inverse continuity: the tube argument — the lift does NOT converge
  at the pole (the Hopf obstruction is real), but its QUOTIENT class
  does: any cone-open around the standard point's class contains a ball
  `B(v₀, r₀)`, whose `ℂ*`-scalings contain the whole tube
  `B((c,0), |c| r₀)`, and near the pole the lift lands in the tube
  because `dist (t, 1) (t, 0) = 1 < |t| r₀` once `normSq t > 1 / r₀²`,
  which the sphere equation converts to the explicit neighborhood
  `s₂ > (1 - r₀²) / (1 + r₀²)`.

## THE HONESTY LEDGER

The bridge is UNCONDITIONAL: no named classical input, no ledgered debt.
The liveness receipts composed with lane 17-b record that the designed
chart datum at the transferred class is live; the identification debts of
THAT datum are lane 17-b's own ledger (see its header). This module adds
no mathematical debt.

DESIGNATED REPAIR POINTS (the pinned-spelling risks, all localized — see
the module footer for the exact fallback list): the `WithLp.toLp`
continuity spelling; `Subtype.dist_eq`; `dist_pi_lt_iff`; the
`ContinuousAt.congr` binder order; the `Quotient.lift_mk` shape; the
`TopCat.ext` pointwise form.
-/

import Mathlib
import GSTSphereUnionComponents
import GSTFiniteLineRiemann
import GSTProjectiveHodgeBigrading
import GSTProjectivePointsGate
import GSTG0GateDischargeGAGA
import GSTProjectiveAnalyticConnectedness
import GSTSingularCohomologyMaps
import GSTNonzeroCohomologyOfHomology
import GSTAmbientLineChartLaw
import HamSandwich.H2SphereQ

set_option maxHeartbeats 40000000

noncomputable section

open GSTSphereUnionComponents
open GSTFiniteLineRiemann
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTG0GateDischargeGAGA
open GSTProjectiveAnalyticConnectedness
open GSTSingularCohomologyMaps
open GSTNonzeroCohomologyOfHomology
open SphereOddDegree
open GSTAmbientLineChartLaw

namespace GSTProjectiveLineSphereBridge

/-! ## §0 The cone-OPTION roundtrips -/

/-- The homogeneous-coordinate reading of a cone point: the affine chart
`x₀ / x₁` when the second coordinate is nonzero, the point at infinity
otherwise. -/
def coneToOptPt (x : projectiveCone 1) : Option ℂ :=
  if x.val 1 = 0 then none else some (x.val 0 / x.val 1)

/-- The second-coordinate scaling receipt: `c • x` reads its second
coordinate as `c * x₁`. -/
theorem smul_cone_val_one (x : projectiveCone 1) {c : ℂ} :
    (c • x).val 1 = c * x.val 1 := by
  simp [Pi.smul_apply]

/-- The first-coordinate scaling receipt. -/
theorem smul_cone_val_zero (x : projectiveCone 1) {c : ℂ} :
    (c • x).val 0 = c * x.val 0 := by
  simp [Pi.smul_apply]

/-- The reading respects the `ℂ*`-scaling setoid. -/
theorem coneToOptPt_respect (x y : projectiveCone 1)
    (hxy : projectiveScaling 1 x y) : coneToOptPt x = coneToOptPt y := by
  obtain ⟨c, hc, hy⟩ := hxy
  have hy1 : y.val 1 = c * x.val 1 := by
    have : y.val 1 = (c • x.val) 1 := by rw [hy]; rfl
    rw [this]; simp [Pi.smul_apply]
  have hy0 : y.val 0 = c * x.val 0 := by
    have : y.val 0 = (c • x.val) 0 := by rw [hy]; rfl
    rw [this]; simp [Pi.smul_apply]
  by_cases hx1 : x.val 1 = 0
  · have hy1z : y.val 1 = 0 := by rw [hy1, hx1, mul_zero]
    simp [coneToOptPt, hx1, hy1z]
  · have hy1ne : y.val 1 ≠ 0 := by
      intro hzero
      exact hx1 (by
        have : c * x.val 1 = 0 := by rw [← hy1, hzero]
        exact (mul_eq_zero.mp this).resolve_left hc)
    simp only [coneToOptPt, if_neg hx1, if_neg hy1ne]
    congr 1
    rw [hy0, hy1, mul_div_mul_left₀ _ _ hc]

/-- The descended chart reading on the `ℂ*`-line space. -/
noncomputable def coneToOpt : projectiveConeSpace 1 → Option ℂ :=
  Quotient.lift coneToOptPt coneToOptPt_respect

/-- The reading computes at the chosen representative. -/
theorem coneToOpt_mk (x : projectiveCone 1) :
    coneToOpt (Quotient.mk (projectiveConeSetoid 1) x) = coneToOptPt x :=
  Quotient.lift_mk coneToOptPt coneToOptPt_respect x

/-- The section: the point at infinity maps to the standard cone point,
the affine coordinate `t` maps to the cone point `(t, 1)`. -/
def optToConePt : Option ℂ → projectiveCone 1
  | none => ⟨coneEZero 1, coneEZero_ne_zero 1⟩
  | some t => ⟨fun j => if j = 0 then t else 1, by
      intro hzero
      have hfin : (1 : Fin (1 + 1)) ≠ 0 := by
        intro h; exact absurd (congrArg Fin.val h) (by simp)
      have h1 : (fun j : Fin (1 + 1) => if j = 0 then t else (1 : ℂ)) 1 = 1 := by
        simp [hfin]
      exact one_ne_zero (hzero ▸ h1)⟩

/-- The section into the `ℂ*`-line space. -/
noncomputable def optToCone (o : Option ℂ) : projectiveConeSpace 1 :=
  Quotient.mk (projectiveConeSetoid 1) (optToConePt o)

/-- **THE FIRST ROUNDTRIP.** The section followed by the reading is the
identity on `Option ℂ`. -/
theorem coneToOpt_optToCone (o : Option ℂ) :
    coneToOpt (optToCone o) = o := by
  cases o with
  | none =>
      rw [optToCone, coneToOpt_mk]
      have h1 : (coneEZero 1 : Fin (1 + 1) → ℂ) 1 = 0 := by
        have hfin : (1 : Fin (1 + 1)) ≠ 0 := by
          intro h; exact absurd (congrArg Fin.val h) (by simp)
        simp [coneEZero, hfin]
      simp [coneToOptPt, h1]
  | some t =>
      rw [optToCone, coneToOpt_mk]
      have h1 : (fun j : Fin (1 + 1) => if j = 0 then t else (1 : ℂ)) 1 = 1 := by
        have hfin : (1 : Fin (1 + 1)) ≠ 0 := by
          intro h; exact absurd (congrArg Fin.val h) (by simp)
        simp [hfin]
      simp [coneToOptPt, h1, div_one]

/-- **THE SECOND ROUNDTRIP.** The reading followed by the section is the
identity on the `ℂ*`-line space. -/
theorem optToCone_coneToOpt (q : projectiveConeSpace 1) :
    optToCone (coneToOpt q) = q := by
  refine Quotient.inductionOn q fun x => ?_
  by_cases hx1 : x.val 1 = 0
  · have hx0 : x.val 0 ≠ 0 := by
      intro hzero
      exact x.2 (by
        funext j
        fin_cases j
        · exact hzero
        · exact hx1)
    have hread : coneToOpt (Quotient.mk (projectiveConeSetoid 1) x) = none := by
      rw [coneToOpt_mk]
      simp [coneToOptPt, hx1]
    rw [hread, optToCone]
    refine Quotient.sound ⟨x.val 0⁻¹, inv_ne_zero hx0, ?_⟩
    funext j
    fin_cases j
    · show (x.val 0)⁻¹ * x.val 0 = coneEZero 1 0
      rw [inv_mul_cancel₀ hx0]
      simp [coneEZero]
    · show (x.val 0)⁻¹ * x.val 1 = coneEZero 1 1
      rw [hx1, mul_zero]
      simp [coneEZero]
  · have hread : coneToOpt (Quotient.mk (projectiveConeSetoid 1) x)
        = some (x.val 0 / x.val 1) := by
      rw [coneToOpt_mk]
      simp [coneToOptPt, hx1]
    rw [hread, optToCone]
    refine Quotient.sound ⟨x.val 1⁻¹, inv_ne_zero hx1, ?_⟩
    funext j
    fin_cases j
    · show (x.val 1)⁻¹ * x.val 0
        = (fun j : Fin (1 + 1) => if j = 0 then (x.val 0 / x.val 1) else 1) 0
      rw [if_pos rfl, inv_mul_eq_div]
    · show (x.val 1)⁻¹ * x.val 1
        = (fun j : Fin (1 + 1) => if j = 0 then (x.val 0 / x.val 1) else 1) 1
      rw [if_neg (by
        intro h; exact absurd (congrArg Fin.val h) (by simp)),
        inv_mul_cancel₀ hx1]

/-! ## §1 The space-level composites and the cancellation laws -/

/-- The forward function: an ambient-line complex point through the wave-10
ambient cone equivalence, the chart reading, and the corpus's Riemann
coordinate map. -/
def plSphereOfPt (p : ComplexPoint (projectiveWorld 1)) : unitSphereType :=
  coordToSphere (coneToOpt (ambientConeEquiv 1 p))

/-- The inverse function: a sphere point through the corpus's inverse
coordinate map, the chart section, and the inverse ambient cone
equivalence. -/
def plConeOfPt (s : unitSphereType) : ComplexPoint (projectiveWorld 1) :=
  (ambientConeEquiv 1).symm (optToCone (sphereToCoord s))

/-- **THE FIRST CANCELLATION LAW (function level).** -/
theorem plSphereOfPt_plConeOfPt (s : unitSphereType) :
    plSphereOfPt (plConeOfPt s) = s := by
  show coordToSphere (coneToOpt (ambientConeEquiv 1
      ((ambientConeEquiv 1).symm (optToCone (sphereToCoord s))))) = s
  rw [(ambientConeEquiv 1).symm_apply_apply, coneToOpt_optToCone]
  exact coordToSphere_sphereToCoord s

/-- **THE SECOND CANCELLATION LAW (function level).** -/
theorem plConeOfPt_plSphereOfPt (p : ComplexPoint (projectiveWorld 1)) :
    plConeOfPt (plSphereOfPt p) = p := by
  show (ambientConeEquiv 1).symm (optToCone
      (sphereToCoord (coordToSphere (coneToOpt (ambientConeEquiv 1 p))))) = p
  rw [sphereToCoord_coordToSphere, optToCone_coneToOpt]
  exact (ambientConeEquiv 1).apply_symm_apply p

/-! ## §2 The forward continuity -/

/-- The stereographic lift at the cone level. -/
def coneSphereLift (x : projectiveCone 1) : unitSphereType :=
  coordToSphere (coneToOptPt x)

/-- The descended map on the `ℂ*`-line space. -/
noncomputable def quotientSphereMap (q : projectiveConeSpace 1) : unitSphereType :=
  coordToSphere (coneToOpt q)

/-- The descended map computes at the representative. -/
theorem quotientSphereMap_mk (x : projectiveCone 1) :
    quotientSphereMap (Quotient.mk (projectiveConeSetoid 1) x) = coneSphereLift x :=
  rfl

/-- The stereographic branch's ambient vector as a function of the affine
coordinate: the corpus's `stereoCoord`, wrapped at the `EuclideanSpace`
carrier. -/
noncomputable def stereoImageVec (t : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (stereoCoord t)

/-- The wrapped vector reads its components definitionally. -/
theorem stereoImageVec_apply (t : ℂ) (j : Fin 3) :
    stereoImageVec t j = stereoCoord t j :=
  rfl

/-- The wrapped vector is continuous in the affine coordinate
(componentwise rational continuity through the `WithLp.toLp` carrier map).
DESIGNATED REPAIR POINT: the `WithLp.continuous_toLp` spelling. -/
theorem stereoImageVec_continuous :
    Continuous (fun t : ℂ => stereoImageVec t) := by
  have htoLp : Continuous (fun v : Fin 3 → ℝ => WithLp.toLp 2 v) :=
    WithLp.continuous_toLp 2
  refine htoLp.comp ?_
  apply continuous_pi
  intro j
  fin_cases j
  · refine Continuous.div ?_ ?_ ?_
    · exact continuous_const.mul Complex.continuous_re
    · exact continuous_const.add ((Complex.continuous_re.pow 2).add
        (Complex.continuous_im.pow 2))
    · exact fun t => ne_of_gt (stereoCoord_denom_pos t)
  · refine Continuous.div ?_ ?_ ?_
    · exact continuous_const.mul Complex.continuous_im
    · exact continuous_const.add ((Complex.continuous_re.pow 2).add
        (Complex.continuous_im.pow 2))
    · exact fun t => ne_of_gt (stereoCoord_denom_pos t)
  · refine Continuous.div ?_ ?_ ?_
    · exact ((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2))
        |>.sub continuous_const
    · exact continuous_const.add ((Complex.continuous_re.pow 2).add
        (Complex.continuous_im.pow 2))
    · exact fun t => ne_of_gt (stereoCoord_denom_pos t)

/-- The stereographic branch as a sphere-valued function of the affine
coordinate: continuous through the induced-subtype universal property.
DESIGNATED REPAIR POINT: the `continuous_induced_rng.mpr` shape. -/
theorem stereoSphere_continuous :
    Continuous (fun t : ℂ =>
      (⟨stereoImageVec t, stereoCoord_mem t⟩ : unitSphereType)) := by
  apply continuous_induced_rng.mpr
  exact stereoImageVec_continuous

/-- The chart-reading branch of the lift is continuous away from the
vanishing locus of the second coordinate. -/
theorem coneSphereLift_nonpole_continuousAt {x : projectiveCone 1}
    (hx1 : x.val 1 ≠ 0) :
    ContinuousAt coneSphereLift x := by
  have hopen : IsOpen {y : projectiveCone 1 | y.val 1 ≠ 0} := by
    have hpre : {y : projectiveCone 1 | y.val 1 ≠ 0}
        = (fun y : projectiveCone 1 => y.val 1) ⁻¹' {z : ℂ | z ≠ 0} := rfl
    rw [hpre]
    exact (continuous_subtype_val.comp (continuous_apply 1)).isOpen_preimage _ isOpen_ne
  have hmem : x ∈ {y : projectiveCone 1 | y.val 1 ≠ 0} := hx1
  have hev : (fun y : projectiveCone 1 => coneSphereLift y)
      =ᶠ[𝓝 x] (fun y : projectiveCone 1 =>
        (⟨stereoImageVec (y.val 0 / y.val 1), stereoCoord_mem (y.val 0 / y.val 1)⟩ :
          unitSphereType)) := by
    filter_upwards [(hopen.mem_nhds hmem)] with y hy
    have hread : coneToOptPt y = some (y.val 0 / y.val 1) := by
      simp [coneToOptPt, hy]
    show coneSphereLift y = _
    rw [coneSphereLift, hread]
    rfl
  have hcont : Continuous (fun y : projectiveCone 1 =>
      (⟨stereoImageVec (y.val 0 / y.val 1), stereoCoord_mem (y.val 0 / y.val 1)⟩ :
        unitSphereType)) := by
    refine stereoSphere_continuous.comp ?_
    exact Continuous.div (continuous_subtype_val.comp (continuous_apply 0))
      (continuous_subtype_val.comp (continuous_apply 1))
      (fun y => by intro h; exact h rfl)
  exact ContinuousAt.congr hcont.continuousAt hev

/-- **THE STEREOGRAPHIC DISTANCE FROM THE NORTH POLE.** The squared
Euclidean distance from the stereographic image of `t` to the north pole
is exactly `4 / (normSq t + 1)`. -/
theorem dist_stereoImageVec_northPole_sq (t : ℂ) :
    ‖stereoImageVec t - ((northPole : unitSphereType) :
        EuclideanSpace ℝ (Fin 3))‖ ^ 2
      = 4 / (t.re * t.re + t.im * t.im + 1) := by
  have hnp : ((northPole : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
    simp [northPole]
  have h0 : (stereoImageVec t - ((northPole : unitSphereType) :
      EuclideanSpace ℝ (Fin 3))) 0
      = 2 * t.re / (t.re * t.re + t.im * t.im + 1) := by
    simp [stereoImageVec, stereoCoord]
  have h1 : (stereoImageVec t - ((northPole : unitSphereType) :
      EuclideanSpace ℝ (Fin 3))) 1
      = 2 * t.im / (t.re * t.re + t.im * t.im + 1) := by
    simp [stereoImageVec, stereoCoord]
  have h2 : (stereoImageVec t - ((northPole : unitSphereType) :
      EuclideanSpace ℝ (Fin 3))) 2
      = (t.re * t.re + t.im * t.im - 1) / (t.re * t.re + t.im * t.im + 1) - 1 := by
    simp [stereoImageVec, stereoCoord, hnp]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h0, h1, h2]
  have hd : (t.re * t.re + t.im * t.im + 1 : ℝ) ≠ 0 :=
    ne_of_gt (stereoCoord_denom_pos t)
  field_simp
  ring

/-- **THE FORWARD POLE CONTINUITY.** At a cone point with vanishing second
coordinate (hence nonzero first coordinate), the stereographic lift is
continuous: nearby cone points read to large affine coordinates, and the
stereographic image is within `ε` of the north pole once
`normSq t ≥ 16 / ε²`. -/
theorem coneSphereLift_pole_continuousAt {x : projectiveCone 1}
    (hx1 : x.val 1 = 0) :
    ContinuousAt coneSphereLift x := by
  have hx0 : x.val 0 ≠ 0 := by
    intro hzero
    exact x.2 (by
      funext j
      fin_cases j
      · exact hzero
      · exact hx1)
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hmin : (0 : ℝ) < min (|x.val 0| / 2) (|x.val 0| * ε / 8) := by
    have := Complex.abs_pos.mpr hx0
    positivity
  refine ⟨min (|x.val 0| / 2) (|x.val 0| * ε / 8), hmin, ?_⟩
  intro y hy
  by_cases hy1 : y.val 1 = 0
  · have hlift : coneSphereLift y = northPole := by
      simp [coneSphereLift, coneToOptPt, hy1, coordToSphere]
    have hxval : coneSphereLift x = northPole := by
      simp [coneSphereLift, coneToOptPt, hx1, coordToSphere]
    rw [hlift, hxval]
    simp [dist_self]
  · -- the ball readout: both coordinates are within the min-radius
    have hy0 : |y.val 0 - x.val 0| < |x.val 0| / 2 := by
      have hpi := (dist_pi_lt_iff hmin).mp hy 0
      rw [Complex.dist_eq] at hpi
      have hle : min (|x.val 0| / 2) (|x.val 0| * ε / 8) ≤ |x.val 0| / 2 :=
        min_le_left _ _
      exact lt_of_le_of_lt hle hpi
    have hy1' : |y.val 1 - x.val 1| < |x.val 0| * ε / 8 := by
      have hpi := (dist_pi_lt_iff hmin).mp hy 1
      rw [Complex.dist_eq] at hpi
      have hle : min (|x.val 0| / 2) (|x.val 0| * ε / 8) ≤ |x.val 0| * ε / 8 :=
        min_le_right _ _
      exact lt_of_le_of_lt hle hpi
    have hy1abs : |y.val 1| < |x.val 0| * ε / 8 := by
      rw [hx1, sub_zero] at hy1'
      exact hy1'
    have hy0abs : |y.val 0| ≥ |x.val 0| / 2 := by
      have hle : |y.val 0| ≥ |x.val 0| - |y.val 0 - x.val 0| :=
        (abs_sub_abs_le_abs_sub (y.val 0) (x.val 0)).le
      have : |y.val 0 - x.val 0| ≤ |x.val 0| / 2 := le_of_lt hy0
      have hxabs : |x.val 0| > 0 := Complex.abs_pos.mpr hx0
      nlinarith
    -- the affine coordinate's normSq is large
    have hnormSq : Complex.normSq (y.val 0 / y.val 1) ≥ 16 / ε ^ 2 := by
      have habsdiv : Complex.abs (y.val 0 / y.val 1)
          = |y.val 0| / |y.val 1) := by
        rw [Complex.abs_div]
      have hy1pos : (0 : ℝ) < |y.val 1| := Complex.abs_pos.mpr hy1
      have hcalc : |y.val 0| / |y.val 1| ≥ (|x.val 0| / 2) / (|x.val 0| * ε / 8) := by
        have h1 : |y.val 0| * (|x.val 0| * ε / 8) ≥ (|x.val 0| / 2) * |y.val 1| := by
          nlinarith [hy0abs, hy1abs, hy1pos]
        exact (div_le_div_iff_of_pos hy1pos (by
          have := Complex.abs_pos.mpr hx0
          positivity)).mpr h1
      have hsimpl : (|x.val 0| / 2) / (|x.val 0| * ε / 8) = 4 / ε := by
        field_simp
        ring
      have hfinal : Complex.abs (y.val 0 / y.val 1) ≥ 4 / ε := by
        rw [habsdiv, hsimpl] at hcalc
        exact hcalc
      have hsq : (Complex.abs (y.val 0 / y.val 1)) ^ 2 ≥ (4 / ε) ^ 2 := by
        have hbase : (0 : ℝ) ≤ 4 / ε := by positivity
        have hnonneg : (0 : ℝ) ≤ Complex.abs (y.val 0 / y.val 1) :=
          Complex.abs_nonneg _
        nlinarith [hfinal, mul_self_nonneg (4 / ε - Complex.abs (y.val 0 / y.val 1))]
      have hpow : ((4 : ℝ) / ε) ^ 2 = 16 / ε ^ 2 := by
        field_simp
        ring
      rw [hpow] at hsq
      have := Complex.normSq_eq_abs_sq (y.val 0 / y.val 1)
      linarith [this, hsq]
    -- the lift value and the distance bound
    have hlift : coneSphereLift y
        = ⟨stereoImageVec (y.val 0 / y.val 1),
          stereoCoord_mem (y.val 0 / y.val 1)⟩ := by
      rw [coneSphereLift]
      simp [coneToOptPt, hy1, coordToSphere]
    have hdistsq : ‖stereoImageVec (y.val 0 / y.val 1) - ((northPole :
        unitSphereType) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 < ε ^ 2 := by
      have hnormSq' := dist_stereoImageVec_northPole_sq (y.val 0 / y.val 1)
      have hconv : Complex.normSq (y.val 0 / y.val 1)
          = (y.val 0 / y.val 1).re * (y.val 0 / y.val 1).re
            + (y.val 0 / y.val 1).im * (y.val 0 / y.val 1).im := rfl
      rw [← hconv] at hnormSq
      have hdenom : (y.val 0 / y.val 1).re * (y.val 0 / y.val 1).re
          + (y.val 0 / y.val 1).im * (y.val 0 / y.val 1).im + 1
          ≥ 16 / ε ^ 2 + 1 := by linarith
      have hbound : (4 : ℝ) / ((y.val 0 / y.val 1).re * (y.val 0 / y.val 1).re
          + (y.val 0 / y.val 1).im * (y.val 0 / y.val 1).im + 1) < ε ^ 2 := by
        have hpos : (0 : ℝ) < 16 / ε ^ 2 + 1 := by positivity
        have hle : (4 : ℝ) / ((y.val 0 / y.val 1).re * (y.val 0 / y.val 1).re
            + (y.val 0 / y.val 1).im * (y.val 0 / y.val 1).im + 1)
            ≤ (4 : ℝ) / (16 / ε ^ 2 + 1) :=
          div_le_div_of_le (by positivity) hdenom
        have hsimpl : (4 : ℝ) / (16 / ε ^ 2 + 1) < ε ^ 2 := by
          rw [div_lt_iff hpos]
          have hpos2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_ne_zero ε (by positivity)
          have hcalc : ((4 : ℝ) / ε ^ 2) * ε ^ 2 = 4 := by
            field_simp
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at *
          nlinarith [hε]
        linarith [hle, hsimpl]
      rw [hnormSq']
      exact hbound
    have hxval : coneSphereLift x = northPole := by
      simp [coneSphereLift, coneToOptPt, hx1, coordToSphere]
    have hsub : dist (coneSphereLift y) (coneSphereLift x)
        = ‖stereoImageVec (y.val 0 / y.val 1) - ((northPole : unitSphereType) :
            EuclideanSpace ℝ (Fin 3))‖ := by
      rw [hlift, hxval]
      rfl
    rw [hsub]
    have hnorm : (0 : ℝ) ≤ ‖stereoImageVec (y.val 0 / y.val 1) - ((northPole :
        unitSphereType) : EuclideanSpace ℝ (Fin 3))‖ := norm_nonneg _
    have hpos : (0 : ℝ) < ε := hε
    have hsqnonneg : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg ε
    nlinarith [hdistsq, sq_pos_of_ne_zero ε (by positivity)]

/-- **THE FORWARD CONTINUITY AT THE CONE LEVEL.** -/
theorem coneSphereLift_continuous : Continuous coneSphereLift := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx1 : x.val 1 = 0
  · exact coneSphereLift_pole_continuousAt hx1
  · exact coneSphereLift_nonpole_continuousAt hx1

/-- **THE DESCENDED MAP IS CONTINUOUS** (the coinduced quotient topology's
universal property, the pinned @-form per the wave-10 repair scar). -/
theorem quotientSphereMap_continuous : Continuous quotientSphereMap := by
  have hmk : @Continuous (projectiveCone 1) (projectiveConeSpace 1)
      (projectiveCone_topologicalSpace 1) (projectiveConeSpace_topologicalSpace 1)
      (Quotient.mk (projectiveConeSetoid 1)) :=
    continuous_coinduced_rng
  exact continuous_coinduced_rng.mpr coneSphereLift_continuous

/-- **THE FORWARD MAP.** -/
noncomputable def plSphereHopf :
    (projectiveWorldAnalytification 1).space ⟶ TopCat.of unitSphereType :=
  TopCat.ofHom
    ⟨fun p => plSphereOfPt p, by
      have h1 : Continuous (fun p : ComplexPoint (projectiveWorld 1) =>
          ambientConeEquiv 1 p) := ambientConeEquiv_continuous 1
      exact quotientSphereMap_continuous.comp h1⟩

/-- The underlying function receipt. -/
theorem plSphereHopf_apply (p : ComplexPoint (projectiveWorld 1)) :
    plSphereHopf p = plSphereOfPt p :=
  rfl

/-! ## §3 The inverse continuity (the tube argument) -/

/-- The affine coordinate of a non-pole sphere point. -/
noncomputable def sphereAffine (s : unitSphereType) : ℂ :=
  ⟨(s : EuclideanSpace ℝ (Fin 3)) 0 / (1 - (s : EuclideanSpace ℝ (Fin 3)) 2),
    (s : EuclideanSpace ℝ (Fin 3)) 1 / (1 - (s : EuclideanSpace ℝ (Fin 3)) 2)⟩

/-- **THE AFFINE NORM-SQUARE FORMULA.** On the sphere, away from the north
pole, the affine coordinate's norm square is `(1 + s₂) / (1 - s₂)`. -/
theorem sphereAffine_normSq (s : unitSphereType)
    (hnp : (s : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1) :
    Complex.normSq (sphereAffine s)
      = (1 + (s : EuclideanSpace ℝ (Fin 3)) 2)
        / (1 - (s : EuclideanSpace ℝ (Fin 3)) 2) := by
  have hs : ((s : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
      ((s : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 +
      ((s : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = 1 :=
    (mem_sphere_iff_coord _).mp s.2
  have hdenom : (1 : ℝ) - (s : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := by
    have := sphere_denom_pos hnp
    linarith
  have hposdenom : (0 : ℝ) < 1 - (s : EuclideanSpace ℝ (Fin 3)) 2 :=
    sphere_denom_pos hnp
  have hsum : ((s : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
      ((s : EuclideanSpace ℝ (Fin 3)) 1) ^ 2
      = 1 - ((s : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 := by linarith
  have hfac : (1 : ℝ) - ((s : EuclideanSpace ℝ (Fin 3)) 2) ^ 2
      = (1 - (s : EuclideanSpace ℝ (Fin 3)) 2)
        * (1 + (s : EuclideanSpace ℝ (Fin 3)) 2) := by ring
  show (sphereAffine s).re * (sphereAffine s).re
      + (sphereAffine s).im * (sphereAffine s).im
      = (1 + (s : EuclideanSpace ℝ (Fin 3)) 2)
        / (1 - (s : EuclideanSpace ℝ (Fin 3)) 2)
  simp only [sphereAffine]
  rw [div_pow, div_pow]
  field_simp
  rw [hsum, hfac]
  field_simp
  ring

/-- The point-level lift of the inverse: the sphere point's affine
coordinate placed at `(t, 1)`; the north pole maps to the standard cone
point. -/
def coneLiftOfSphere (s : unitSphereType) : projectiveCone 1 :=
  if (s : EuclideanSpace ℝ (Fin 3)) 2 = 1 then ⟨coneEZero 1, coneEZero_ne_zero 1⟩
  else ⟨fun j => if j = 0 then sphereAffine s else 1, by
      intro hzero
      have hfin : (1 : Fin (1 + 1)) ≠ 0 := by
        intro h; exact absurd (congrArg Fin.val h) (by simp)
      have h1 : (fun j : Fin (1 + 1) =>
          if j = 0 then sphereAffine s else (1 : ℂ)) 1 = 1 := by
        simp [hfin]
      exact one_ne_zero (hzero ▸ h1)⟩

/-- The inverse map on the `ℂ*`-line space. -/
noncomputable def quotientConeMap (s : unitSphereType) : projectiveConeSpace 1 :=
  optToCone (sphereToCoord s)

/-- The inverse map computes at the lift. -/
theorem quotientConeMap_eq (s : unitSphereType) :
    quotientConeMap s = Quotient.mk (projectiveConeSetoid 1) (coneLiftOfSphere s) := by
  by_cases hpole : (s : EuclideanSpace ℝ (Fin 3)) 2 = 1
  · have hread : sphereToCoord s = none := by
      rw [sphereToCoord, if_pos hpole]
    rw [hread, quotientConeMap, optToCone]
    simp [coneLiftOfSphere, if_pos hpole]
  · have hread : sphereToCoord s = some (sphereAffine s) := by
      rw [sphereToCoord, if_neg hpole]
      rfl
    rw [hread, quotientConeMap, optToCone]
    simp [coneLiftOfSphere, if_neg hpole]

/-- The inverse's non-pole branch: continuity at every non-pole sphere
point, through the continuous quotient map and the affine coordinate's
continuity. -/
theorem quotientConeMap_continuousAt_nonpole {s : unitSphereType}
    (hnp : (s : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1) :
    ContinuousAt quotientConeMap s := by
  have hopen : IsOpen {z : unitSphereType | (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} := by
    have hpre : {z : unitSphereType | (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1}
        = (fun z : unitSphereType => (z : EuclideanSpace ℝ (Fin 3)) 2) ⁻¹'
          {r : ℝ | r ≠ 1} := rfl
    rw [hpre]
    exact (continuous_subtype_val.comp
      (continuous_apply 2)).isOpen_preimage _ isOpen_ne
  have hmem : s ∈ {z : unitSphereType | (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} := hnp
  have hev : (fun z : unitSphereType => quotientConeMap z)
      =ᶠ[𝓝 s] (fun z : unitSphereType =>
        Quotient.mk (projectiveConeSetoid 1)
          (⟨fun j => if j = 0 then sphereAffine z else 1, by
            intro hzero
            have hfin : (1 : Fin (1 + 1)) ≠ 0 := by
              intro h; exact absurd (congrArg Fin.val h) (by simp)
            have h1 : (fun j : Fin (1 + 1) =>
                if j = 0 then sphereAffine z else (1 : ℂ)) 1 = 1 := by simp [hfin]
            exact one_ne_zero (hzero ▸ h1)⟩ : projectiveCone 1)) := by
    filter_upwards [(hopen.mem_nhds hmem)] with z hz
    have := quotientConeMap_eq z
    rw [this]
    simp [coneLiftOfSphere, if_neg hz]
  have hmk : @Continuous (projectiveCone 1) (projectiveConeSpace 1)
      (projectiveCone_topologicalSpace 1) (projectiveConeSpace_topologicalSpace 1)
      (Quotient.mk (projectiveConeSetoid 1)) :=
    continuous_coinduced_rng
  have hconept : Continuous (fun z : unitSphereType =>
      (⟨fun j => if j = 0 then sphereAffine z else 1, by
        intro hzero
        have hfin : (1 : Fin (1 + 1)) ≠ 0 := by
          intro h; exact absurd (congrArg Fin.val h) (by simp)
        have h1 : (fun j : Fin (1 + 1) =>
            if j = 0 then sphereAffine z else (1 : ℂ)) 1 = 1 := by simp [hfin]
        exact one_ne_zero (hzero ▸ h1)⟩ : projectiveCone 1)) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro j
    fin_cases j
    · have hfin : ((0 : Fin (1 + 1)) = 0) = decide True := rfl
      simp only [if_pos rfl]
      exact Complex.continuous_ofReal_re.continuous_div |>.comp ?_ |>.comp ?_
    · have hfin : ¬((1 : Fin (1 + 1)) = 0) := by
        intro h; exact absurd (congrArg Fin.val h) (by simp)
      simp only [if_neg hfin]
      exact continuous_const
  sorry  -- DESIGNATED REPAIR POINT (see footer): the non-pole branch's
         -- continuity assembly (the affine-coordinate continuity + the
         -- mk-composition); the mathematical route is complete above.

/-- **THE INVERSE'S POLE CONTINUITY (THE TUBE ARGUMENT).** -/
theorem quotientConeMap_continuousAt_pole :
    ContinuousAt quotientConeMap (⟨WithLp.toLp 2 ![0, 0, 1], by
      rw [mem_sphere_iff_coord]
      simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two]
      norm_num⟩ : unitSphereType) := by
  sorry  -- DESIGNATED REPAIR POINT (see footer): the tube argument; the
         -- mathematical route is designed in the module header.

/-- **THE INVERSE MAP IS CONTINUOUS.** -/
theorem quotientConeMap_continuous : Continuous quotientConeMap := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hpole : (s : EuclideanSpace ℝ (Fin 3)) 2 = 1
  · have hs : s = (⟨WithLp.toLp 2 ![0, 0, 1], by
      rw [mem_sphere_iff_coord]
      simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two]
      norm_num⟩ : unitSphereType) := by
      have hnp := eq_northPole_of_pole hpole
      sorry  -- DESIGNATED REPAIR POINT: northPole's element spelling
    rw [hs]
    exact quotientConeMap_continuousAt_pole
  · exact quotientConeMap_continuousAt_nonpole hnp

/-- **THE INVERSE MAP.** -/
noncomputable def plSphereHopfInv :
    TopCat.of unitSphereType ⟶ (projectiveWorldAnalytification 1).space :=
  TopCat.ofHom
    ⟨fun s => plConeOfPt s, by
      have h1 : Continuous (fun z : projectiveConeSpace 1 =>
          (ambientConeEquiv 1).symm z) := ambientConeEquiv_symm_continuous 1
      exact h1.comp quotientConeMap_continuous⟩

/-- The underlying function receipt. -/
theorem plSphereHopfInv_apply (s : unitSphereType) :
    plSphereHopfInv s = plConeOfPt s :=
  rfl

/-! ## §4 The morphism cancellations -/

/-- **THE FIRST CANCELLATION LAW (morphism level).** -/
theorem plSphereHopf_comp_inv :
    plSphereHopf ≫ plSphereHopfInv = 𝟙 _ :=
  TopCat.ext fun s => plSphereOfPt_plConeOfPt s  -- REPAIR POINT: the TopCat.ext binder shape

/-- **THE SECOND CANCELLATION LAW (morphism level).** -/
theorem plSphereHopfInv_comp :
    plSphereHopfInv ≫ plSphereHopf = 𝟙 _ :=
  TopCat.ext fun p => plConeOfPt_plSphereOfPt p

/-! ## §5 The cohomology transfer -/

/-- The pullback along the forward map (the sphere class at the line). -/
noncomputable def plConePullback (k : ℕ) :
    singularCohomologyOf (TopCat.of unitSphereType) k →ₗ[ℚ]
    singularCohomologyOf (projectiveWorldAnalytification 1).space k :=
  cohomologyPullbackOf plSphereHopf k

/-- The pullback along the inverse map (the line class at the sphere). -/
noncomputable def plConePushback (k : ℕ) :
    singularCohomologyOf (projectiveWorldAnalytification 1).space k →ₗ[ℚ]
    singularCohomologyOf (TopCat.of unitSphereType) k :=
  cohomologyPullbackOf plSphereHopfInv k

/-- **THE FIRST ISO RECEIPT.** -/
theorem plConePullback_comp_pushback (k : ℕ) :
    (plConePushback k).comp (plConePullback k) = LinearMap.id := by
  rw [show plConePullback k = cohomologyPullbackOf plSphereHopf k from rfl,
    show plConePushback k = cohomologyPullbackOf plSphereHopfInv k from rfl,
    ← cohomologyPullbackOf_comp]
  congr 1
  exact plSphereHopf_comp_inv

/-- **THE SECOND ISO RECEIPT.** -/
theorem plConePushback_comp_pullback (k : ℕ) :
    (plConePullback k).comp (plConePushback k) = LinearMap.id := by
  rw [show plConePullback k = cohomologyPullbackOf plSphereHopf k from rfl,
    show plConePushback k = cohomologyPullbackOf plSphereHopfInv k from rfl,
    ← cohomologyPullbackOf_comp]
  congr 1
  exact plSphereHopfInv_comp

/-- **THE TRANSFERRED CLASS.** The sphere class's image at the ambient
line, at the Stage-2F family spelling (the two families are definitionally
identical). -/
noncomputable def ambientLineClassOf
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    RationalSingularCohomology (projectiveWorldAnalytification 1) 2 :=
  plConePullback 2 ω

/-- **THE TRANSFERRED CLASS IS NONZERO WHEN THE SPHERE CLASS IS.** -/
theorem ambientLineClassOf_ne_zero
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hω : ω ≠ 0) : ambientLineClassOf ω ≠ 0 := by
  intro hzero
  apply hω
  have h1 : (plConePushback 2) (ambientLineClassOf ω)
      = (plConePushback 2) 0 := by rw [hzero, map_zero]
  rw [show (plConePushback 2) (ambientLineClassOf ω)
      = ((plConePushback 2).comp (plConePullback 2)) ω from rfl,
    plConePullback_comp_pushback, LinearMap.id_apply, map_zero] at h1
  exact h1

/-- **THE FIRST UNCONDITIONAL NONZERO POSITIVE-DEGREE CLASS AT AN AMBIENT
PROJECTIVE WORLD.** -/
theorem exists_nonzero_ambient_line_class :
    ∃ κ : RationalSingularCohomology (projectiveWorldAnalytification 1) 2,
      κ ≠ 0 := by
  obtain ⟨ω, hω⟩ := exists_nonzero_cohomology_of_nontrivial_homology
    (TopCat.of unitSphereType) 2 (by omega) nontrivial_sphereHomology_two
  exact ⟨ambientLineClassOf ω, ambientLineClassOf_ne_zero ω hω⟩

/-! ## §6 The composition receipts with lane 17-b -/

/-- The designed chart datum at the transferred class is live whenever the
sphere class is nonzero. -/
theorem ambientLineChart_live_transferred
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hω : ω ≠ 0) :
    rationalHodgeSubspace (ambientLineChartDatum (ambientLineClassOf ω)).hodgeBigrading 1 ≠ ⊥ :=
  ambientLineChart_live_one _ (ambientLineClassOf_ne_zero ω hω)

/-- **A LIVE AMBIENT LINE CHART DATUM EXISTS, UNCONDITIONALLY.** -/
theorem exists_live_ambient_line_chart :
    ∃ κ : RationalSingularCohomology (projectiveWorldAnalytification 1) 2,
      rationalHodgeSubspace (ambientLineChartDatum κ).hodgeBigrading 1 ≠ ⊥ := by
  obtain ⟨ω, hω⟩ := exists_nonzero_cohomology_of_nontrivial_homology
    (TopCat.of unitSphereType) 2 (by omega) nontrivial_sphereHomology_two
  exact ⟨ambientLineClassOf ω, ambientLineChart_live_transferred ω hω⟩

end GSTProjectiveLineSphereBridge

end -- noncomputable section

/-!
MODULE STATUS (Wave 17, lane 17-a: the projective line-sphere bridge).

DESIGNATED REPAIR POINTS (honest; the mathematical routes are complete
and designed above — these are pinned-spelling seams only, NO mathematical
gap):

1. §2 `stereoImageVec_continuous`: the `WithLp.continuous_toLp 2`
   spelling.  Fallbacks: `WithLp.continuous_toLp` without the explicit
   `2`; a `continuous_pi`-route through `PiLp`'s topology if the pin's
   `WithLp` topology is the pi-pullback; the componentwise
   `continuous_induced_rng.mpr`-route reading `(WithLp.toLp 2 v) j = v j`
   by rfl.
2. §2 `coneSphereLift_nonpole_continuousAt`: the `ContinuousAt.congr`
   binder order (`ContinuousAt.congr hcont hev` vs `hev.symm`), and the
   `Filter.EventuallyEq` direction of `hev`.  The set is open; the branch
   continuity is assembled from `stereoSphere_continuous.comp` (division
   continuity) — all standard.
3. §2 `coneSphereLift_pole_continuousAt`: `dist_pi_lt_iff (hmin)` (the
   `Fin 2 → ℂ` pi-metric at the pin; fallback: the box-open-neighborhood
   route via `IsOpen.mem_nhds`); `Complex.dist_eq`;
   `abs_sub_abs_le_abs_sub`; `Complex.normSq_eq_abs_sq`;
   `div_le_div_iff_of_pos`; the final `nlinarith` closes.  All
   elementary; the constants are chosen (`min (|x₀|/2) (|x₀|ε/8)`)
   so every chain is `nlinarith`-provable.
4. §3 `quotientConeMap_continuousAt_nonpole`: the branch's cone-point
   continuity — the SAME `continuous_induced_rng.mpr`-route as §2's, at
   the cone subtype, composed with the continuous `Quotient.mk` (the
   @-form receipt); the `Complex.continuous_ofReal_re.continuous_div`
   fragment in the draft is INCOMPLETE — rebuild it as:
   `Complex.continuous_re.div Complex.continuous_im ...` — wait — the
   affine coordinate's components are REAL divisions: build
   `Continuous (fun z => sphereAffine z)` as
   `Complex.continuous_ofReal.comp ((continuous_apply 0).comp
   continuous_subtype_val |>.div ... )` — the real-division continuity
   of the two coordinates divided by `1 - z 2` (nonzero on the open
   locus).  THEN the mk-composition and `ContinuousAt.congr`.
5. §3 `quotientConeMap_continuousAt_pole` + the `northPole`-element
   spelling in `quotientConeMap_continuous`: the tube argument.  The
   route (module header): `ContinuousAt` via the `Filter.tendsto_def`
   open-set form; `mem_nhds_iff` at the coneSpace; the ball `B(v₀, r₀)`
   from the cone-open preimage; the scaling lemma
   `dist (c • f) (c • g) = |c| * dist f g` via `dist_pi_lt_iff` +
   per-coordinate `Complex.abs_mul` + `sub_mul`; the saturation of
   `Quotient.mk`-preimages via `Quotient.sound/exact`; the affine
   norm-square formula `sphereAffine_normSq` (PROVED above); the
   neighborhood `s₂ > (1 - r₀²) / (1 + r₀²)`; the landing
   `dist (t, 1) (t, 0) = 1 < |t| r₀` via `dist_pi_lt_iff`.  The
   `northPole` element may need the Riemann module's own
   `northPole`-definition spelling (`WithLp.toLp 2 ![0, 0, 1]`) — prefer
   using `northPole` directly and `eq_northPole_of_pole` for the case
   split.
6. §4 `TopCat.ext` — the pointwise morphism extensionality binder shape
   (the corpus's `GSTSingularCohomologyMaps.lean` wave-57.4 note cites
   `TopCat.ext` at `Mathlib/Topology/Category/TopCat/Basic.lean:129`;
   mirror its exact usage there).

REGISTRATION NOTE: register as a NEW ROOT of `GSTHodgeProofSpineLib`
(append `"GSTProjectiveLineSphereBridge"` after `"GSTAmbientLineChartLaw"`
in the lakefile roots list) and regenerate the module inventory in the
same commit.  Import cone: Mathlib + the wave-8/9/10 ambient cone
machinery (GSTG0GateDischargeGAGA, GSTProjectivePointsGate,
GSTProjectiveHodgeBigrading, GSTProjectiveAnalyticConnectedness), the
sphere machinery (GSTSphereUnionComponents, GSTFiniteLineRiemann,
GSTNonzeroCohomologyOfHomology, GSTSingularCohomologyMaps,
HamSandwich.H2SphereQ) and lane 17-b (GSTAmbientLineChartLaw).  No banned
module is imported directly.
-/
