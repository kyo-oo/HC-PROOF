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
open GSTProjectiveHodgeBigrading
open GSTProjectivePointsGate
open GSTProjectiveAnalyticConnectedness
open GSTSingularCohomologyMaps
open GSTNonzeroCohomologyOfHomology
open SphereOddDegree
open GSTAmbientLineChartLaw

/-- **The honest carrier topology as a local instance** — the wave-8 pullback
(the same declaration PAC:391 keeps local; re-declared here so the
plSphereHopf constructions elaborate at the honest topology). -/
local instance plCarrierTopology (n : ℕ) :
    TopologicalSpace (ComplexPoint (projectiveWorld n)) :=
  honestTopology theProjectivePointsGate (projectiveWorld n)

/-- **The cone carrier's metric** (the induced subtype metric; Mathlib does not
synthesize it for this Subtype, so it is declared locally for the ε-δ
continuity work). -/
local instance coneCarrierMetric : PseudoMetricSpace (projectiveCone 1) :=
  PseudoMetricSpace.induced (·.val) inferInstance

namespace GSTProjectiveLineSphereBridge

/-! ## §0 The cone-OPTION roundtrips -/

/-- The homogeneous-coordinate reading of a cone point: the affine chart
`x₀ / x₁` when the second coordinate is nonzero, the point at infinity
otherwise. -/
def coneToOptPt (x : projectiveCone 1) : Option ℂ :=
  if x.val 1 = 0 then none else some (x.val 0 / x.val 1)

/-- The reading respects the `ℂ*`-scaling setoid. -/
theorem coneToOptPt_respect (x y : projectiveCone 1)
    (hxy : projectiveScaling 1 x y) : coneToOptPt x = coneToOptPt y := by
  obtain ⟨c, hc, hy⟩ := hxy
  have hy1 : y.val 1 = c * x.val 1 := by
    have hy1' : y.val 1 = (c • x.val) 1 := by rw [hy]
    rw [hy1']
    simp [Pi.smul_apply]
  have hy0 : y.val 0 = c * x.val 0 := by
    have hy0' : y.val 0 = (c • x.val) 0 := by rw [hy]
    rw [hy0']
    simp [Pi.smul_apply]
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
    rw [hy0, hy1, mul_div_mul_left _ _ hc]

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
      exact one_ne_zero (h1.symm.trans (congrFun hzero 1))⟩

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
      have h1 : (optToConePt none).val 1 = (0 : ℂ) := by
        show coneEZero 1 1 = 0
        have hfin : (1 : Fin (1 + 1)) ≠ 0 := by
          intro h; exact absurd (congrArg Fin.val h) (by simp)
        simp [coneEZero, hfin]
      rw [coneToOptPt, if_pos h1]
  | some t =>
      rw [optToCone, coneToOpt_mk]
      have hfin : (1 : Fin (1 + 1)) ≠ 0 := by
        intro h; exact absurd (congrArg Fin.val h) (by simp)
      have hne : ¬((optToConePt (some t)).val 1 = (0 : ℂ)) := by
        show ¬((if (1 : Fin (1 + 1)) = 0 then t else (1 : ℂ)) = (0 : ℂ))
        rw [if_neg hfin]
        exact one_ne_zero
      rw [coneToOptPt, if_neg hne]
      show some (t / 1) = some t
      exact congrArg some (div_one t)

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
    refine Quotient.sound ⟨x.val 0, hx0, ?_⟩
    funext j
    fin_cases j
    · show x.val 0 = x.val 0 * coneEZero 1 0
      simp [coneEZero]
    · show x.val 1 = x.val 0 * coneEZero 1 1
      rw [hx1]
      simp [coneEZero]
  · have hread : coneToOpt (Quotient.mk (projectiveConeSetoid 1) x)
        = some (x.val 0 / x.val 1) := by
      rw [coneToOpt_mk]
      simp [coneToOptPt, hx1]
    rw [hread, optToCone]
    refine Quotient.sound ⟨x.val 1, hx1, ?_⟩
    funext j
    fin_cases j
    · show x.val 0 = x.val 1 * (x.val 0 / x.val 1)
      rw [mul_div_cancel₀ _ hx1]
    · show x.val 1 = x.val 1 * (1 : ℂ)
      rw [mul_one]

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
  rw [(ambientConeEquiv 1).apply_symm_apply, coneToOpt_optToCone]
  exact coordToSphere_sphereToCoord s

/-- **THE SECOND CANCELLATION LAW (function level).** -/
theorem plConeOfPt_plSphereOfPt (p : ComplexPoint (projectiveWorld 1)) :
    plConeOfPt (plSphereOfPt p) = p := by
  show (ambientConeEquiv 1).symm (optToCone
      (sphereToCoord (coordToSphere (coneToOpt (ambientConeEquiv 1 p))))) = p
  rw [sphereToCoord_coordToSphere, optToCone_coneToOpt]
  exact (ambientConeEquiv 1).symm_apply_apply p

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
  have hden : Continuous (fun t : ℂ =>
      t.re * t.re + t.im * t.im + 1) :=
    ((Complex.continuous_re.mul Complex.continuous_re).add
      (Complex.continuous_im.mul Complex.continuous_im)).add continuous_const
  have hne : ∀ t : ℂ, t.re * t.re + t.im * t.im + 1 ≠ 0 :=
    fun t => ne_of_gt (stereoCoord_denom_pos t)
  have hcoord : Continuous (fun t : ℂ => stereoCoord t) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact Continuous.div (continuous_const.mul Complex.continuous_re) hden hne
    · exact Continuous.div (continuous_const.mul Complex.continuous_im) hden hne
    · exact Continuous.div (((Complex.continuous_re.mul Complex.continuous_re).add
        (Complex.continuous_im.mul Complex.continuous_im)).sub continuous_const)
        hden hne
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hcoord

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
    exact ((continuous_apply 1).comp continuous_subtype_val).isOpen_preimage _ isOpen_ne
  have hmem : x ∈ {y : projectiveCone 1 | y.val 1 ≠ 0} := hx1
  have hev : (fun y : projectiveCone 1 => coneSphereLift y)
      =ᶠ[nhds x] (fun y : projectiveCone 1 =>
        (⟨stereoImageVec (y.val 0 / y.val 1), stereoCoord_mem (y.val 0 / y.val 1)⟩ :
          unitSphereType)) := by
    filter_upwards [(hopen.mem_nhds hmem)] with y hy
    have hread : coneToOptPt y = some (y.val 0 / y.val 1) := by
      simp [coneToOptPt, hy]
    show coneSphereLift y = _
    rw [coneSphereLift, hread]
    rfl
  have hz0 : Continuous (fun y : projectiveCone 1 => y.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have hz1 : Continuous (fun y : projectiveCone 1 => y.val 1) :=
    (continuous_apply 1).comp continuous_subtype_val
  have haffineOn : ContinuousOn (fun y : projectiveCone 1 => y.val 0 / y.val 1)
      {y : projectiveCone 1 | y.val 1 ≠ 0} :=
    ContinuousOn.div hz0.continuousOn hz1.continuousOn (fun y hy => hy)
  have hbranchOn : ContinuousOn (fun y : projectiveCone 1 =>
      (⟨stereoImageVec (y.val 0 / y.val 1), stereoCoord_mem (y.val 0 / y.val 1)⟩ :
        unitSphereType)) {y : projectiveCone 1 | y.val 1 ≠ 0} :=
    stereoSphere_continuous.comp_continuousOn haffineOn
  exact ContinuousAt.congr (ContinuousOn.continuousAt hbranchOn (hopen.mem_nhds hmem))
    hev.symm

/-- **THE STEREOGRAPHIC DISTANCE FROM THE NORTH POLE.** The squared
Euclidean distance from the stereographic image of `t` to the north pole
is exactly `4 / (normSq t + 1)`. -/
theorem dist_stereoImageVec_northPole_sq (t : ℂ) :
    ‖stereoImageVec t - ((GSTFiniteLineRiemann.northPole : unitSphereType) :
        EuclideanSpace ℝ (Fin 3))‖ ^ 2
      = 4 / (t.re * t.re + t.im * t.im + 1) := by
  have hnp : ((GSTFiniteLineRiemann.northPole : unitSphereType) :
      EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
    simp [GSTFiniteLineRiemann.northPole, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two]
  have h0 : (stereoImageVec t - ((GSTFiniteLineRiemann.northPole : unitSphereType) :
      EuclideanSpace ℝ (Fin 3))) 0
      = 2 * t.re / (t.re * t.re + t.im * t.im + 1) := by
    simp [stereoImageVec, stereoCoord, GSTFiniteLineRiemann.northPole, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two]
  have h1 : (stereoImageVec t - ((GSTFiniteLineRiemann.northPole : unitSphereType) :
      EuclideanSpace ℝ (Fin 3))) 1
      = 2 * t.im / (t.re * t.re + t.im * t.im + 1) := by
    simp [stereoImageVec, stereoCoord, GSTFiniteLineRiemann.northPole, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two]
  have h2 : (stereoImageVec t - ((GSTFiniteLineRiemann.northPole : unitSphereType) :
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
  have hxabspos : (0 : ℝ) < ‖x.val 0‖ := norm_pos_iff.mpr hx0
  show @ContinuousAt (projectiveCone 1) unitSphereType
      (PseudoMetricSpace.toUniformSpace.toTopologicalSpace)
      (PseudoMetricSpace.toUniformSpace.toTopologicalSpace) coneSphereLift x
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hmin : (0 : ℝ) < min (‖x.val 0‖ / 2) (‖x.val 0‖ * ε / 8) := by
    positivity
  refine ⟨min (‖x.val 0‖ / 2) (‖x.val 0‖ * ε / 8), hmin, ?_⟩
  intro y hy
  by_cases hy1 : y.val 1 = 0
  · have hlift : coneSphereLift y = GSTFiniteLineRiemann.northPole := by
      rw [coneSphereLift, coneToOptPt, if_pos hy1]
      rfl
    have hxval : coneSphereLift x = GSTFiniteLineRiemann.northPole := by
      rw [coneSphereLift, coneToOptPt, if_pos hx1]
      rfl
    rw [hlift, hxval, dist_self]
    exact hε
  · -- the ball readout: both coordinates are within the min-radius
    have hy0 : ‖y.val 0 - x.val 0‖ < ‖x.val 0‖ / 2 := by
      have hpi0 : dist (y.val) (x.val) <
          min (‖x.val 0‖ / 2) (‖x.val 0‖ * ε / 8) := hy
      have hpi := (dist_pi_lt_iff hmin).mp hpi0 0
      rw [Complex.dist_eq] at hpi
      have hle : min (‖x.val 0‖ / 2) (‖x.val 0‖ * ε / 8) ≤ ‖x.val 0‖ / 2 :=
        min_le_left _ _
      exact lt_of_lt_of_le hpi hle
    have hy1' : ‖y.val 1 - x.val 1‖ < ‖x.val 0‖ * ε / 8 := by
      have hpi0 : dist (y.val) (x.val) <
          min (‖x.val 0‖ / 2) (‖x.val 0‖ * ε / 8) := hy
      have hpi := (dist_pi_lt_iff hmin).mp hpi0 1
      rw [Complex.dist_eq] at hpi
      have hle : min (‖x.val 0‖ / 2) (‖x.val 0‖ * ε / 8) ≤ ‖x.val 0‖ * ε / 8 :=
        min_le_right _ _
      exact lt_of_lt_of_le hpi hle
    have hy1abs : ‖y.val 1‖ < ‖x.val 0‖ * ε / 8 := by
      rw [hx1, sub_zero] at hy1'
      exact hy1'
    have hy0abs : ‖y.val 0‖ ≥ ‖x.val 0‖ / 2 := by
      have htri := norm_add_le (y.val 0) (x.val 0 - y.val 0)
      have hrew : y.val 0 + (x.val 0 - y.val 0) = x.val 0 := by ring
      rw [hrew] at htri
      have hcomm : ‖x.val 0 - y.val 0‖ = ‖y.val 0 - x.val 0‖ := by
        have h1 : ‖x.val 0 - y.val 0‖ = ‖-(x.val 0 - y.val 0)‖ := (norm_neg _).symm
        rw [h1]
        congr 1
        ring
      rw [hcomm] at htri
      have hsub2 : ‖y.val 0 - x.val 0‖ ≤ ‖x.val 0‖ / 2 := le_of_lt hy0
      linarith
    -- the affine coordinate's normSq is large
    have hnormSq : Complex.normSq (y.val 0 / y.val 1) ≥ 16 / ε ^ 2 := by
      have habsdiv : ‖y.val 0 / y.val 1‖
          = ‖y.val 0‖ / ‖y.val 1‖ := by
        rw [norm_div]
      have hy1pos : (0 : ℝ) < ‖y.val 1‖ := norm_pos_iff.mpr hy1
      have hDpos : (0 : ℝ) < ‖x.val 0‖ * ε / 8 := by positivity
      have hcalc : ‖y.val 0‖ / ‖y.val 1‖ ≥ (‖x.val 0‖ / 2) / (‖x.val 0‖ * ε / 8) := by
        have h1 : ‖y.val 0‖ * (‖x.val 0‖ * ε / 8) ≥ (‖x.val 0‖ / 2) * ‖y.val 1‖ := by
          nlinarith [hy0abs, hy1abs, hy1pos, hxabspos, hDpos]
        exact (div_le_div_iff₀ hDpos hy1pos).mpr h1
      have hsimpl : (‖x.val 0‖ / 2) / (‖x.val 0‖ * ε / 8) = 4 / ε := by
        field_simp
        ring
      have hfinal : ‖y.val 0 / y.val 1‖ ≥ 4 / ε := by
        rw [habsdiv]
        linarith [hcalc, hsimpl]
      have hsq : (‖y.val 0 / y.val 1‖) ^ 2 ≥ (4 / ε) ^ 2 := by
        have hbase : (0 : ℝ) ≤ 4 / ε := by positivity
        have hnonneg : (0 : ℝ) ≤ ‖y.val 0 / y.val 1‖ := norm_nonneg _
        nlinarith [hfinal, mul_self_nonneg (4 / ε - ‖y.val 0 / y.val 1‖)]
      have hpow : ((4 : ℝ) / ε) ^ 2 = 16 / ε ^ 2 := by
        field_simp
        ring
      rw [hpow] at hsq
      have hns := Complex.normSq_eq_norm_sq (y.val 0 / y.val 1)
      linarith [hns, hsq]
    -- the lift value and the distance bound
    have hlift : coneSphereLift y
        = ⟨stereoImageVec (y.val 0 / y.val 1),
          stereoCoord_mem (y.val 0 / y.val 1)⟩ := by
      rw [coneSphereLift, coneToOptPt, if_neg hy1]
      rfl
    have hdistsq : ‖stereoImageVec (y.val 0 / y.val 1) - ((GSTFiniteLineRiemann.northPole :
        unitSphereType) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 < ε ^ 2 := by
      have hnormSq' := dist_stereoImageVec_northPole_sq (y.val 0 / y.val 1)
      have hconv : Complex.normSq (y.val 0 / y.val 1)
          = (y.val 0 / y.val 1).re * (y.val 0 / y.val 1).re
            + (y.val 0 / y.val 1).im * (y.val 0 / y.val 1).im := rfl
      rw [hconv] at hnormSq
      have hdenom : (y.val 0 / y.val 1).re * (y.val 0 / y.val 1).re
          + (y.val 0 / y.val 1).im * (y.val 0 / y.val 1).im + 1
          ≥ 16 / ε ^ 2 + 1 := by linarith
      have hbound : (4 : ℝ) / ((y.val 0 / y.val 1).re * (y.val 0 / y.val 1).re
          + (y.val 0 / y.val 1).im * (y.val 0 / y.val 1).im + 1) < ε ^ 2 := by
        have hpos : (0 : ℝ) < 16 / ε ^ 2 + 1 := by positivity
        have hDENpos : (0 : ℝ) < (y.val 0 / y.val 1).re * (y.val 0 / y.val 1).re
            + (y.val 0 / y.val 1).im * (y.val 0 / y.val 1).im + 1 := by
          have h1 : (0 : ℝ) ≤ (y.val 0 / y.val 1).re * (y.val 0 / y.val 1).re :=
            mul_self_nonneg _
          have h2 : (0 : ℝ) ≤ (y.val 0 / y.val 1).im * (y.val 0 / y.val 1).im :=
            mul_self_nonneg _
          linarith
        have hle : (4 : ℝ) / ((y.val 0 / y.val 1).re * (y.val 0 / y.val 1).re
            + (y.val 0 / y.val 1).im * (y.val 0 / y.val 1).im + 1)
            ≤ (4 : ℝ) / (16 / ε ^ 2 + 1) :=
          (div_le_div_iff₀ hDENpos hpos).mpr (by linarith)
        have hsimpl : (4 : ℝ) / (16 / ε ^ 2 + 1) < ε ^ 2 := by
          have hpos2 : (0 : ℝ) < ε ^ 2 := pow_pos hε 2
          rw [div_lt_iff₀ hpos]
          field_simp
          nlinarith [hpos2, hε]
        linarith [hle, hsimpl]
      rw [hnormSq']
      exact hbound
    have hxval : coneSphereLift x = GSTFiniteLineRiemann.northPole := by
      rw [coneSphereLift, coneToOptPt, if_pos hx1]
      rfl
    have hsub : dist (coneSphereLift y) (coneSphereLift x)
        = ‖stereoImageVec (y.val 0 / y.val 1) - ((GSTFiniteLineRiemann.northPole :
            unitSphereType) : EuclideanSpace ℝ (Fin 3))‖ := by
      rw [hlift, hxval]
      rfl
    rw [hsub]
    have hnorm : (0 : ℝ) ≤ ‖stereoImageVec (y.val 0 / y.val 1) -
        ((GSTFiniteLineRiemann.northPole : unitSphereType) :
          EuclideanSpace ℝ (Fin 3))‖ := norm_nonneg _
    have hpos : (0 : ℝ) < ε := hε
    have hsqnonneg : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg ε
    have he2 : (0 : ℝ) < ε ^ 2 := by positivity
    nlinarith [hdistsq, he2]

/-- **THE FORWARD CONTINUITY AT THE CONE LEVEL.** -/
theorem coneSphereLift_continuous : Continuous coneSphereLift := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx1 : x.val 1 = 0
  · exact coneSphereLift_pole_continuousAt hx1
  · exact coneSphereLift_nonpole_continuousAt hx1

/-- The stereographic lift respects the `ℂ*`-scaling setoid, through the
chart reading's own respect receipt. -/
theorem coneSphereLift_respect (x y : projectiveCone 1)
    (hxy : projectiveScaling 1 x y) : coneSphereLift x = coneSphereLift y :=
  congrArg coordToSphere (coneToOptPt_respect x y hxy)

/-- **THE DESCENDED MAP IS CONTINUOUS** (the coinduced quotient topology's
universal property — the corpus's green descent lemma
`Continuous.quotient_lift`). -/
theorem quotientSphereMap_continuous : Continuous quotientSphereMap := by
  have hlift : Continuous (Quotient.lift coneSphereLift coneSphereLift_respect) :=
    Continuous.quotient_lift coneSphereLift_continuous coneSphereLift_respect
  have hfun : quotientSphereMap
      = Quotient.lift coneSphereLift coneSphereLift_respect := by
    funext q
    refine Quotient.inductionOn q fun x => ?_
    rw [quotientSphereMap_mk]
    rfl
  rw [hfun]
  exact hlift

open CategoryTheory in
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
  have hsum : ((s : EuclideanSpace ℝ (Fin 3)) 0) * ((s : EuclideanSpace ℝ (Fin 3)) 0)
      + ((s : EuclideanSpace ℝ (Fin 3)) 1) * ((s : EuclideanSpace ℝ (Fin 3)) 1)
      = 1 - ((s : EuclideanSpace ℝ (Fin 3)) 2) * ((s : EuclideanSpace ℝ (Fin 3)) 2) := by
    nlinarith [hs]
  have hfac : (1 : ℝ) - ((s : EuclideanSpace ℝ (Fin 3)) 2) * ((s : EuclideanSpace ℝ (Fin 3)) 2)
      = (1 - (s : EuclideanSpace ℝ (Fin 3)) 2)
        * (1 + (s : EuclideanSpace ℝ (Fin 3)) 2) := by ring
  have hdiv : ∀ (a c : ℝ), c ≠ 0 → a / c * (a / c) = a * a / (c * c) := by
    intro a c hc
    field_simp
  show (sphereAffine s).re * (sphereAffine s).re
      + (sphereAffine s).im * (sphereAffine s).im
      = (1 + (s : EuclideanSpace ℝ (Fin 3)) 2)
        / (1 - (s : EuclideanSpace ℝ (Fin 3)) 2)
  simp only [sphereAffine]
  rw [hdiv _ _ hdenom, hdiv _ _ hdenom, ← add_div, hsum, hfac]
  field_simp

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
      exact one_ne_zero (h1.symm.trans (congrFun hzero 1))⟩

/-- The inverse map on the `ℂ*`-line space. -/
noncomputable def quotientConeMap (s : unitSphereType) : projectiveConeSpace 1 :=
  optToCone (sphereToCoord s)

/-- The inverse map computes at the lift. -/
theorem quotientConeMap_eq (s : unitSphereType) :
    quotientConeMap s = Quotient.mk (projectiveConeSetoid 1) (coneLiftOfSphere s) := by
  by_cases hpole : (s : EuclideanSpace ℝ (Fin 3)) 2 = 1
  · have hread : sphereToCoord s = none := by
      rw [sphereToCoord, if_pos hpole]
    rw [quotientConeMap, hread,
      show coneLiftOfSphere s = optToConePt none from if_pos hpole]
    rfl
  · have hread : sphereToCoord s = some (sphereAffine s) := by
      rw [sphereToCoord, if_neg hpole]
      rfl
    rw [quotientConeMap, hread,
      show coneLiftOfSphere s = optToConePt (some (sphereAffine s)) from if_neg hpole]
    rfl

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
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
      continuous_subtype_val).isOpen_preimage _ isOpen_ne
  have hmem : s ∈ {z : unitSphereType | (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} := hnp
  have hev : (fun z : unitSphereType => quotientConeMap z)
      =ᶠ[nhds s] (fun z : unitSphereType =>
        Quotient.mk (projectiveConeSetoid 1)
          (⟨fun j => if j = 0 then sphereAffine z else 1, by
            intro hzero
            have hfin : (1 : Fin (1 + 1)) ≠ 0 := by
              intro h; exact absurd (congrArg Fin.val h) (by simp)
            have h1 : (fun j : Fin (1 + 1) =>
                if j = 0 then sphereAffine z else (1 : ℂ)) 1 = 1 := by simp [hfin]
            exact one_ne_zero (h1.symm.trans (congrFun hzero 1))⟩ : projectiveCone 1)) := by
    filter_upwards [(hopen.mem_nhds hmem)] with z hz
    have := quotientConeMap_eq z
    rw [this,
      show coneLiftOfSphere z = optToConePt (some (sphereAffine z)) from if_neg hz]
    rfl
  have hmk : @Continuous (projectiveCone 1) (projectiveConeSpace 1)
      (projectiveCone_topologicalSpace 1) (projectiveConeSpace_topologicalSpace 1)
      (Quotient.mk (projectiveConeSetoid 1)) :=
    continuous_coinduced_rng
  have h_read' : Continuous (fun z :
      {z : unitSphereType // (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} =>
      (fun j : Fin (1 + 1) => if j = 0 then sphereAffine (↑z : unitSphereType) else (1 : ℂ))) := by
    have hz0 : Continuous (fun z :
          {z : unitSphereType // (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} =>
        ((↑(↑z) : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hz1 : Continuous (fun z :
          {z : unitSphereType // (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} =>
        ((↑(↑z) : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hz2 : Continuous (fun z :
          {z : unitSphereType // (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} =>
        ((↑(↑z) : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hne : ∀ z : {z : unitSphereType // (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1},
        (1 : ℝ) - ((↑(↑z) : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 :=
      fun z => sub_ne_zero_of_ne (Ne.symm z.2)
    have hE : Continuous (fun p : ℝ × ℝ => Complex.mk p.1 p.2) := by
      have hco : (fun p : ℝ × ℝ => Complex.mk p.1 p.2)
          = fun p : ℝ × ℝ =>
            Complex.ofReal p.1 + Complex.I * Complex.ofReal p.2 := by
        funext p
        rw [Complex.ext_iff]
        constructor
        · simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        · simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [hco]
      exact (Complex.continuous_ofReal.comp continuous_fst).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
    refine continuous_pi fun j => ?_
    fin_cases j
    · show Continuous (fun z :
          {z : unitSphereType // (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} =>
          sphereAffine (↑z : unitSphereType))
      have hident : (fun z :
            {z : unitSphereType // (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} =>
            sphereAffine (↑z : unitSphereType))
          = (fun p : ℝ × ℝ => Complex.mk p.1 p.2) ∘
            (fun z : {z : unitSphereType // (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} =>
              (((↑(↑z) : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 0
                  / (1 - ((↑(↑z) : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2),
               ((↑(↑z) : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 1
                  / (1 - ((↑(↑z) : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2))) := rfl
      rw [hident]
      exact hE.comp ((hz0.div (continuous_const.sub hz2) hne).prodMk
        (hz1.div (continuous_const.sub hz2) hne))
    · show Continuous (fun _ :
          {z : unitSphereType // (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} => (1 : ℂ))
      exact continuous_const
  have hconeOn : ContinuousOn (fun z : unitSphereType =>
      (⟨fun j => if j = 0 then sphereAffine z else (1 : ℂ), by
        intro hzero
        have hfin : (1 : Fin (1 + 1)) ≠ 0 := by
          intro h; exact absurd (congrArg Fin.val h) (by simp)
        have h1 : (fun j : Fin (1 + 1) =>
            if j = 0 then sphereAffine z else (1 : ℂ)) 1 = 1 := by simp [hfin]
        exact one_ne_zero (h1.symm.trans (congrFun hzero 1))⟩ : projectiveCone 1))
      {z : unitSphereType | (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_induced_rng.mpr h_read'
  have hcompOn : ContinuousOn (fun z : unitSphereType =>
      Quotient.mk (projectiveConeSetoid 1)
        (⟨fun j => if j = 0 then sphereAffine z else (1 : ℂ), by
          intro hzero
          have hfin : (1 : Fin (1 + 1)) ≠ 0 := by
            intro h; exact absurd (congrArg Fin.val h) (by simp)
          have h1 : (fun j : Fin (1 + 1) =>
              if j = 0 then sphereAffine z else (1 : ℂ)) 1 = 1 := by simp [hfin]
          exact one_ne_zero (h1.symm.trans (congrFun hzero 1))⟩ : projectiveCone 1))
      {z : unitSphereType | (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} :=
    hmk.comp_continuousOn hconeOn
  exact ContinuousAt.congr
    (ContinuousOn.continuousAt hcompOn (hopen.mem_nhds hmem)) hev.symm

/-- **THE INVERSE'S POLE CONTINUITY (THE TUBE ARGUMENT).** -/
theorem quotientConeMap_continuousAt_pole :
    ContinuousAt quotientConeMap GSTFiniteLineRiemann.northPole := by
  have hp2 : ((GSTFiniteLineRiemann.northPole : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
    simp [GSTFiniteLineRiemann.northPole, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two]
  have hq₀ : quotientConeMap GSTFiniteLineRiemann.northPole
      = Quotient.mk (projectiveConeSetoid 1)
        (⟨coneEZero 1, coneEZero_ne_zero 1⟩ : projectiveCone 1) := by
    rw [quotientConeMap_eq,
      show coneLiftOfSphere GSTFiniteLineRiemann.northPole
        = optToConePt none from if_pos hp2]
    rfl
  have hmk : @Continuous (projectiveCone 1) (projectiveConeSpace 1)
      (projectiveCone_topologicalSpace 1) (projectiveConeSpace_topologicalSpace 1)
      (Quotient.mk (projectiveConeSetoid 1)) :=
    continuous_coinduced_rng
  show Filter.Tendsto quotientConeMap (nhds GSTFiniteLineRiemann.northPole)
      (nhds (quotientConeMap GSTFiniteLineRiemann.northPole))
  rw [Filter.tendsto_def]
  intro V hV
  obtain ⟨t, htsub, htopen, htmem⟩ := mem_nhds_iff.mp hV
  have ht'open : IsOpen ((fun v : projectiveCone 1 =>
      Quotient.mk (projectiveConeSetoid 1) v) ⁻¹' t) :=
    hmk.isOpen_preimage t htopen
  have hv₀mem : (⟨coneEZero 1, coneEZero_ne_zero 1⟩ : projectiveCone 1) ∈
      (fun v : projectiveCone 1 =>
        Quotient.mk (projectiveConeSetoid 1) v) ⁻¹' t := by
    show Quotient.mk (projectiveConeSetoid 1)
        (⟨coneEZero 1, coneEZero_ne_zero 1⟩ : projectiveCone 1) ∈ t
    rw [← hq₀]
    exact htmem
  obtain ⟨r₀, hr₀pos, hr₀⟩ :=
    Metric.isOpen_iff.mp ht'open _ hv₀mem
  have hTopen : IsOpen {z : unitSphereType |
      (1 - r₀ ^ 2) / (1 + r₀ ^ 2) < (z : EuclideanSpace ℝ (Fin 3)) 2} := by
    have hpre : {z : unitSphereType |
        (1 - r₀ ^ 2) / (1 + r₀ ^ 2) < (z : EuclideanSpace ℝ (Fin 3)) 2}
        = (fun z : unitSphereType => (z : EuclideanSpace ℝ (Fin 3)) 2) ⁻¹'
          (Set.Ioi ((1 - r₀ ^ 2) / (1 + r₀ ^ 2))) := rfl
    rw [hpre]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
      continuous_subtype_val).isOpen_preimage _ isOpen_Ioi
  have hTmem : GSTFiniteLineRiemann.northPole ∈ {z : unitSphereType |
      (1 - r₀ ^ 2) / (1 + r₀ ^ 2) < (z : EuclideanSpace ℝ (Fin 3)) 2} := by
    show (1 - r₀ ^ 2) / (1 + r₀ ^ 2) <
      ((GSTFiniteLineRiemann.northPole : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2
    have hr₀2 : (0 : ℝ) < r₀ ^ 2 := by positivity
    rw [hp2, div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + r₀ ^ 2)]
    linarith [hr₀2]
  filter_upwards [(hTopen.mem_nhds hTmem)] with z hz
  by_cases hz2 : ((z : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2 = 1
  · rw [eq_northPole_of_pole hz2]
    exact htsub htmem
  · have hzlt : (1 - r₀ ^ 2) / (1 + r₀ ^ 2) <
        ((z : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2 := hz
    have hdenompos : (0 : ℝ) < 1 - ((z : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2 :=
      sphere_denom_pos hz2
    have hr₀sqpos : (0 : ℝ) < r₀ ^ 2 := by positivity
    have hr₀one : (0 : ℝ) < 1 + r₀ ^ 2 := by positivity
    rw [div_lt_iff₀ hr₀one] at hzlt
    have hz' : (1 : ℝ) - r₀ ^ 2 <
        ((z : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2
          + ((z : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2 * r₀ ^ 2 := by
      have hmul : ((z : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2 * (1 + r₀ ^ 2)
          = ((z : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2
            + ((z : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2 * r₀ ^ 2 := by ring
      linarith
    have hstep1 : (1 : ℝ) / r₀ ^ 2 <
        (1 + ((z : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2)
          / (1 - ((z : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2) := by
      rw [div_lt_div_iff₀ hr₀sqpos hdenompos]
      have h2 : (1 + ((z : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2) * r₀ ^ 2
          = r₀ ^ 2
            + ((z : unitSphereType) : EuclideanSpace ℝ (Fin 3)) 2 * r₀ ^ 2 := by ring
      nlinarith [hz', h2]
    have hstep2 : Complex.normSq (sphereAffine z) > 1 / r₀ ^ 2 := by
      rw [sphereAffine_normSq z hz2]
      exact hstep1
    have habs2 : ‖sphereAffine z‖ ^ 2 > 1 / r₀ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      exact hstep2
    have hLabs : (1 : ℝ) < ‖sphereAffine z‖ * r₀ := by
      have hA : (0 : ℝ) ≤ ‖sphereAffine z‖ := norm_nonneg _
      have hexp : (‖sphereAffine z‖ * r₀) ^ 2
          = (‖sphereAffine z‖) ^ 2 * r₀ ^ 2 := by ring
      have hcal : (1 : ℝ) / r₀ ^ 2 * r₀ ^ 2 = 1 := by field_simp
      have hsq : (‖sphereAffine z‖ * r₀) ^ 2 > 1 := by
        rw [hexp]
        nlinarith [habs2, hcal, hr₀sqpos]
      by_contra hcon
      push_neg at hcon
      have h1x : (0 : ℝ) ≤ 1 + ‖sphereAffine z‖ * r₀ := by
        nlinarith [hA, hr₀pos]
      have hle : (‖sphereAffine z‖ * r₀) ^ 2 ≤ 1 := by
        nlinarith [hcon, h1x]
      exact (not_le.mpr hsq) hle
    have hLne : sphereAffine z ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero, zero_mul] at hLabs
      exact absurd hLabs (by norm_num)
    have hzfin : (0 : Fin (1 + 1)) ≠ 1 := by
      intro h; exact absurd (congrArg Fin.val h) (by simp)
    obtain ⟨w, hw0, hw1, hwmk⟩ : ∃ w : projectiveCone 1,
        w.val 0 = (1 : ℂ) ∧ w.val 1 = (sphereAffine z)⁻¹ ∧
        quotientConeMap z = Quotient.mk (projectiveConeSetoid 1) w := by
      refine ⟨⟨fun j => if j = 0 then (1 : ℂ) else (sphereAffine z)⁻¹, ?_⟩, ?_, ?_, ?_⟩
      · intro hzero
        have h3 : (fun j : Fin (1 + 1) =>
            if j = 0 then (1 : ℂ) else (sphereAffine z)⁻¹) 1
            = (sphereAffine z)⁻¹ := by
          show (if (1 : Fin (1 + 1)) = 0 then (1 : ℂ) else (sphereAffine z)⁻¹)
              = (sphereAffine z)⁻¹
          rw [if_neg (fun h => hzfin h.symm)]
        apply inv_ne_zero hLne
        exact h3.symm.trans (congrFun hzero 1)
      · show (if (0 : Fin (1 + 1)) = 0 then (1 : ℂ) else (sphereAffine z)⁻¹) = 1
        rw [if_pos rfl]
      · show (if (1 : Fin (1 + 1)) = 0 then (1 : ℂ) else (sphereAffine z)⁻¹)
            = (sphereAffine z)⁻¹
        rw [if_neg (fun h => hzfin h.symm)]
      · rw [quotientConeMap_eq]
        refine Quotient.sound ⟨(sphereAffine z)⁻¹, inv_ne_zero hLne, ?_⟩
        have hbranch : coneLiftOfSphere z
            = (⟨fun j => if j = 0 then sphereAffine z else (1 : ℂ), by
                intro hzero
                have hfin : (1 : Fin (1 + 1)) ≠ 0 := by
                  intro h; exact absurd (congrArg Fin.val h) (by simp)
                have h1 : (fun j : Fin (1 + 1) =>
                    if j = 0 then sphereAffine z else (1 : ℂ)) 1 = 1 := by simp [hfin]
                exact one_ne_zero (h1.symm.trans (congrFun hzero 1))⟩ : projectiveCone 1) := by
          rw [show coneLiftOfSphere z
              = optToConePt (some (sphereAffine z)) from if_neg hz2]
          rfl
        rw [hbranch]
        show (fun j : Fin (1 + 1) => if j = 0 then (1 : ℂ) else (sphereAffine z)⁻¹)
            = (sphereAffine z)⁻¹ • (fun j : Fin (1 + 1) =>
                if j = 0 then sphereAffine z else (1 : ℂ))
        funext j
        fin_cases j
        · show (if (0 : Fin (1 + 1)) = 0 then (1 : ℂ) else (sphereAffine z)⁻¹)
              = (sphereAffine z)⁻¹ * (if (0 : Fin (1 + 1)) = 0 then sphereAffine z else (1 : ℂ))
          rw [if_pos rfl, if_pos rfl, inv_mul_cancel₀ hLne]
        · show (if (1 : Fin (1 + 1)) = 0 then (1 : ℂ) else (sphereAffine z)⁻¹)
              = (sphereAffine z)⁻¹ * (if (1 : Fin (1 + 1)) = 0 then sphereAffine z else (1 : ℂ))
          rw [if_neg (fun h => hzfin h.symm), if_neg (fun h => hzfin h.symm), mul_one]
    have hwball : w ∈ Metric.ball
        (⟨coneEZero 1, coneEZero_ne_zero 1⟩ : projectiveCone 1) r₀ := by
      show dist w (⟨coneEZero 1, coneEZero_ne_zero 1⟩ : projectiveCone 1) < r₀
      refine (dist_pi_lt_iff hr₀pos).mpr fun j => ?_
      fin_cases j
      · have hv0 : ((⟨coneEZero 1, coneEZero_ne_zero 1⟩ : projectiveCone 1).val) 0 = 1 :=
          coneEZero_zero 1
        show dist (w.val 0) (((⟨coneEZero 1, coneEZero_ne_zero 1⟩ : projectiveCone 1).val) 0)
            < r₀
        rw [hw0, hv0, dist_self]
        exact hr₀pos
      · have hfin : (1 : Fin (1 + 1)) ≠ 0 := by
          intro h; exact absurd (congrArg Fin.val h) (by simp)
        have hv1 : ((⟨coneEZero 1, coneEZero_ne_zero 1⟩ : projectiveCone 1).val) 1 = 0 := by
          show coneEZero 1 1 = 0
          simp [coneEZero, hfin]
        show dist (w.val 1) (((⟨coneEZero 1, coneEZero_ne_zero 1⟩ : projectiveCone 1).val) 1)
            < r₀
        rw [hw1, hv1, Complex.dist_eq, sub_zero, norm_inv,
          inv_eq_one_div, div_lt_iff₀ (norm_pos_iff.mpr hLne)]
        have hcomm : r₀ * ‖sphereAffine z‖
            = ‖sphereAffine z‖ * r₀ := mul_comm _ _
        linarith
    have hwt' : w ∈ (fun v : projectiveCone 1 =>
        Quotient.mk (projectiveConeSetoid 1) v) ⁻¹' t := hr₀ hwball
    show quotientConeMap z ∈ V
    rw [hwmk]
    exact htsub hwt'

/-- **THE INVERSE MAP IS CONTINUOUS.** -/
theorem quotientConeMap_continuous : Continuous quotientConeMap := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hpole : (s : EuclideanSpace ℝ (Fin 3)) 2 = 1
  · rw [eq_northPole_of_pole hpole]
    exact quotientConeMap_continuousAt_pole
  · exact quotientConeMap_continuousAt_nonpole hpole

open CategoryTheory in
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

open CategoryTheory in
/-- **THE FIRST CANCELLATION LAW (morphism level).** -/
theorem plSphereHopf_comp_inv :
    plSphereHopf ≫ plSphereHopfInv = 𝟙 _ :=
  TopCat.ext fun p => plConeOfPt_plSphereOfPt p

open CategoryTheory in
/-- **THE SECOND CANCELLATION LAW (morphism level).** -/
theorem plSphereHopfInv_comp :
    plSphereHopfInv ≫ plSphereHopf = 𝟙 _ :=
  TopCat.ext fun s => plSphereOfPt_plConeOfPt s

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
  rw [plSphereHopfInv_comp, cohomologyPullbackOf_id]

/-- **THE SECOND ISO RECEIPT.** -/
theorem plConePushback_comp_pullback (k : ℕ) :
    (plConePullback k).comp (plConePushback k) = LinearMap.id := by
  rw [show plConePullback k = cohomologyPullbackOf plSphereHopf k from rfl,
    show plConePushback k = cohomologyPullbackOf plSphereHopfInv k from rfl,
    ← cohomologyPullbackOf_comp]
  rw [plSphereHopf_comp_inv, cohomologyPullbackOf_id]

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
  have hid : ((plConePushback 2).comp (plConePullback 2)) ω
      = (plConePushback 2) (ambientLineClassOf ω) := rfl
  have hB : ω = ((plConePushback 2).comp (plConePullback 2)) ω := by
    rw [plConePullback_comp_pushback, LinearMap.id_apply]
  have hC : (plConePushback 2) (ambientLineClassOf ω)
      = (0 : singularCohomologyOf (TopCat.of unitSphereType) 2) := by
    rw [hzero]
    exact map_zero (plConePushback 2)
  exact hB.trans (hid.trans hC)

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
    rationalHodgeSubspace ((ambientLineChartDatum (ambientLineClassOf ω)).hodgeBigrading 1) ≠ ⊥ :=
  ambientLineChart_live_one _ (ambientLineClassOf_ne_zero ω hω)

/-- **A LIVE AMBIENT LINE CHART DATUM EXISTS, UNCONDITIONALLY.** -/
theorem exists_live_ambient_line_chart :
    ∃ κ : RationalSingularCohomology (projectiveWorldAnalytification 1) 2,
      rationalHodgeSubspace ((ambientLineChartDatum κ).hodgeBigrading 1) ≠ ⊥ := by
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
