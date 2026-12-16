import Mathlib
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import GSTGeometricRealizationStage2F
import GSTG0GateDischargeGAGA
import GSTProjectivePointsGate
import GSTProjectiveHodgeBigrading
import GSTComponentCohomologyZero

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# WAVE 10 - LANE 10-a: THE AMBIENT PROJECTIVE ANALYTIC CONNECTEDNESS

The named next strike of the wave-9 round record
(`research/proof-assembly/wave9/ROUND.md`, strike 2 in dependency order):
**C-0's connectedness input at the ambient carrier** — path-joinedness of
the honest cone-quotient analytification of every ambient projective
world, all `n` at once, with NO hypothesis.

## What is constructed (unconditionally, all n at once)

1. **The punctured cone is path-joined** (`coneJoinPath`): any two points
   of `projectiveCone n = ℂ^{n+1} \ {0}` are joined by a path — the direct
   affine segment when it avoids the origin, and the two-segment detour
   through the quarter-rotation `i • x` when it does not.  The segment
   `(1-t) x + t y` meets the origin iff `y` is a negative real multiple of
   `x` (coordinate algebra), and in exactly that case both detour
   segments avoid the origin: their scalar multipliers
   `c₁(t) = (1-t) + t i` and `c₂(t) = (1-t) i + t d` (`d < 0` real) have
   real and imaginary parts that cannot vanish simultaneously.

2. **The cone-quotient space is path-joined** (`coneSpaceJoinPath`):
   representatives are chosen, joined in the cone, and the path is mapped
   through the continuous quotient map.

3. **The ambient analytification is path-joined** (`ambientJoinPath`):
   the honest pullback topology of the wave-8 analytification is induced
   along the ambient cone equivalence (the wave-8 gate equivalence
   composed with the identity-coercion through the wave-9 packaging), so
   the inverse equivalence is continuous by the induced-topology
   universal property, and cone paths pull back to ambient paths.  The
   joinedness is stated over the honest complex-point carrier carrying
   the wave-8 `honestTopology` as a local instance (the carrier IS the
   analytification space: the GAGA module's `analytificationSpace_coe`
   is `rfl`), which keeps every instance synthesis local and explicit.

4. **The C-0 row** (`c0_ambient_connectedness_row`): the connectedness
   input of the C-0 weight-zero gate, CONSTRUCTED at every ambient
   projective world — together with the transposed H⁰ monogenicity
   reduction (`mono_zero_of_pathJoined`): a nonzero degree-zero class of
   the honest ambient analytification generates H⁰ as a ℚ-module.  The
   reduction is the verbatim transposition of the quadric scaffold's
   kernel-checked `mono_of_pathJoined`
   (`GSTQuadricClassScaffold.lean:97-161`, the M = 1 case of the
   finite-line weight-zero span law) onto the ambient carrier, over the
   wave-46 component H⁰ machine `componentCohomologyZeroEquiv`
   (`GSTComponentCohomologyZero.lean:492`).

## Engineering notes (the round-1/2 CI receipts)

`Path` is data: every joinedness deliverable is carried by a
`noncomputable def` producing paths, and the PROPOSITIONS the module
states are the `Nonempty (Path x y)` wrappers and the reduction
theorems.  Prop-eliminations that produce data go through
`Classical.choose` (the axiom receipt remains `[propext,
Classical.choice, Quot.sound]`).  Continuity into the punctured cone
goes through the subtype's induced topology
(`continuous_induced_rng.mpr` on `Subtype.val`), the pinned
`continuous_subtype_val` for the unit-interval coe, and the wave-8
coinduced quotient map's pinned `continuous_coinduced_rng`.

## The honest classical grade of this row

The wave-9 record names TWO classical inputs of C-0 at the ambient rows:
(1) the connectedness input — CONSTRUCTED HERE, no hypothesis, all `n`;
(2) the augmentation reading (the fundamental component cycle's class is
the nonzero generator κ 0) — the G0-C weight-0 nonvanishing row, NOT
touched here; `mono_zero_of_pathJoined` consumes it as the explicit
`κ ≠ 0` premise exactly as the quadric scaffold does.

The two generic reduction lemmas of the quadric class scaffold
(`subsingleton_zerothHomotopy_of_pathJoined`, stated for an arbitrary
topological space, and the mono reduction body) are mirrored verbatim
over the active cone here, per the campaign's own restatement convention
(the closure modules' precedent: kernel-checked originals restated over
active-cone pieces rather than imported across cones) —
`GSTQuadricClassScaffold` itself is not in this module's import cone.

Zero placeholder tokens anywhere in this module.  The GitHub CI lane
owns the kernel check.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTGeometricRealizationStage2F
open GSTG0GateDischargeGAGA
open GSTProjectivePointsGate
open GSTProjectiveHodgeBigrading
open GSTComponentCohomologyZero

namespace GSTProjectiveAnalyticConnectedness

/-! ## §0 The scalar workhorses -/

/-- **SCALAR CANCELLATION IN THE PUNCTURED CONE.**  A nonzero ℂ-vector
times a scalar vanishes iff the scalar vanishes. -/
theorem cone_smul_eq_zero_iff {k : ℕ} {s : ℂ} {v : Fin (k + 1) → ℂ}
    (hv : v ≠ 0) : s • v = 0 ↔ s = 0 := by
  constructor
  · intro h
    by_contra hs
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
    have hcoe : (s • v) j = 0 := by
      have hvj := congrFun h j
      simpa using hvj
    simp only [Pi.smul_apply, smul_eq_mul] at hcoe
    rcases mul_eq_zero.mp hcoe with h1 | h1
    · exact hs h1
    · exact hj h1
  · intro h
    rw [h, zero_smul]

/-- The nonzero-scalar form: a nonzero scalar acting on a nonzero vector
is nonzero. -/
theorem cone_smul_ne_zero {k : ℕ} {s : ℂ} {v : Fin (k + 1) → ℂ}
    (hv : v ≠ 0) (hs : s ≠ 0) : s • v ≠ 0 := by
  intro h
  exact hs ((cone_smul_eq_zero_iff hv).mp h)

/-- The unit-interval bounds through the `Icc` membership (this pin's
`unitInterval` carries no `coe_nonneg`/`coe_le_one` lemmas). -/
theorem unitInterval_bounds (t : unitInterval) :
    (0 : ℝ) ≤ ((t : unitInterval) : ℝ) ∧ (((t : unitInterval) : ℝ) ≤ 1) := by
  have hmem : ((t : unitInterval) : ℝ) ∈ Set.Icc (0 : ℝ) (1 : ℝ) := t.2
  exact Set.mem_Icc.mp hmem

/-! ## §1 The segment path in the punctured cone -/

/-- **THE SEGMENT PATH.**  The straight affine segment in the punctured
cone, under the pointwise nonvanishing hypothesis.  The scalar action is
spelled through `Complex.ofReal` so every reduction below is plain
commutative-ring algebra. -/
noncomputable def coneSegmentPath (n : ℕ) (x y : projectiveCone n)
    (h : ∀ t : unitInterval,
      Complex.ofReal (1 - (t : ℝ)) • x.val + Complex.ofReal (t : ℝ) • y.val ≠ 0) :
    Path x y where
  toFun t := ⟨Complex.ofReal (1 - (t : ℝ)) • x.val + Complex.ofReal (t : ℝ) • y.val,
    h t⟩
  continuous_toFun := by
    have hbase : Continuous (fun t : unitInterval =>
        Complex.ofReal (1 - (t : ℝ)) • x.val + Complex.ofReal (t : ℝ) • y.val) := by
      apply continuous_pi
      intro j
      have hc : Continuous (fun t : unitInterval => Complex.ofReal ((t : ℝ))) :=
        Complex.continuous_ofReal.comp continuous_subtype_val
      have h1 : Continuous (fun t : unitInterval => Complex.ofReal (1 - (t : ℝ))) :=
        Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_subtype_val)
      have hx : Continuous (fun t : unitInterval => x.val j) := continuous_const
      have hy : Continuous (fun t : unitInterval => y.val j) := continuous_const
      exact (h1.smul hx).add (hc.smul hy)
    apply continuous_induced_rng.mpr
    exact hbase
  source' := by
    apply Subtype.ext
    show Complex.ofReal (1 - ((⟨0, by norm_num⟩ : unitInterval) : ℝ)) • x.val +
        Complex.ofReal ((⟨0, by norm_num⟩ : unitInterval) : ℝ) • y.val = x.val
    have h0 : ((⟨0, by norm_num⟩ : unitInterval) : ℝ) = 0 := rfl
    rw [h0]
    simp [one_smul, zero_smul, add_zero]
  target' := by
    apply Subtype.ext
    show Complex.ofReal (1 - ((⟨1, by norm_num⟩ : unitInterval) : ℝ)) • x.val +
        Complex.ofReal ((⟨1, by norm_num⟩ : unitInterval) : ℝ) • y.val = y.val
    have h1 : ((⟨1, by norm_num⟩ : unitInterval) : ℝ) = 1 := rfl
    rw [h1]
    simp [zero_smul, one_smul, add_zero]

/-! ## §2 The segment reductions (the scalar multipliers) -/

/-- **THE ROTATED-POINT SEGMENT REASSEMBLES.**  The segment from `x`
toward the quarter-rotated point `i • x` is the scalar multiple of `x`
with the multiplier `c₁(t) = (1 - t) + t i`. -/
theorem cone_segment_rotate (n : ℕ) (x : projectiveCone n) (t : unitInterval) :
    Complex.ofReal (1 - (t : ℝ)) • x.val + Complex.ofReal (t : ℝ) • (Complex.I • x.val)
      = (Complex.ofReal (1 - (t : ℝ)) + Complex.ofReal (t : ℝ) * Complex.I) • x.val := by
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_smul]
  ring

/-- **THE DETOUR SEGMENT REASSEMBLES.**  The segment from the
quarter-rotated point `i • x` toward `y = d • x` (`d < 0` real) is the
scalar multiple of `x` with the multiplier `c₂(t) = (1-t) i + t d`. -/
theorem cone_segment_detour (n : ℕ) (x : projectiveCone n) (d : ℝ) (t : unitInterval) :
    Complex.ofReal (1 - (t : ℝ)) • (Complex.I • x.val)
      + Complex.ofReal (t : ℝ) • (Complex.ofReal d • x.val)
      = (Complex.ofReal (1 - (t : ℝ)) * Complex.I + Complex.ofReal (t : ℝ) * Complex.ofReal d)
        • x.val := by
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_smul]
  ring

/-- **THE ROTATION MULTIPLIER NEVER VANISHES.**  `c₁(t) = (1 - t) + t i`
has real part `1 - t` and imaginary part `t`; they cannot vanish
simultaneously on the unit interval. -/
theorem scalar_rotate_ne_zero (t : unitInterval) :
    Complex.ofReal (1 - (t : ℝ)) + Complex.ofReal (t : ℝ) * Complex.I ≠ 0 := by
  intro h
  obtain ⟨hre, him⟩ := Complex.ext_iff.mp h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im] at hre him
  ring_nf at hre him
  have ht01 := unitInterval_bounds t
  have e1 : ((t : unitInterval) : ℝ) = 1 := by linarith
  have e2 : ((t : unitInterval) : ℝ) = 0 := by linarith
  linarith

/-- **THE DETOUR MULTIPLIER NEVER VANISHES.**  `c₂(t) = (1 - t) i + t d`
with `d < 0` real has real part `t d` and imaginary part `1 - t`; a
simultaneous vanishing forces `t = 0` (from `d ≠ 0`) and `t = 1`
simultaneously. -/
theorem scalar_detour_ne_zero (t : unitInterval) {d : ℝ} (hd : d < 0) :
    Complex.ofReal (1 - (t : ℝ)) * Complex.I + Complex.ofReal (t : ℝ) * Complex.ofReal d
      ≠ 0 := by
  intro h
  obtain ⟨hre, him⟩ := Complex.ext_iff.mp h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im] at hre him
  ring_nf at hre him
  have ht01 := unitInterval_bounds t
  have hdne : d ≠ 0 := by
    intro h0
    rw [h0] at hd
    exact lt_irrefl 0 hd
  have e1 : ((t : unitInterval) : ℝ) = 0 := by
    rcases mul_eq_zero.mp hre with h1 | h1
    · exact h1
    · exact absurd h1 hdne
  have e2 : ((t : unitInterval) : ℝ) = 1 := by linarith
  linarith

/-! ## §3 The punctured cone is path-joined -/

/-- **THE QUARTER-ROTATION DETOUR POINT.**  The rotated cone point
`i • x`, nonzero by scalar cancellation. -/
def coneRotation (n : ℕ) (x : projectiveCone n) : projectiveCone n :=
  ⟨Complex.I • x.val, cone_smul_ne_zero x.2 Complex.I_ne_zero⟩

/-- **RECEIPT: the rotation point's value.** -/
theorem coneRotation_val (n : ℕ) (x : projectiveCone n) :
    (coneRotation n x).val = Complex.I • x.val :=
  rfl

/-- **THE DETOUR PATH.**  In the bad case — the direct segment vanishes at
`t₀`, forcing `y` to be the negative real multiple `d • x`, `d < 0` — the
two segments through the quarter-rotation `i • x` join `x` to `y`. -/
noncomputable def coneDetourPath (n : ℕ) (x y : projectiveCone n)
    (t₀ : unitInterval)
    (ht₀ : Complex.ofReal (1 - (t₀ : ℝ)) • x.val
        + Complex.ofReal (t₀ : ℝ) • y.val = 0) :
    Path x y := by
  -- The vanishing point lies strictly between the endpoints.
  have ht0ne : ((t₀ : unitInterval) : ℝ) ≠ 0 := by
    intro h0
    apply x.2
    have hx := ht₀
    rw [show ((t₀ : unitInterval) : ℝ) = 0 from h0] at hx
    simpa using hx
  have ht1ne : ((t₀ : unitInterval) : ℝ) ≠ 1 := by
    intro h1
    apply y.2
    have hy := ht₀
    rw [show ((t₀ : unitInterval) : ℝ) = 1 from h1] at hy
    simpa using hy
  have ht01 := unitInterval_bounds t₀
  have ht0pos : 0 < ((t₀ : unitInterval) : ℝ) := lt_of_le_of_ne ht01.1 ht0ne.symm
  have ht0lt1 : ((t₀ : unitInterval) : ℝ) < 1 := lt_of_le_of_ne ht01.2 ht1ne
  -- The bad case: y is the negative real multiple d • x, d < 0.
  have hyd : y.val = Complex.ofReal (-(1 - ((t₀ : unitInterval) : ℝ))
      / ((t₀ : unitInterval) : ℝ)) • x.val := by
    funext j
    have hj : Complex.ofReal (1 - ((t₀ : unitInterval) : ℝ)) * x.val j
        + Complex.ofReal (((t₀ : unitInterval) : ℝ)) * y.val j = 0 := by
      have hvj := congrFun ht₀ j
      simpa using hvj
    have hsplit : Complex.ofReal (-(1 - ((t₀ : unitInterval) : ℝ))
        / ((t₀ : unitInterval) : ℝ))
        = -(Complex.ofReal (1 - ((t₀ : unitInterval) : ℝ))
          * (Complex.ofReal (((t₀ : unitInterval) : ℝ)))⁻¹) := by
      rw [Complex.ofReal_div, Complex.ofReal_neg, div_eq_inv_mul]
      ring
    rw [Pi.smul_apply, smul_eq_mul, hsplit]
    -- multiply the goal through by the nonzero scalar and cancel:
    -- `y = -(A * B⁻¹) • x` follows from `B * y = -(A * x)` by the
    -- inverse-cancellation hypothesis (a polynomial identity).
    have e1 : Complex.ofReal (((t₀ : unitInterval) : ℝ)) * y.val j
        = -(Complex.ofReal (1 - ((t₀ : unitInterval) : ℝ)) * x.val j) := by
      linear_combination hj
    have hbb : Complex.ofReal (((t₀ : unitInterval) : ℝ))
        * ((Complex.ofReal (((t₀ : unitInterval) : ℝ)))⁻¹ * x.val j) = x.val j :=
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr ht0ne) (x.val j)
    have key : Complex.ofReal (((t₀ : unitInterval) : ℝ)) * y.val j
        = Complex.ofReal (((t₀ : unitInterval) : ℝ))
          * (-(Complex.ofReal (1 - ((t₀ : unitInterval) : ℝ))
            * (Complex.ofReal (((t₀ : unitInterval) : ℝ)))⁻¹) * x.val j) := by
      rw [e1]
      linear_combination Complex.ofReal (1 - ((t₀ : unitInterval) : ℝ)) * hbb
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht0ne) key
  have hpos : 0 < (1 - ((t₀ : unitInterval) : ℝ)) / ((t₀ : unitInterval) : ℝ) :=
    div_pos (by linarith) ht0pos
  have hd : (-(1 - ((t₀ : unitInterval) : ℝ))
      / ((t₀ : unitInterval) : ℝ)) < 0 := by
    rw [neg_div]
    linarith
  -- The quarter-rotation detour segments.
  have h1 : ∀ t : unitInterval,
      Complex.ofReal (1 - (t : ℝ)) • x.val
        + Complex.ofReal (t : ℝ) • (coneRotation n x).val ≠ 0 := by
    intro t
    rw [coneRotation_val, cone_segment_rotate n x t]
    exact cone_smul_ne_zero x.2 (scalar_rotate_ne_zero t)
  have h2 : ∀ t : unitInterval,
      Complex.ofReal (1 - (t : ℝ)) • (coneRotation n x).val
        + Complex.ofReal (t : ℝ) • y.val ≠ 0 := by
    intro t
    rw [coneRotation_val, hyd, cone_segment_detour n x _ t]
    exact cone_smul_ne_zero x.2 (scalar_detour_ne_zero t hd)
  exact (coneSegmentPath n x (coneRotation n x) h1).trans
    (coneSegmentPath n (coneRotation n x) y h2)

/-- **THE PUNCTURED CONE IS PATH-JOINED.**  Any two points of the
punctured cone `ℂ^{n+1} \ {0}` are joined by a path, for every ambient
dimension `n` at once.  The direct segment avoids the origin unless it
vanishes somewhere; in exactly that case the detour through the
quarter-rotation `i • x` applies. -/
noncomputable def coneJoinPath (n : ℕ) (x y : projectiveCone n) : Path x y := by
  by_cases hseg : ∀ t : unitInterval,
    Complex.ofReal (1 - (t : ℝ)) • x.val + Complex.ofReal (t : ℝ) • y.val ≠ 0
  · exact coneSegmentPath n x y hseg
  · have hbad : ∃ t : unitInterval,
        Complex.ofReal (1 - (t : ℝ)) • x.val
          + Complex.ofReal (t : ℝ) • y.val = 0 := by
      push_neg at hseg
      exact hseg
    exact coneDetourPath n x y (Classical.choose hbad) (Classical.choose_spec hbad)

/-! ## §4 The cone-quotient space is path-joined -/

/-- **THE CONE-QUOTIENT SPACE IS PATH-JOINED.**  Representatives are
chosen, joined in the cone, and the path is mapped through the continuous
quotient map. -/
noncomputable def coneSpaceJoinPath (n : ℕ) (q r : projectiveConeSpace n) : Path q r := by
  have ha : ∃ a : projectiveCone n, Quotient.mk (projectiveConeSetoid n) a = q :=
    Quotient.exists_rep q
  have hb : ∃ b : projectiveCone n, Quotient.mk (projectiveConeSetoid n) b = r :=
    Quotient.exists_rep r
  -- Repair round 7: the pinned-vintage `continuous_coinduced_rng` has the
  -- section-variable `f` implicit, so a bare `.map (continuous_coinduced_rng)`
  -- leaves `f` a postponed metavariable (the `Path q r` goal cannot determine
  -- it) and the elaborator dies with `typeclass instance problem is stuck`.
  -- The Mathlib-native fix (Constructions.lean's `continuous_quotient_mk'`
  -- pattern): give the continuity receipt its full type first — every
  -- topology argument spelled, so unification is pure defeq:
  -- `projectiveConeSpace_topologicalSpace n` IS
  -- `coinduced (Quotient.mk (projectiveConeSetoid n)) inferInstance`.
  have hcont : @Continuous (projectiveCone n) (projectiveConeSpace n)
      (projectiveCone_topologicalSpace n) (projectiveConeSpace_topologicalSpace n)
      (Quotient.mk (projectiveConeSetoid n)) :=
    continuous_coinduced_rng
  have hmap := (coneJoinPath n (Classical.choose ha) (Classical.choose hb)).map
    hcont
  rw [Classical.choose_spec ha, Classical.choose_spec hb] at hmap
  exact hmap

/-! ## §5 The ambient analytification is path-joined (carrier form) -/

/-- **THE HONEST TOPOLOGY AS A CARRIER-LEVEL INSTANCE.**  The wave-8
pullback topology, registered on the honest complex-point carrier so the
joinedness constructions elaborate at the honest topology directly.  The
space-level instance is the bundled form of the same topology — the
carrier IS the space (the GAGA module's `analytificationSpace_coe` is
`rfl`; the receipt below re-states it at the ambient world). -/
local instance ambientCarrierTopology (n : ℕ) :
    TopologicalSpace (ComplexPoint (projectiveWorld n)) :=
  honestTopology theProjectivePointsGate (projectiveWorld n)

/-- **THE AMBIENT IDENTITY COERCION.**  Every complex point of the
packaged ambient world, read through the identity closed immersion, is a
point of the bare projective space — a bijection (pure `𝟙` algebra). -/
def ambientPointsEquiv (n : ℕ) :
    ComplexPoint (projectiveWorld n) ≃ ProjectiveSpacePoint n where
  toFun := ambientPointOf (projectiveWorld n)
  invFun g := ⟨g.1, g.2⟩
  left_inv x := Subtype.ext (CategoryTheory.Category.id_comp x.1)
  right_inv g := Subtype.ext (CategoryTheory.Category.id_comp g.1)

/-- **THE AMBIENT CONE EQUIVALENCE.**  The inducing map of the honest
ambient topology — the wave-8 gate equivalence through the identity
coercion — as an equiv. -/
def ambientConeEquiv (n : ℕ) :
    ComplexPoint (projectiveWorld n) ≃ projectiveConeSpace n :=
  (ambientPointsEquiv n).trans (projectivePointsEquiv n)

/-- **RECEIPT: the inducing map IS the equivalence.**  The cone image
function of the wave-8 gate at the packaged world is the ambient cone
equivalence (definitional). -/
theorem coneImage_eq_ambientConeEquiv (n : ℕ) :
    (coneImage theProjectivePointsGate (projectiveWorld n)) = ⇑(ambientConeEquiv n) :=
  rfl

/-- **THE FORWARD CONTINUITY.**  The inducing map of the honest pullback
topology — the ambient cone equivalence — is continuous (the
`continuous_induced_dom` pattern of the corpus's tower homeomorphism,
`GSTInfiniteWorldClassification.lean`; the lambda-spelled form, the
pattern the symm-continuity below shares).  The cone-image spelling is
the `rfl` receipt above. -/
theorem ambientConeEquiv_continuous (n : ℕ) :
    Continuous (fun x : ComplexPoint (projectiveWorld n) =>
      ambientConeEquiv n x) := by
  have hcone : Continuous (fun x : ComplexPoint (projectiveWorld n) =>
      (coneImage theProjectivePointsGate (projectiveWorld n) x : projectiveConeSpace n)) :=
    continuous_induced_dom
  exact hcone

/-- **THE INVERSE CONTINUITY.**  The inverse equivalence is continuous by
the induced-topology universal property: composing with the inducing
map gives the identity on the cone space (the tower homeomorphism's
`continuous_induced_rng.mpr` pattern). -/
theorem ambientConeEquiv_symm_continuous (n : ℕ) :
    Continuous (fun z : projectiveConeSpace n => (ambientConeEquiv n).symm z) := by
  apply continuous_induced_rng.mpr
  change Continuous ((coneImage theProjectivePointsGate (projectiveWorld n)) ∘
    (fun z : projectiveConeSpace n => (ambientConeEquiv n).symm z))
  have hid : ((coneImage theProjectivePointsGate (projectiveWorld n)) ∘
      (fun z : projectiveConeSpace n => (ambientConeEquiv n).symm z)) = id := by
    funext z
    show (coneImage theProjectivePointsGate (projectiveWorld n))
        ((ambientConeEquiv n).symm z) = z
    rw [coneImage_eq_ambientConeEquiv n]
    exact (ambientConeEquiv n).apply_symm_apply z
  rw [hid]
  exact continuous_id

/-- **THE AMBIENT ANALYTIFICATION IS PATH-JOINED** (carrier form).  Cone
paths pull back along the continuous inverse equivalence to ambient
paths.  This is C-0's connectedness input at the ambient carrier,
CONSTRUCTED, no hypothesis, all `n` at once. -/
noncomputable def ambientJoinPath (n : ℕ) :
    ∀ x y : ComplexPoint (projectiveWorld n), Path x y := by
  intro x y
  have hmap := (coneSpaceJoinPath n (ambientConeEquiv n x) (ambientConeEquiv n y)).map
    (ambientConeEquiv_symm_continuous n)
  have h1 : (ambientConeEquiv n).symm ((ambientConeEquiv n) x) = x :=
    Equiv.symm_apply_apply (ambientConeEquiv n) x
  have h2 : (ambientConeEquiv n).symm ((ambientConeEquiv n) y) = y :=
    Equiv.symm_apply_apply (ambientConeEquiv n) y
  rw [h1, h2] at hmap
  exact hmap

/-- **THE AMBIENT ANALYTIFICATION IS PATH-CONNECTED** — the type-class
packaging at the honest carrier: the base point plus the joinedness of
every pair. -/
noncomputable instance ambientPathConnectedSpace (n : ℕ) :
    PathConnectedSpace (ComplexPoint (projectiveWorld n)) := by
  have hcone : Nonempty (projectiveConeSpace n) := projectiveConeSpace_nonempty n
  obtain ⟨q₀⟩ := hcone
  refine ⟨⟨(ambientPointsEquiv n).symm
      ((theProjectivePointsGate.equiv n).symm q₀)⟩, ?_⟩
  exact fun x y => ⟨ambientJoinPath n x y⟩

/-! ## §6 The transposed H⁰ monogenicity reduction (C-0's second face) -/

/-- **THE PATH-COMPONENT COLLAPSE.**  In a path-joined space the
path-component quotient is a subsingleton.  Verbatim mirror of the
kernel-checked `subsingleton_zerothHomotopy_of_pathJoined`
(`GSTQuadricClassScaffold.lean:76-82`). -/
theorem subsingleton_zerothHomotopy_of_pathJoined {X : Type} [TopologicalSpace X]
    (hpath : ∀ x y : X, Path x y) : Subsingleton (ZerothHomotopy X) := ⟨by
  intro a b
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
  exact ZerothHomotopy.sound (hpath x y)⟩

/-- **THE H⁰ MONOGENICITY REDUCTION AT THE AMBIENT CARRIER.**  A nonzero
degree-zero class of the honest ambient analytification generates H⁰ as
a ℚ-module, provided the carrier is path-joined at the honest topology.
The verbatim transposition of the quadric scaffold's kernel-checked
`mono_of_pathJoined` (`GSTQuadricClassScaffold.lean:97-161`) onto the
ambient carrier, over the wave-46 component H⁰ machine
(`componentCohomologyZeroEquiv`).  The nonzero-class premise is the
G0-C weight-0 nonvanishing row (the augmentation reading), consumed as
an explicit named input exactly as the quadric scaffold consumes it. -/
theorem mono_zero_of_pathJoined (n : ℕ)
    (κ : RationalSingularCohomology (projectiveWorldAnalytification n) 0)
    (hκ0 : κ ≠ 0)
    (hpath : ∀ x y : ComplexPoint (projectiveWorld n), Path x y) :
    ∀ x : RationalSingularCohomology (projectiveWorldAnalytification n) 0,
      ∃ r : ℚ, x = r • κ := by
  have hsub : Subsingleton (ZerothHomotopy ↥((projectiveWorldAnalytification n).space)) :=
    subsingleton_zerothHomotopy_of_pathJoined hpath
  have hnonempty : Nonempty
      (ZerothHomotopy ↥((projectiveWorldAnalytification n).space)) := by
    by_contra hne
    have hzero : componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ = 0 := by
      funext z
      exact absurd ⟨z⟩ hne
    exact hκ0 ((componentCohomologyZeroEquiv (projectiveWorldAnalytification n)).injective
      (hzero.trans
        (LinearEquiv.map_zero
          (componentCohomologyZeroEquiv (projectiveWorldAnalytification n))).symm))
  obtain ⟨z₀⟩ := hnonempty
  have hκ : ∀ z : ZerothHomotopy ↥((projectiveWorldAnalytification n).space),
      componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ z =
        componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ z₀ :=
    fun z => congrArg (componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ)
      (@Subsingleton.elim (ZerothHomotopy ↥((projectiveWorldAnalytification n).space))
        hsub z z₀)
  have hg0 : componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ z₀ ≠ 0 := by
    intro h
    apply hκ0
    apply (componentCohomologyZeroEquiv (projectiveWorldAnalytification n)).injective
    have hzero : componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ = 0 :=
      funext (fun z => (hκ z).trans h)
    exact hzero.trans
      (LinearEquiv.map_zero
        (componentCohomologyZeroEquiv (projectiveWorldAnalytification n))).symm
  intro x
  refine ⟨componentCohomologyZeroEquiv (projectiveWorldAnalytification n) x z₀ *
    (componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ z₀)⁻¹, ?_⟩
  apply (componentCohomologyZeroEquiv (projectiveWorldAnalytification n)).injective
  funext z
  have hx : componentCohomologyZeroEquiv (projectiveWorldAnalytification n) x z
      = componentCohomologyZeroEquiv (projectiveWorldAnalytification n) x z₀ :=
    congrArg (componentCohomologyZeroEquiv (projectiveWorldAnalytification n) x)
      (@Subsingleton.elim (ZerothHomotopy ↥((projectiveWorldAnalytification n).space))
        hsub z z₀)
  have hsmul : componentCohomologyZeroEquiv (projectiveWorldAnalytification n)
      ((componentCohomologyZeroEquiv (projectiveWorldAnalytification n) x z₀ *
        (componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ z₀)⁻¹) • κ)
      = (componentCohomologyZeroEquiv (projectiveWorldAnalytification n) x z₀ *
        (componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ z₀)⁻¹) •
        componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ :=
    LinearEquiv.map_smul (componentCohomologyZeroEquiv (projectiveWorldAnalytification n))
      _ κ
  calc componentCohomologyZeroEquiv (projectiveWorldAnalytification n) x z
      = componentCohomologyZeroEquiv (projectiveWorldAnalytification n) x z₀ := hx
    _ = (componentCohomologyZeroEquiv (projectiveWorldAnalytification n) x z₀ *
          (componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ z₀)⁻¹) *
          componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ z₀ := by
        rw [mul_assoc, inv_mul_cancel₀ hg0, mul_one]
    _ = (componentCohomologyZeroEquiv (projectiveWorldAnalytification n) x z₀ *
          (componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ z₀)⁻¹) *
          componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ z := by
        rw [hκ z]
    _ = (componentCohomologyZeroEquiv (projectiveWorldAnalytification n) x z₀ *
          (componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ z₀)⁻¹) •
          componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ z :=
        (smul_eq_mul _ _).symm
    _ = ((componentCohomologyZeroEquiv (projectiveWorldAnalytification n) x z₀ *
            (componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ z₀)⁻¹) •
          componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ) z :=
        (Pi.smul_apply _ _ z).symm
    _ = componentCohomologyZeroEquiv (projectiveWorldAnalytification n)
          ((componentCohomologyZeroEquiv (projectiveWorldAnalytification n) x z₀ *
            (componentCohomologyZeroEquiv (projectiveWorldAnalytification n) κ z₀)⁻¹) • κ) z :=
      congrArg (fun w : ZerothHomotopy ↥((projectiveWorldAnalytification n).space) → ℚ => w z)
        hsmul.symm

/-! ## §7 The assembled C-0 connectedness row -/

/-- **THE C-0 CONNECTEDNESS ROW AT THE AMBIENT CARRIER.**  For every
ambient projective world: the honest analytification is path-joined (the
`Nonempty (Path x y)` proposition carried by the `ambientJoinPath`
construction), and its H⁰ is monogenic in every nonzero degree-zero
class.  The connectedness input of the C-0 weight-zero gate is
CONSTRUCTED — no hypothesis, all `n` at once.  The remaining row of C-0
at the ambient carrier is the G0-C weight-0 nonvanishing reading
(`κ ≠ 0`), named in the module header. -/
theorem c0_ambient_connectedness_row (n : ℕ) :
    (∀ x y : ComplexPoint (projectiveWorld n), Nonempty (Path x y)) ∧
    (∀ κ : RationalSingularCohomology (projectiveWorldAnalytification n) 0, κ ≠ 0 →
      ∀ x : RationalSingularCohomology (projectiveWorldAnalytification n) 0,
        ∃ r : ℚ, x = r • κ) :=
  ⟨fun x y => ⟨ambientJoinPath n x y⟩,
    fun κ hκ => mono_zero_of_pathJoined n κ hκ (ambientJoinPath n)⟩

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check coneSegmentPath
#check coneDetourPath
#check coneJoinPath
#check coneSpaceJoinPath
#check ambientJoinPath
#check ambientPathConnectedSpace
#check mono_zero_of_pathJoined
#check c0_ambient_connectedness_row

#print axioms cone_smul_eq_zero_iff
#print axioms cone_smul_ne_zero
#print axioms unitInterval_bounds
#print axioms coneSegmentPath
#print axioms cone_segment_rotate
#print axioms cone_segment_detour
#print axioms scalar_rotate_ne_zero
#print axioms scalar_detour_ne_zero
#print axioms coneRotation
#print axioms coneRotation_val
#print axioms coneDetourPath
#print axioms coneJoinPath
#print axioms coneSpaceJoinPath
#print axioms ambientPointsEquiv
#print axioms ambientConeEquiv
#print axioms coneImage_eq_ambientConeEquiv
#print axioms ambientConeEquiv_continuous
#print axioms ambientConeEquiv_symm_continuous
#print axioms ambientJoinPath
#print axioms ambientPathConnectedSpace
#print axioms subsingleton_zerothHomotopy_of_pathJoined
#print axioms mono_zero_of_pathJoined
#print axioms c0_ambient_connectedness_row

end GSTProjectiveAnalyticConnectedness

end -- noncomputable section

/-!
MODULE STATUS (Wave 10, lane 10-a — the ambient analytic connectedness).
Zero placeholder tokens, zero kernel-bridging tactics, zero new axioms;
expected axiom set for every receipt above: `[propext,
Classical.choice, Quot.sound]` (the joinedness constructions are
`Classical.choose`-backed data — the standard axiom triple of every
CI-green module in this campaign).  REGISTRATION: registered as a NEW
ROOT of `GSTHodgeProofSpineLib` (lakefile.toml) with the module
inventory regenerated in the same commit (the wave-9 scar).  Import
cone: Mathlib + the wave-8/9 ambient cone (`GSTG0GateDischargeGAGA`,
`GSTProjectivePointsGate`, `GSTProjectiveHodgeBigrading`) + the wave-46
component machine (`GSTComponentCohomologyZero`, which itself imports
only `Mathlib` + `GSTGeometricRealizationStage2F`) — no `GSTTwelvePoint*`,
no `GSTHypothesisSpanning*`, no `GSTDegenerateFamilyRefutation`, no
`GSTUniversalClosure`, no quadric-scaffold import (its two generic
lemmas are mirrored verbatim per the campaign's restatement
convention).
-/
