/-
GLM-PROPOSED, unchecked.  (January work order, Wave 1, worker 4: physical boundary
additivity/locality for the actual incoming patches, including the baseline P0.)
No HC-PROOF imports: Mathlib-only.  No `sorry`, `admit`, `native_decide` or new axioms.
Companion report: research/glm/january-closure/W1-4-physical-boundary.md

Owner sources mirrored verbatim (tree 4b21d8a4; the Astra file is read at
origin/research/gst-astra-projection b846cf3a).  File:line in the docstrings.
* `GSTNativeCenteredPatchBirth.lean:11-14,73-79`            sectionAt / centered / sevenReturn
* `GSTCanonicalSevenAxisBridge.lean:22,25`, `waves/GSTNCohomology.lean:104-105`,
  `GSTNativeWaveIIExteriorBirth.lean:6-8`                    digit3 / carry4 / waveIIAmplitude / W
* `GSTGraphV2CoupledUFlux.lean:19-56,58-72,95-124,182-203`  State / stepWith / jumpWith /
  potentialWith / coupled flux laws / exact GST table
* `GST2DMixedEmergence.lean:9-23,34,49-60`, `waves/GSTWaveCohomology.lean:132-139`,
  `waves/GSTNCohomology.lean:175-183,223-225`, `GSTNativeMixedSurviveRectangle.lean:40-43`,
  `GSTNativeSurviveBoundaryCollision.lean:113-115`           cell arithmetic and pairings

Contents.
§1  the owner's section identities (`centered_eq`, `sevenReturn_eq`, `sevenReturn_states`).
§2  physical boundary additivity with localized interaction under EVERY ring homomorphism out
    of the carrier ring (in particular every jet read `R → R ⧸ P^m`), and the ideal form.
§3  the integer coefficient form (no baseline term, total coefficient `-7`; the earlier
    `+7 * P 0` statements were false and are corrected in session 037), and the exact value
    `+4` of the seven-return read on the owner's Wave-II amplitude at `t = 2`.
§4  the owner's telescoping boundary law, for arbitrary charge/carry data.
§5  the joint pair 34506/38940 and the calibration pair 61/79, by kernel `decide`.
§6  what a cycle-level seam match would require, as an abstract proposition.
-/
import Mathlib

open scoped BigOperators

namespace GLMJanW14

/-! ### §1 The owner's centered sections (ring elements of the carrier) -/

/-- `GSTNativeCenteredPatchBirth.sectionAt` (line 11), verbatim.  `H` is the baseline
section (the zero return `P0`), `a*f` and `b*g` the two incoming patches on the same
carrier ring, `a*b*f*g` the interaction. -/
def sectionAt {R : Type*} [CommRing R] (H f g a b : R) : R := H + a*f + b*g + a*b*f*g

/-- `GSTNativeCenteredPatchBirth.centered` (lines 12-14), verbatim.  The baseline
`sectionAt H f g 0 0` enters with coefficient `+1`. -/
def centered {R : Type*} [CommRing R] (H f g a b : R) : R :=
  sectionAt H f g a b - sectionAt H f g a 0 -
    sectionAt H f g 0 b + sectionAt H f g 0 0

/-- `GSTNativeCenteredPatchBirth.sevenReturn` (lines 73-74), verbatim. -/
def sevenReturn {R : Type*} [CommRing R] (H f g : R) : R :=
  4*centered H f g 2 1 + 3*centered H f g 1 2

/-- Owner `centered_eq` (lines 16-18): the mixed difference of the actual sections,
baseline included, is exactly the interaction `a*b*f*g`. -/
theorem centered_eq {R : Type*} [CommRing R] (H f g a b : R) : centered H f g a b = a*b*f*g := by
  unfold centered sectionAt
  ring

/-- Owner `sevenReturn_eq` (lines 76-79).  Interaction weight `4*(2*1) + 3*(1*2) = 14`. -/
theorem sevenReturn_eq {R : Type*} [CommRing R] (H f g : R) : sevenReturn H f g = 14*f*g := by
  unfold sevenReturn
  rw [centered_eq, centered_eq]
  ring

/-- The seven states on the carrier: the two interacting interiors `(a,b) = (2,1)`, `(1,2)`,
the four pure incoming patches `(2,0) (0,1) (1,0) (0,2)` and the baseline `(0,0)`, whose
total coefficient is `4 + 3 = 7`.  Pure ring identity; no mark and no ideal enter. -/
theorem sevenReturn_states {R : Type*} [CommRing R] (H f g : R) :
    4 * (sectionAt H f g 2 1 - sectionAt H f g 2 0 - sectionAt H f g 0 1
      + sectionAt H f g 0 0)
      + 3 * (sectionAt H f g 1 2 - sectionAt H f g 1 0 - sectionAt H f g 0 2
      + sectionAt H f g 0 0) = 14*f*g := by
  unfold sectionAt
  ring

/-- The `+7` baseline makes the return independent of the baseline section. -/
theorem sevenReturn_independent_of_baseline {R : Type*} [CommRing R] (H H' f g : R) :
    sevenReturn H f g = sevenReturn H' f g := by
  rw [sevenReturn_eq, sevenReturn_eq]

/-! ### §2 Physical boundary additivity with localized interaction -/

/-- **Additivity with interaction under every read of the carrier.**  For EVERY ring
homomorphism `φ` out of the carrier ring -- in particular the jet read
`Ideal.Quotient.mk (P^m) : R →+* R ⧸ P^m` at any mark or subscheme, and any further map of
the carrier -- the mixed difference of the actual incoming patches, the baseline included
with coefficient `+1`, equals the interaction read through `φ`. -/
theorem boundary_additivity_with_interaction {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (H f g a b : R) :
    φ (sectionAt H f g a b) - φ (sectionAt H f g a 0) - φ (sectionAt H f g 0 b)
      + φ (sectionAt H f g 0 0) = φ a * φ b * φ f * φ g := by
  have hφ : φ (centered H f g a b) = φ (a*b*f*g) := congrArg φ (centered_eq H f g a b)
  unfold centered at hφ
  simp only [map_sub, map_add, map_mul] at hφ
  exact hφ

/-- The same law in the form `boundary(ab) = boundary(a0) + boundary(0b) - boundary(00)
+ interaction`. -/
theorem boundary_additivity_with_interaction' {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (H f g a b : R) :
    φ (sectionAt H f g a b) = φ (sectionAt H f g a 0) + φ (sectionAt H f g 0 b)
      - φ (sectionAt H f g 0 0) + φ a * φ b * φ f * φ g := by
  have h := boundary_additivity_with_interaction φ H f g a b
  calc φ (sectionAt H f g a b)
      = (φ (sectionAt H f g a b) - φ (sectionAt H f g a 0) - φ (sectionAt H f g 0 b)
          + φ (sectionAt H f g 0 0))
        + (φ (sectionAt H f g a 0) + φ (sectionAt H f g 0 b) - φ (sectionAt H f g 0 0)) := by
        ring
    _ = φ (sectionAt H f g a 0) + φ (sectionAt H f g 0 b) - φ (sectionAt H f g 0 0)
        + φ a * φ b * φ f * φ g := by rw [h]; ring

/-- Locality at an incoming mark: when the `g`-jet vanishes in `P^m` (the left mark `L` in
the owner's construction, `hg : g ∈ P^m`, `GSTNativeCenteredPatchBirth.lean:20-21`) the
interaction lies in `P^m`; it is invisible to the order-`m` jet there. -/
theorem interaction_local_left {R : Type*} [CommRing R] (P : Ideal R) (m : ℕ)
    (H f g a b : R) (hg : g ∈ P^m) : centered H f g a b ∈ P^m := by
  rw [centered_eq]
  exact (P^m).mul_mem_left (a*b*f) hg

/-- Locality at the other incoming mark (`hf : f ∈ P^m`, the right mark `R`). -/
theorem interaction_local_right {R : Type*} [CommRing R] (P : Ideal R) (m : ℕ)
    (H f g a b : R) (hf : f ∈ P^m) : centered H f g a b ∈ P^m := by
  rw [centered_eq, show a*b*f*g = (a*b*g) * f by ring]
  exact (P^m).mul_mem_left (a*b*g) hf

/-- At the interior mark both jets are `1` modulo `P^m`; the interaction reads `a*b`
(owner `interior`, lines 39-52, for an arbitrary ideal instead of a kernel). -/
theorem interaction_local_center {R : Type*} [CommRing R] (P : Ideal R) (m : ℕ)
    (H f g a b : R) (hf : f - 1 ∈ P^m) (hg : g - 1 ∈ P^m) :
    centered H f g a b - a*b ∈ P^m := by
  have hfg : f*g - 1 ∈ P^m := by
    rw [show f*g - 1 = (f-1)*g + (g-1) by ring]
    exact (P^m).add_mem ((P^m).mul_mem_right g hf) hg
  rw [centered_eq, show a*b*f*g - a*b = a*b*(f*g - 1) by ring]
  exact (P^m).mul_mem_left (a*b) hfg

/-- The seven-return interaction is invisible at every mark where one incoming jet
vanishes, and reads `14` wherever both jets are `1` (owner `sevenReturn_jets`, lines
81-103, for an arbitrary ideal). -/
theorem sevenReturn_local {R : Type*} [CommRing R] (P : Ideal R) (m : ℕ) (H f g : R)
    (hg : g ∈ P^m) : sevenReturn H f g ∈ P^m := by
  rw [sevenReturn_eq]
  exact (P^m).mul_mem_left (14*f) hg

theorem sevenReturn_local_center {R : Type*} [CommRing R] (P : Ideal R) (m : ℕ) (H f g : R)
    (hfg : f*g - 1 ∈ P^m) : sevenReturn H f g - 14 ∈ P^m := by
  rw [sevenReturn_eq, show (14:R)*f*g - 14 = 14*(f*g - 1) by ring]
  exact (P^m).mul_mem_left 14 hfg

/-- The seven-state read through `φ`: the baseline state enters with total coefficient `+7`
and the interaction is `14` times the product of the two read jets. -/
theorem sevenReturn_additivity {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (H f g : R) : φ (sevenReturn H f g) = 14 * φ f * φ g := by
  rw [sevenReturn_eq]
  simp only [map_mul, map_natCast, map_ofNat]

/-! ### §3 Integer coefficient form (corrected in session 037: no baseline term) -/

/-- The owner's mixed contrast on an arbitrary integer read `P` of an energy
(`GSTNativeWaveIIExteriorBirth.mixed`, line 7). -/
def mixedRead (P : ℕ → ℤ) (a b : ℕ) : ℤ := P (a + 9*b) - P a - P (9*b)

/-- `4 Δ_21 + 3 Δ_12` (`GSTNativeWaveIIExteriorBirth.exterior`, line 8).  Each mixed
contrast has coefficient sum `-1`, so the seven-return read has NO `P 0` term and total
coefficient `-7`.  (Session 037, W39: the earlier `+7 * P 0` form was FALSE — for the
constant read `P ≡ 1` the read is `-7`, not `0`.  The `+7` belongs to the carrier-ring
`sectionAt H f g 0 0 = H`, which has no analogue for this integer read.) -/
def sevenRead (P : ℕ → ℤ) : ℤ := 4 * mixedRead P 2 1 + 3 * mixedRead P 1 2

/-- Six-term contrast (the 23:23 form): it is exactly the seven-return read. -/
def sixRead (P : ℕ → ℤ) : ℤ := 4 * (P 11 - P 2 - P 9) + 3 * (P 19 - P 1 - P 18)

/-- The six energies `1, 2, 9, 11, 18, 19` with coefficient sum `-7`; there is no
baseline term. -/
theorem sevenRead_coefficients (P : ℕ → ℤ) :
    sevenRead P = -4 * P 2 - 3 * P 1 - 4 * P 9 + 4 * P 11 - 3 * P 18 + 3 * P 19 := by
  have h1 : (2 + 9 * 1 : ℕ) = 11 := by decide
  have h2 : (9 * 1 : ℕ) = 9 := by decide
  have h3 : (1 + 9 * 2 : ℕ) = 19 := by decide
  have h4 : (9 * 2 : ℕ) = 18 := by decide
  unfold sevenRead mixedRead
  simp only [h1, h2, h3, h4]
  ring

theorem sixRead_coefficients (P : ℕ → ℤ) :
    sixRead P = -4 * P 2 - 3 * P 1 - 4 * P 9 + 4 * P 11 - 3 * P 18 + 3 * P 19 := by
  unfold sixRead
  ring

/-- The seven-return read equals the six-term contrast: no baseline is added. -/
theorem sevenRead_eq_sixRead (P : ℕ → ℤ) : sevenRead P = sixRead P := by
  simp only [sevenRead_coefficients, sixRead_coefficients]

/-- Total coefficient: `-7`.  The seven-return read sends every constant read `c` to `-7 * c`
(it is invisible for the owner's amplitude only because `W 0 t i = 0` there). -/
theorem sevenRead_constant (c : ℤ) : sevenRead (fun _ => c) = -7 * c := by
  simp only [sevenRead_coefficients]
  ring

/-- First energy moment: `-7` on the constant part.  The seven-return read sends every affine
read `e ↦ c + k * e` to `-7 * c`. -/
theorem sevenRead_affine (c k : ℤ) : sevenRead (fun e => c + k * (e : ℤ)) = -7 * c := by
  simp only [sevenRead_coefficients]
  ring

/-- Any separable seam `s a b = u a + v b` (even nonlinear in each patch) has zero mixed
difference, hence zero seven-return combination.  This is the hypothesis the 23:53 report
needs on the physical seam; it is a property of a seam, not a theorem about cycles. -/
theorem sevenReturn_annihilates_separable_seam (u v : ℕ → ℤ) :
    4 * ((u 2 + v 1) - (u 2 + v 0) - (u 0 + v 1) + (u 0 + v 0))
      + 3 * ((u 1 + v 2) - (u 1 + v 0) - (u 0 + v 2) + (u 0 + v 0)) = 0 := by
  ring

/-- `GSTCanonicalSevenAxisBridge.digit3`, line 22. -/
def digit3 (R p : ℕ) : ℕ := R / 3^p % 3

/-- `waves/GSTNCohomology.waveIIAmplitude`, lines 104-105. -/
def waveIIAmplitude (R p : ℕ) : ℤ :=
  ((R / 3 ^ p) % 3 : ℤ) - ((R / 3 ^ (p + 1)) % 3 : ℤ)

/-- `GSTNativeWaveIIExteriorBirth.W`, line 6. -/
def W (r t i : ℕ) : ℤ := waveIIAmplitude (4^t*r) (2*i)

/-- The seven-return read of the owner's Wave-II amplitude at the smallest instance
(`j = 0`, `t ≤ 2`, channels `i = 0,1,2`).  Rows are `t = 0,1,2`.  The exterior amplitude `+4`
sits at `t = 2`, channel `2`, exactly as in `exterior_init`, `exterior_extinction` and
`exterior_birth` (lines 11-13). -/
theorem sevenRead_W_grid :
    ((sevenRead (fun e => W e 0 0), sevenRead (fun e => W e 0 1), sevenRead (fun e => W e 0 2)),
     (sevenRead (fun e => W e 1 0), sevenRead (fun e => W e 1 1), sevenRead (fun e => W e 1 2)),
     (sevenRead (fun e => W e 2 0), sevenRead (fun e => W e 2 1), sevenRead (fun e => W e 2 2)))
      = ((0, 0, 0), (0, 0, 0), (0, 0, 4)) := by
  decide

/-- Six-term read of the same amplitude: identical to the seven-return read
(`sevenRead_eq_sixRead`). -/
theorem sixRead_W_grid :
    ((sixRead (fun e => W e 0 0), sixRead (fun e => W e 0 1), sixRead (fun e => W e 0 2)),
     (sixRead (fun e => W e 1 0), sixRead (fun e => W e 1 1), sixRead (fun e => W e 1 2)),
     (sixRead (fun e => W e 2 0), sixRead (fun e => W e 2 1), sixRead (fun e => W e 2 2)))
      = ((0, 0, 0), (0, 0, 0), (0, 0, 4)) := by
  decide

/-! ### §4 The owner's telescoping boundary law (arbitrary charge / carry) -/

/-- `GSTGraphV2CoupledUFlux.State`, lines 19-24. -/
structure State where
  parentSeed : ℕ
  parentOffset : ℕ
  childCarry : ℕ
  childTail : ℕ

/-- `GSTGraphV2CoupledUFlux.childDigit`, line 26. -/
def childDigit (st : State) : ℕ := st.childTail % 3

/-- `GSTGraphV2CoupledUFlux.parentDigit`, lines 28-29. -/
def parentDigit (A : ℕ) (st : State) : ℕ := (st.parentOffset + A * childDigit st) % 3

/-- `GSTGraphV2CoupledUFlux.stepWith`, lines 31-37. -/
def stepWith (nextCarry : ℕ → ℕ → ℕ) (A : ℕ) (st : State) : State :=
  {
    parentSeed := nextCarry st.parentSeed (parentDigit A st)
    parentOffset := (st.parentOffset + A * childDigit st) / 3
    childCarry := nextCarry st.childCarry (childDigit st)
    childTail := st.childTail / 3
  }

/-- `GSTGraphV2CoupledUFlux.jumpWith`, lines 39-42: the jump is an integer. -/
def jumpWith (charge : ℕ → ℤ) (nextCarry : ℕ → ℕ → ℕ) (C d : ℕ) : ℤ :=
  3 * charge (nextCarry C d) - charge C - 24 * (d : ℤ)

/-- `GSTGraphV2CoupledUFlux.potentialWith`, lines 54-56: the potential is an integer. -/
def potentialWith (charge : ℕ → ℤ) (A : ℕ) (st : State) : ℤ :=
  charge st.parentSeed - (A : ℤ) * charge st.childCarry + 24 * (st.parentOffset : ℤ)

/-- `GSTGraphV2CoupledUFlux.parentJumpWith`, lines 44-47. -/
def parentJumpWith (charge : ℕ → ℤ) (nextCarry : ℕ → ℕ → ℕ) (A : ℕ) (st : State) : ℤ :=
  jumpWith charge nextCarry st.parentSeed (parentDigit A st)

/-- `GSTGraphV2CoupledUFlux.childJumpWith`, lines 49-52. -/
def childJumpWith (charge : ℕ → ℤ) (nextCarry : ℕ → ℕ → ℕ) (st : State) : ℤ :=
  jumpWith charge nextCarry st.childCarry (childDigit st)

/-- Owner `coupled_u_flux_algebra`, lines 58-63: the only input is division with
remainder `Z + A*r = e + 3*Z'`. -/
private theorem coupled_u_flux_algebra
    (A Z r e Z' Up Up' Uc Uc' : ℤ)
    (h : Z + A*r = e + 3*Z') :
    (3*Up' - Up - 24*e) - A*(3*Uc' - Uc - 24*r) =
      3*(Up' - A*Uc' + 24*Z') - (Up - A*Uc + 24*Z) := by
  nlinarith [h]

/-- Owner `coupled_u_flux_step_exact`, lines 66-93: right jump minus `A` times left jump
equals `3 P(next) - P`, the derivative of the potential, for EVERY charge and carry. -/
theorem coupled_u_flux_step_exact
    (charge : ℕ → ℤ) (nextCarry : ℕ → ℕ → ℕ)
    (A : ℕ) (st : State) :
    parentJumpWith charge nextCarry A st -
        (A : ℤ) * childJumpWith charge nextCarry st =
      3 * potentialWith charge A (stepWith nextCarry A st) -
        potentialWith charge A st := by
  let r := childDigit st
  let e := parentDigit A st
  let Z' := (st.parentOffset + A*r) / 3
  have hsplitNat : st.parentOffset + A*r = e + 3*Z' := by
    have h := Nat.mod_add_div (st.parentOffset + A*r) 3
    dsimp [e, Z', parentDigit, r, childDigit]
    omega
  have hsplitInt :
      (st.parentOffset : ℤ) + (A : ℤ)*(r : ℤ) =
        (e : ℤ) + 3*(Z' : ℤ) := by
    exact_mod_cast hsplitNat
  have halg := coupled_u_flux_algebra
    (A : ℤ) (st.parentOffset : ℤ) (r : ℤ) (e : ℤ) (Z' : ℤ)
    (charge st.parentSeed)
    (charge (nextCarry st.parentSeed e))
    (charge st.childCarry)
    (charge (nextCarry st.childCarry r))
    hsplitInt
  dsimp [parentJumpWith, childJumpWith, jumpWith, potentialWith,
    stepWith, e, r, Z', parentDigit, childDigit] at halg ⊢
  exact halg

/-- `GSTGraphV2CoupledUFlux.orbitWith`, lines 95-99. -/
def orbitWith
    (nextCarry : ℕ → ℕ → ℕ) (A : ℕ) (initial : State) :
    Nat → State
  | 0 => initial
  | K+1 => stepWith nextCarry A (orbitWith nextCarry A initial K)

/-- Owner `coupled_u_flux_telescope_exact`, lines 102-124: the weighted interior jumps
telescope to the endpoint potentials.  This is the owner's "interior = boundary" law; it is
an identity of integers valid for all charge/carry data, not a statement about cycles. -/
theorem coupled_u_flux_telescope_exact
    (charge : ℕ → ℤ) (nextCarry : ℕ → ℕ → ℕ)
    (A : ℕ) (initial : State) (K : ℕ) :
    Finset.sum (Finset.range K) (fun j =>
      ((3^j : Nat) : Int) *
        (parentJumpWith charge nextCarry A
            (orbitWith nextCarry A initial j) -
          (A : Int) * childJumpWith charge nextCarry
            (orbitWith nextCarry A initial j))) =
      ((3^K : Nat) : Int) *
          potentialWith charge A (orbitWith nextCarry A initial K) -
        potentialWith charge A initial := by
  induction K with
  | zero => simp [orbitWith]
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep := coupled_u_flux_step_exact charge nextCarry A
        (orbitWith nextCarry A initial K)
      rw [orbitWith]
      rw [hstep]
      push_cast
      rw [pow_succ]
      ring

/-- `GSTGraphV2CoupledUFlux.gstStepCarryExact`, line 182, and `gstUChargeExact`, 184-185. -/
def gstStepCarryExact (C d : ℕ) : ℕ := (C + 4*d) / 3

def gstUChargeExact (C : ℕ) : ℤ :=
  if C = 0 then 5 else if C = 3 then 21 else 15

/-- `GSTGraphV2CoupledUFlux.gstUJumpExact`, lines 187-188, and its exact table, 190-203. -/
def gstUJumpExact (C d : ℕ) : ℤ :=
  jumpWith gstUChargeExact gstStepCarryExact C d

theorem gst_u_jump_exact_table :
    gstUJumpExact 0 0 = 10 ∧
    gstUJumpExact 0 1 = 16 ∧
    gstUJumpExact 0 2 = -8 ∧
    gstUJumpExact 1 0 = 0 ∧
    gstUJumpExact 1 1 = 6 ∧
    gstUJumpExact 1 2 = 0 ∧
    gstUJumpExact 2 0 = 0 ∧
    gstUJumpExact 2 1 = 6 ∧
    gstUJumpExact 2 2 = 0 ∧
    gstUJumpExact 3 0 = 24 ∧
    gstUJumpExact 3 1 = 0 ∧
    gstUJumpExact 3 2 = -6 := by
  decide

/-! ### §5 The joint pair 34506/38940 (channels `p = 0 … 10`) and the calibration pair 61/79 -/

/-- `GST2DMixedEmergence.microOutput`, `midDigit`, `finalMicroDigit`, lines 9-18. -/
def microOutput (a d : ℕ) : ℕ := (a + 2*d) % 3

def midDigit (C d : ℕ) : ℕ := microOutput (C / 2) d

def finalMicroDigit (C d : ℕ) : ℕ := microOutput (C % 2) (midDigit C d)

/-- `GST2DMixedEmergence.outDigit`, `nextCarry`, lines 20 and 23. -/
def outDigit (C d : ℕ) : ℕ := (C + 4*d) % 3

def nextCarry (C d : ℕ) : ℕ := (C + 4*d) / 3

/-- `GST2DMixedEmergence.twoI`, line 34. -/
def twoI (d : ℕ) : ℤ := if d = 2 then 1 else 0

/-- `GST2DMixedEmergence.surviveI`, lines 49-51. -/
def surviveI (C d : ℕ) : ℤ :=
  twoI d * twoI (midDigit C d) +
    twoI (midDigit C d) * twoI (finalMicroDigit C d)

/-- `GST2DMixedEmergence.carryPotential`, lines 54-55. -/
def carryPotential (C : ℕ) : ℤ :=
  if C = 0 then -5 else if C = 1 then -7 else if C = 2 then 1 else 3

/-- `GST2DMixedEmergence.infoPotential`, lines 59-60. -/
def infoPotential (d : ℕ) : ℤ := 112 * twoI d - 56 * (d : ℤ)

/-- `GSTCanonicalSevenAxisBridge.carry4`, line 25. -/
def carry4 (R p : ℕ) : ℕ := (4 * (R % 3^p)) / 3^p

/-- `waves/GSTWaveCohomology.horizontalCoboundary` (132-133) and `verticalCoboundary`
(138-139), evaluated on the cell `cellOf R p` (lines 93-95: carry `carry4 R p`,
digit `digit3 R p`). -/
def horizontalCoboundary (R p : ℕ) : ℤ :=
  infoPotential (outDigit (carry4 R p) (digit3 R p)) - infoPotential (digit3 R p)

def verticalCoboundary (R p : ℕ) : ℤ :=
  7 * carryPotential (carry4 R p) - 21 * carryPotential (nextCarry (carry4 R p) (digit3 R p))

/-- `waves/GSTNCohomology.horizontalPairing`, `verticalPairing` (175-183) and
`sourceIncidencePairing` (223-225).  All integers. -/
def horizontalPairing (R lo hi : ℕ) : ℤ :=
  Finset.sum (Finset.Icc lo hi) (fun p => horizontalCoboundary R p * waveIIAmplitude R p)

def verticalPairing (R lo hi : ℕ) : ℤ :=
  Finset.sum (Finset.Icc lo hi) (fun p => verticalCoboundary R p * waveIIAmplitude R p)

def sourceIncidencePairing (R lo hi : ℕ) : ℤ :=
  Finset.sum (Finset.Icc lo hi) (fun p =>
    surviveI (carry4 R p) (digit3 R p) * waveIIAmplitude R p)

/-- `GSTNativeSurviveBoundaryCollision.window`, lines 113-115 (unpaired weighted SURVIVE). -/
def window (R p : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => surviveI (carry4 R p) (digit3 R p) + 3 * window R (p+1) n

/-- `GSTNativeMixedSurviveRectangle.boundary`, lines 40-43 (unpaired mixed boundary), with
`C R 0 p = carry4 R p` and `D R 1 p = digit3 (4*R) p`. -/
def mixedBoundary (R K : ℕ) : ℤ :=
  (Finset.sum (Finset.range K) (fun p => (3:ℤ)^p *
    (infoPotential (digit3 (4*R) p) - infoPotential (digit3 R p)))) +
  7 * (carryPotential (carry4 R 0) - (3:ℤ)^K * carryPotential (carry4 R K))

/-- BIG1 masks at `t = 0` and `t = 1` on the eleven channels: `{5, 9}` for both energies
(`infoPotential = -56` exactly on the digit `1`). -/
theorem joint_pair_masks :
    ((List.range 11).map (fun p => infoPotential (digit3 34506 p)),
     (List.range 11).map (fun p => infoPotential (digit3 (4*34506) p)),
     (List.range 11).map (fun p => infoPotential (digit3 38940 p)),
     (List.range 11).map (fun p => infoPotential (digit3 (4*38940) p)))
      = ([0, 0, 0, 0, 0, -56, 0, 0, 0, -56, 0],
         [0, 0, 0, 0, 0, -56, 0, 0, 0, -56, 0],
         [0, 0, 0, 0, 0, -56, 0, 0, 0, -56, 0],
         [0, 0, 0, 0, 0, -56, 0, 0, 0, -56, 0]) := by
  decide

theorem joint_pair_carry_digit :
    carry4 34506 0 = 0 ∧ carry4 34506 11 = 0 ∧ carry4 38940 0 = 0 ∧ carry4 38940 11 = 0 ∧
    digit3 34506 0 = 0 ∧ digit3 38940 0 = 0 ∧ 4 * 34506 < 3^11 ∧ 4 * 38940 < 3^11 ∧
    digit3 34506 11 = 0 ∧ digit3 38940 11 = 0 := by
  decide

/-- Paired Wave-I × Wave-II reads: horizontal `0`, vertical `-854` for both; paired SURVIVE
incidence `0` versus `2`, i.e. paired matter `56 * 2 = 112`. -/
theorem joint_pair_paired_reads :
    horizontalPairing 34506 0 10 = 0 ∧ verticalPairing 34506 0 10 = -854 ∧
    sourceIncidencePairing 34506 0 10 = 0 ∧
    horizontalPairing 38940 0 10 = 0 ∧ verticalPairing 38940 0 10 = -854 ∧
    sourceIncidencePairing 38940 0 10 = 2 ∧
    56 * (sourceIncidencePairing 38940 0 10 - sourceIncidencePairing 34506 0 10) = 112 := by
  decide

/-- Unpaired reads: identical mixed boundary `6200110`, unpaired weighted SURVIVE `0`
versus `17496`, so the unpaired weighted source increment is `56 * 17496 = 979776`. -/
theorem joint_pair_unpaired_reads :
    mixedBoundary 34506 11 = 6200110 ∧ mixedBoundary 38940 11 = 6200110 ∧
    window 34506 0 11 = 0 ∧ window 38940 0 11 = 17496 ∧ 56 * 17496 = 979776 := by
  decide

/-- Calibration against the 23:53 report: the earlier pair 61/79 has equal unpaired
boundary but paired vertical reads `-896` versus `-196`. -/
theorem calibration_pair_61_79 :
    verticalPairing 61 0 5 = -896 ∧ verticalPairing 79 0 5 = -196 ∧
    window 61 0 6 = 0 ∧ window 79 0 6 = 72 := by
  decide

/-! ### §6 What a cycle-level seam match would require -/

variable {Z C : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup C] [Module ℚ C]

/-- **Required law on cycles of the original X.**  `Z` stands for the native codimension-`p`
cycle module (`codimensionCycles V.X p`, a ℚ-submodule of `AlgebraicCycle V.X ℚ`,
GSTGeometricRealizationStage2D.lean:42-46), `cl` for the cycle class (the ℚ-linear field
`cycleClass` of `HodgeBigradedBettiData`, GSTGeometricRealizationStage2G.lean:126-137) and
`q` for the independent reading.  If two genuine returns `P_A`, `P_B` have scalar seams
`q (T_i - cl P_i)` that coincide (the matched measured boundary), and the independently
derived tickets differ by `(112 : ℚ) • α`, then the explicit signed cycle `P_A - P_B` is hit. -/
theorem matched_seam_implies_hit (cl : Z →ₗ[ℚ] C) (q : C →ₗ[ℚ] ℚ)
    (P_A P_B : Z) (T_A T_B α : C) (hT : T_A - T_B = (112 : ℚ) • α)
    (hseam : q (T_A - cl P_A) = q (T_B - cl P_B)) (hq : q α ≠ 0) :
    q (cl (P_A - P_B)) = 112 * q α ∧ q (cl (P_A - P_B)) ≠ 0 := by
  have hseam' : q T_A - q (cl P_A) = q T_B - q (cl P_B) := by
    rw [← map_sub, ← map_sub]
    exact hseam
  have hkey : q (cl (P_A - P_B)) = q (cl P_A) - q (cl P_B) := by
    rw [map_sub, map_sub]
  have hT' : q T_A - q T_B = 112 * q α := by
    rw [← map_sub, hT, map_smul]
    simp
  have hit : q (cl (P_A - P_B)) = 112 * q α := by
    rw [hkey]
    linarith
  exact ⟨hit, by rw [hit]; exact mul_ne_zero (by norm_num) hq⟩

/-- The converse: the hit is EQUIVALENT to the seam equality.  So the seam match cannot
be assumed as an independent "comparison"; assuming it is assuming the target. -/
theorem hit_iff_matched_seam (cl : Z →ₗ[ℚ] C) (q : C →ₗ[ℚ] ℚ)
    (P_A P_B : Z) (T_A T_B α : C) (hT : T_A - T_B = (112 : ℚ) • α) :
    q (cl (P_A - P_B)) = 112 * q α ↔ q (T_A - cl P_A) = q (T_B - cl P_B) := by
  have hseam1 : q (T_A - cl P_A) = q T_A - q (cl P_A) := by rw [map_sub]
  have hseam2 : q (T_B - cl P_B) = q T_B - q (cl P_B) := by rw [map_sub]
  have hkey : q (cl (P_A - P_B)) = q (cl P_A) - q (cl P_B) := by
    rw [map_sub, map_sub]
  have hT' : q T_A - q T_B = 112 * q α := by
    rw [← map_sub, hT, map_smul]
    simp
  constructor
  · intro h
    rw [hkey] at h
    rw [hseam1, hseam2]
    linarith
  · intro h
    rw [hseam1, hseam2] at h
    rw [hkey]
    linarith

/-- **Failed mechanism, checked.**  A record whose class map is zero satisfies every
integer-read equality (`Read A B` is any property of the two energies, e.g. equal paired
`H`/`V` and equal unpaired boundary) and every ticket bookkeeping, yet detects nothing. -/
theorem reads_do_not_force_hit (cl : Z →ₗ[ℚ] C) (q : C →ₗ[ℚ] ℚ) (hzero : ∀ P : Z, cl P = 0)
    (Read : ℕ → ℕ → Prop) (A B : ℕ) (P_A P_B : Z) (T_A T_B α : C)
    (hT : T_A - T_B = (112 : ℚ) • α) (hq : q α ≠ 0) (hread : Read A B) :
    q (cl (P_A - P_B)) = 0 := by
  rw [hzero, map_zero]

#print axioms centered_eq
#print axioms sevenReturn_eq
#print axioms sevenReturn_states
#print axioms sevenReturn_independent_of_baseline
#print axioms boundary_additivity_with_interaction
#print axioms boundary_additivity_with_interaction'
#print axioms interaction_local_left
#print axioms interaction_local_right
#print axioms interaction_local_center
#print axioms sevenReturn_local
#print axioms sevenReturn_local_center
#print axioms sevenReturn_additivity
#print axioms sevenRead_coefficients
#print axioms sixRead_coefficients
#print axioms sevenRead_eq_sixRead
#print axioms sevenRead_constant
#print axioms sevenRead_affine
#print axioms sevenReturn_annihilates_separable_seam
#print axioms sevenRead_W_grid
#print axioms sixRead_W_grid
#print axioms coupled_u_flux_step_exact
#print axioms coupled_u_flux_telescope_exact
#print axioms gst_u_jump_exact_table
#print axioms joint_pair_masks
#print axioms joint_pair_carry_digit
#print axioms joint_pair_paired_reads
#print axioms joint_pair_unpaired_reads
#print axioms calibration_pair_61_79
#print axioms matched_seam_implies_hit
#print axioms hit_iff_matched_seam
#print axioms reads_do_not_force_hit

end GLMJanW14
