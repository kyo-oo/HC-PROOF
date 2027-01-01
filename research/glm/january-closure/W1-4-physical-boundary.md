# W1-4 — Physical boundary additivity/locality for the actual incoming patches, including baseline P0

GLM-PROPOSED (January work order, Wave 1, worker 4). Tree `4b21d8a4` (merges `cf52e068`).
Companion Lean: `GLMProposed/GLMJanW14.lean` (Mathlib-only, unchecked, no placeholders).
Exact recomputation: standalone Python with the owner's definitions copied verbatim (scratch `/tmp/janw14/recompute.py`).

## Verdict

* **Proven, physical (ideal-theoretic, carrier level).** For the actual incoming sections on the carrier ring, the
  mixed difference including the baseline is exactly the interaction, and the interaction is local: it has zero
  order-`m` jet at each incoming mark and reads `a*b` (resp. `14` for the seven-return) at the interior. This holds
  for EVERY ring homomorphism out of the carrier ring (every jet read `R → R ⧸ P^m`), for arbitrary ideal `P`.
  Owner Lean: `GSTNativeCenteredPatchBirth.centered_eq`, `sevenReturn_eq`, `exact_interaction`, `sevenReturn_jets`.
  Companion Lean: `boundary_additivity_with_interaction`, `interaction_local_*`, `sevenReturn_local*`.
* **Not a boundary of cycles.** No pinned file defines a boundary on cycles or cohomology of `X`. Every jump,
  potential, derivative, flux, boundary, pairing in these files is an integer (`ℤ`) or natural (`ℕ`); the only
  enumeration is Astra's `Pulse` (`minus/idle/plus`), decoded from two integers by `read : ℤ → ℤ → Pulse`.
  `codimensionCycles`, `cycleClass`, `AlgebraicCycle`, `rationalHodgeSubspace` occur **zero** times in all 13
  pinned files (grep). The equalities between different energies (61/79, 34506/38940, the exterior table) are
  equalities of integer digits decided on tables, not facts about a carrier.
* **Blocking definition.** The scalar seam `q (T - cl P)` of the 23:53 report is not defined in Lean anywhere, and
  for `T_A - T_B = 112•α` the required seam equality is *equivalent* to the target hit (`hit_iff_matched_seam`).
  So it cannot be assumed as an independent comparison; nothing in the pinned arithmetic derives it.

## (a) What "physical boundary" is in these files, with types

Sections are elements of an abstract commutative ring; flux objects are integers; nothing is a cycle or a class.

| object | Lean (verbatim) | file:line | type |
|---|---|---|---|
| section / baseline | `def sectionAt (H f g a b : R) : R := H+a*f+b*g+a*b*f*g` | GSTNativeCenteredPatchBirth.lean:11 | element of `CommRing R` (L9); baseline is `sectionAt H f g 0 0 = H` |
| mixed difference | `def centered (H f g a b : R) : R := sectionAt H f g a b - sectionAt H f g a 0 - sectionAt H f g 0 b + sectionAt H f g 0 0` | :12-14 | ring element |
| jet at a mark | `sectionAt H f g a b-(H+a) ∈ (RingHom.ker (ev 0))^m` | :61 | membership in an ideal power, `ev : Fin 3 → R →+* K` (L56) |
| jump | `def jumpWith (charge : Nat → Int) (nextCarry : Nat → Nat → Nat) (C d : Nat) : Int := 3 * charge (nextCarry C d) - charge C - 24 * (d : Int)` | GSTGraphV2CoupledUFlux.lean:39-42 | `ℤ` |
| potential | `def potentialWith (charge : Nat → Int) (A : Nat) (st : State) : Int := charge st.parentSeed - (A : Int) * charge st.childCarry + 24 * (st.parentOffset : Int)` | :54-56 | `ℤ` |
| step / derivative | `stepWith ... : State` (:31-37); `parentJumpWith ... - (A : Int) * childJumpWith ... = 3 * potentialWith charge A (stepWith nextCarry A st) - potentialWith charge A st` | :31-37, 66-72 | `State` (ℕ⁴, :19-24); the derivative `3P(next) - P` is `ℤ` |
| exact GST charge | `def gstUChargeExact (C : Nat) : Int := if C = 0 then 5 else if C = 3 then 21 else 15` | :184-185 | `ℤ` on the four carries |
| rectangle state | `def unifiedState (E N p : Nat) : PhysicalState` (`parentSeed`, `parentOffset := carryWord E p 0 N`, `childCarry`, `childTail := E / 3^p`) | GSTGraphV2UnifiedPowerRectangle.lean:111-120 | ℕ fields, `carryWord : Nat → Nat` (:26-29) |
| Equation III on the graph | `gstUJumpExact (graph E N p).seven.carry (graph E N p).seven.digit - ((4^N : Nat) : Int) * gstUJumpExact (graph E 0 p).seven.carry (graph E 0 p).seven.digit = 3 * potentialWith ... (stepWith ...) - potentialWith ...` | :203-217 | `ℤ` |
| horizontal flux | `def horizontalFluxWith (charge : Nat → Int) (S i : Nat) : Int := charge (base4Digit S i) - 4 * reducedChargeWith charge (base4Digit S (i+1))` | GSTGraphV2CoupledUPhysicalBridge.lean:62-64 | `ℤ` |
| Astra derivative | `def derivative (E N p : ℕ) : ℤ := let c := (unifiedState E N p).core; 3 * potentialWith gstUChargeExact (4^N) (stepWith gstStepCarryExact (4^N) c) - potentialWith gstUChargeExact (4^N) c` | GSTSPhysicalFlux.lean:70-73 (b846cf3a) | `ℤ` |
| Astra pulse | `field E (3^p) = read (derivative E 1 p) (derivative E 2 p)` | :93-94 | `Pulse` := `inductive Pulse where | minus | idle | plus` (GSTSConstructionField.lean:9-10); `read : ℤ → ℤ → Pulse` (:21-25) |
| unpaired mixed boundary | `def boundary (R K : Nat) : Int := (∑ p ∈ Finset.range K, (3:Int)^p * (infoPotential (D R 1 p)-infoPotential (D R 0 p))) + 7*(carryPotential (C R 0 0) - (3:Int)^K*carryPotential (C R 0 K))` | GSTNativeMixedSurviveRectangle.lean:40-43 | `ℤ`, with `actual_source : mixed R K - boundary R K = 56*window R 0 K` (:45-46) |
| Wave-II amplitude | `def waveIIAmplitude (R p : Nat) : ℤ := ((R / 3 ^ p) % 3 : ℤ) - ((R / 3 ^ (p + 1)) % 3 : ℤ)` | waves/GSTNCohomology.lean:104-105 | `ℤ` |
| paired reads | `horizontalPairing`, `verticalPairing`, `sourceIncidencePairing (R lo hi : Nat) : ℤ := ∑ p ∈ Finset.Icc lo hi, ... * waveIIAmplitude R p` | :175-183, 223-225 | `ℤ` |
| outer amplitude | `def W (r t i : Nat) : Int := GSTNCohomology.waveIIAmplitude (4^t*r) (2*i)`, `def mixed a b t i : Int := W (a+9*b) t i - W a t i - W (9*b) t i`, `def exterior (t i : Nat) : Int := 4 * mixed 2 1 t i + 3 * mixed 1 2 t i` | GSTNativeWaveIIExteriorBirth.lean:6-8 | `ℤ` |

## (b) Exact recomputation: seven returns, `+7` baseline, `+4` outer amplitude

Smallest instance `j = 0`, `t ≤ 2`, channels `i = 0,1,2`; energies `a + 9b` for `(a,b) ∈ {(2,1),(1,2)}`:
`2+9·1 = 11`, `1+9·2 = 19`; pure terms `2, 9, 1, 18`; baseline `0`.

```
mixed 1 2 at t=2 : (0,-4,0)   Lean mixed12        (0,-4,0)   OK
mixed 2 1 at t=2 : (0,3,1)    Lean mixed21        (0,3,1)    OK
exterior t=0,1,2 : (0,0,0),(0,0,0),(0,0,4)   exterior_init/extinction/birth  OK
exterior t<=2, i<=6: all 0 except t=2,i=2 -> 4       exterior_support      OK
exteriorShift j=0..3: 4 exactly at i=j+2, t=2         translated_exterior_all OK
base-9 digits of 16R (low first) / W(16R), i=0..2:
  1:[7,1,0](-1,1,0) 18:[0,5,3](0,1,-1) 19:[7,6,3](-1,-2,-1) 2:[5,3,0](1,-1,0) 9:[0,7,1](0,-1,1) 11:[5,1,2](1,1,2)
seven-energy coefficient vector on (0,1,2,9,11,18,19): (7,-3,-4,-4,4,-3,3)
  sum = 0;  sum of c_e * e = 0;  six-term (no baseline) coefficient sum = -7
  annihilates 2000 random separable reads u(a)+v(b): yes
sevenRead (fun e => W e 2 i) = (0,0,4); sixRead likewise (W 0 t i = 0)
```

Section side (10000 exact integer evaluations): `centered H f g a b = a*b*f*g`, `sevenReturn H f g = 14*f*g`, failures 0.
Flux side: `gst_u_jump_exact_table` reproduces all 12 values; `unified_equationIII_graph_exact` holds on all
`E ≤ 40, N ≤ 3, p ≤ 4` (820 instances); Astra `physical` holds on `E ≤ 60, p ≤ 3` (244 instances). Smallest
derivatives: `E=0: (-30,-150) → plus`, `E=1: (-48,-240) → idle`, `E=2: (24,120) → minus` (and `field` agrees).

## (c) Additivity/locality in the owner's vocabulary

Incoming patches `sectionAt H f g a 0 = H + a*f` and `sectionAt H f g 0 b = H + b*g` on the SAME carrier ring; interior
`sectionAt H f g a b`; baseline `P0 := sectionAt H f g 0 0 = H`. For a read `φ : R →+* S` of the carrier:

    φ(H_ab) = φ(H_a0) + φ(H_0b) − φ(H_00) + φ(a)·φ(b)·φ(f)·φ(g)            (additivity with interaction)

Lean that proves it: `theorem centered_eq (H f g a b : R) : centered H f g a b = a*b*f*g := by unfold centered sectionAt; ring`
(GSTNativeCenteredPatchBirth.lean:16-18), with the baseline inside `centered` at coefficient `+1`. Locality:
`incoming_left` (:20-30, `hg : g ∈ P^m`), `incoming_right` (:32-37, `hf : f ∈ P^m`), `interior` (:39-52,
`f-1, g-1 ∈ P^m` give `H_ab-(H+a+b+a*b) ∈ P^m`), and `sevenReturn_jets` (:81-103: `14` at the center, `0` at both
incoming marks). Hypotheses used: only `hc : ∀ i x, ev i (c x) = x` and `hsep : ∀ i j, i≠j → ∃ v:R, ev i v≠ev j v` (:57-58).

With the `+7` baseline (`sevenReturn_states`, companion Lean): the seven states `(2,1),(1,2),(2,0),(0,1),(1,0),(0,2),(0,0)`
carry coefficients `4,3,-4,-4,-3,-3,7`; the result is independent of `H` (`sevenReturn_independent_of_baseline`).
Interaction term: `4·(2·1·f*g) + 3·(1·2·f*g) = 8 f g + 6 f g = 14*f*g` (Lean `sevenReturn_eq`, :76-79).

The integer form of the same statement (`sevenRead_coefficients`): `sevenRead P = 7 P 0 - 3 P 1 - 4 P 2 - 4 P 9 + 4 P 11 - 3 P 18 + 3 P 19`,
and `sevenRead_annihilates_separable_seam`: every separable read `u(a)+v(b)` has zero seven-return.

**What is assumed, not proven.** The 23:53 report (L10) needs "any blockwise independently measured seam
`b(a,b)=f(a)+g(b)+b00`" so that "the centered mixed seam cancels exactly". No Lean in the tree defines or proves such a
seam for cycles. The owner's own arithmetic read is *not* separable: `sevenRead (fun e => W e 2 2) = 4 ≠ 0`. So the
required cancellation is a property the pinned arithmetic does not exhibit; it would have to be derived for
`q (T - cl P)` from geometry. The work order forbids assuming it.

## (d) Digit table or physical fact?

* **Ideal-theoretic (a fact about the carrier):** only `GSTNativeCenteredPatchBirth.lean`. `centered_eq`/`sevenReturn_eq`
  are `ring` identities valid in `Γ(U, O_X)` of any affine `U` with any three separated points; the memberships are
  statements about the ideals `(RingHom.ker (ev i))^m` of actual points. But `R` is an abstract `CommRing` with
  `ev : Fin 3 → R →+* K`: the file never touches `X`, a line bundle, a cycle or a class.
* **Integer digits in a table:** `theorem left_boundary : mask 61 = mask 79 := by decide`
  (GSTNativeSurviveBoundaryCollision.lean:8), `right_boundary` (:9), `survive_incidence` (:12),
  `block_mask ... := by rcases ... <;> cases b <;> cases c <;> decide` (:76-82); hence
  `equal_boundaries` (GSTNativeMixedSurviveRectangle.lean:56-70) is `all_masks` + `all_outer_carry`.
  Likewise `mixed12`, `mixed21`, `exterior_init`, `exterior_extinction`, `exterior_birth := by decide`
  (GSTNativeWaveIIExteriorBirth.lean:9-13), `gst_u_jump_exact_table := by decide` (GSTGraphV2CoupledUFlux.lean:190-203),
  and Astra's `physical` (GSTSPhysicalFlux.lean:93-128), which reduces to `GSTSConstructionField.table := by decide +kernel`.
* **Structural integer laws (all states, no table):** `coupled_u_flux_step_exact` (GSTGraphV2CoupledUFlux.lean:66-93) follows
  from `coupled_u_flux_algebra` (:58-63) by `nlinarith` on the division-with-remainder relation
  `Z + A*r = e + 3*Z'` alone; `coupled_u_flux_telescope_exact` (:102-124) sums it. These hold for every `charge`, every
  `nextCarry`; they are the only boundary laws in the tree that are not digit tables, and they are laws about `ℤ`.

Answer: no boundary equality in these files is obtained from a map on `X`, a cycle or a Hodge class. Astra's own note
(`research/proof-assembly/s-physical-flux.md`, "Geometric boundary") states the same: "A difference between two readings
does not imply a difference between the cohomology classes of two cycles on X."

**Blocking definition (checked).** The repo's only ideal-to-cycle route is `pulseCycle I S = bankCycle S (fun x => (stalkLength I x).toNat)`
(GSTNativePulseCycleAssembly.lean:165-166) with `stalkLength I x = Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ stalkIdeal I x)` (:121-122).
Fed with the interaction (the principal ideal of `14*f*g`, an element of `Γ(U,O_X)`), at a bank point `x` of codimension
`p ≥ 2` on smooth `X` the stalk is a domain of dimension `≥ 2` and `f*g` a nonzerodivisor, so the quotient has dimension
`≥ 1`, is not of finite length, and `hfinite : ∀ x ∈ S, stalkLength I x ≠ ⊤` of `pulseCycle_exact` (:168-172) fails.
(GLM-INFERENCE from the definition; not a Lean statement.) At codimension 1 the read is an order of vanishing of one
rational function. So the proven ideal-level interaction does not reach `codimensionCycles V.X p` for `p ≥ 2` through
any definition in the tree, and no other definition takes a section, an ideal, a jump, a potential or an integer read to
`codimensionCycles V.X p` or `pulseSet V p`.

## (e) Joint pair 34506/38940

Recomputed from the owner's definitions (`digit3`, `carry4`, `infoPotential`, `carryPotential`, `surviveI`,
`waveIIAmplitude`, the three pairings), channels `p = 0..10`:

| R | BIG1 mask t=0 / t=1 | carry p=0, p=11 | digit p=0 | paired H | paired V | paired incidence | 56·incidence | unpaired boundary (K=11) | unpaired weighted SURVIVE |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|
| 34506 | {5,9} / {5,9} | 0, 0 | 0 | 0 | -854 | 0 | 0 | 6200110 | 0 |
| 38940 | {5,9} / {5,9} | 0, 0 | 0 | 0 | -854 | 2 | 112 | 6200110 | 17496 |

`4R < 3^11 = 177147` for both (138024, 155760); `digit3 R 11 = 0` for both. Channel data for 38940: ternary digits
`[0,2,0,2,0,1,2,2,2,1,0]`, `surviveI = 2` at `p = 7, 8`, `W = [-2,2,-2,2,-1,-1,0,0,1,1,0]`; the paired incidence is
`2·W(7) + 2·W(8) = 0 + 2 = 2`. Unpaired weighted source increment `56·17496 = 979776`. Calibration: 61/79 on
`p = 0..5` gives paired V `-896` / `-196`, window `0` / `72`, exactly the 23:53 figures. Companion Lean:
`joint_pair_masks`, `joint_pair_carry_digit`, `joint_pair_paired_reads`, `joint_pair_unpaired_reads`, `calibration_pair_61_79` (kernel `decide`).

"Matching BOTH" means exactly: `mixedBoundary 34506 11 = mixedBoundary 38940 11` (unpaired, the `boundary R K` of
`actual_source`) AND `horizontalPairing R 0 10 = 0 ∧ verticalPairing R 0 10 = -854` for both R (paired Wave-I×II). The
paired matter `0` vs `112` differs and is the intended signal. These are propositions about two naturals.

What a geometric version would require, about cycles of the original `X` (owner names: `V : SmoothProjectiveComplexScheme`,
`H : HodgeBigradedBettiData V`, `pulseSet V p : Set (codimensionCycles V.X p)`, `H.cycleClass p : codimensionCycles V.X p →ₗ[ℚ]
RationalSingularCohomology H.analytification (2*p)`, `q` a `ℚ`-linear reading, `α ∈ rationalHodgeSubspace (H.hodgeBigrading p)`):

    ∃ P_A P_B ∈ pulseSet V p, ∃ T_A T_B,
      T_A - T_B = (112 : ℚ) • α  ∧  q (T_A - H.cycleClass p P_A) = q (T_B - H.cycleClass p P_B)

From this, `q (H.cycleClass p (P_A - P_B)) = 112 * q α ≠ 0` follows by linearity (`matched_seam_implies_hit`). Two facts
were checked in the abstract form of these types:

1. `hit_iff_matched_seam`: for `T_A - T_B = 112•α`, the seam equality is EQUIVALENT to `q (cl (P_A - P_B)) = 112 * q α`.
   The matched-seam law is therefore not an independent comparison that could be postulated; postulating it is the target.
2. `reads_do_not_force_hit`: with `cl = 0` (a legitimate `cycleClass` field, as in the owner's `zeroCycleClassData`), every
   integer-read equality, every `Read A B`, and `T_A - T_B = 112•α` hold while `q (cl (P_A - P_B)) = 0`. No property of the
   energy pair forces the hit; the link from the integer reads to `q ∘ cl` is exactly the missing definition.

Neither law follows from the other, as the 23:53 report also notes (L35); no construction of `(P_i, T_i)` from the
energies without reading off `q` exists in the pinned sources.

## Companion Lean (`GLMProposed/GLMJanW14.lean`)

§1 owner identities restated (`centered_eq`, `sevenReturn_eq`, `sevenReturn_states`); §2 `boundary_additivity_with_interaction(_')`,
`interaction_local_left/right/center`, `sevenReturn_local(_center)`, `sevenReturn_additivity`; §3 `sevenRead_coefficients`,
`sixRead_coefficients`, `sevenRead_plus_baseline`, `sevenRead_constant`, `sevenRead_affine`, `sevenReturn_annihilates_separable_seam`,
`sevenRead_W_grid`, `sixRead_W_grid`; §4 `coupled_u_flux_step_exact`, `coupled_u_flux_telescope_exact`, `gst_u_jump_exact_table`
(owner proofs copied); §5 the five decide-checked read theorems; §6 `matched_seam_implies_hit`, `hit_iff_matched_seam`,
`reads_do_not_force_hit`. Every theorem carries `#print axioms`. Unchecked: no Lean toolchain was run (work-order rule).
