# W1-6 — Break the candidate: centered interacting patch + Wave-II exterior birth

Branch `glm53/universal-gst-word` at `4b21d8a4` (merges `cf52e068`). Companion Lean:
`GLMProposed/GLMJanW16.lean` (GLM-PROPOSED, unchecked; no Lean was run by this worker).
Notation below: `CandidateSource` = the conjunction of the conclusions of
`GSTNativeCenteredPatchBirth.exact_interaction`, `.sevenReturn_jets` and
`GSTNativeWaveIIExteriorBirth.translated_exterior_all` under their own hypotheses;
`TicketAccept V H p α q` := `α ∈ rationalHodgeSubspace (H.hodgeBigrading p) → q α ≠ 0 →
∃ Z ∈ pulseSet V p, q (H.cycleClass p Z) ≠ 0` (the owner's acceptance target at a record `H`).

| attack | verdict |
|---|---|
| (i) constant geometry | BREAKS (the three lemmas are record-blind; target FALSE at the zero record, TRUE at a record with the same geometry) |
| (ii) label/address mismatch | BREAKS the packet-level admission route (nonzero hole at a genuine carrier, idle address, birth 0) |
| (iii) fully disjoint returns | CANDIDATE SURVIVES once `0 < m` and `(14 : K) ≠ 0` are added; both are missing hypotheses |
| (iv) q-silent local branches | BREAKS every candidate whose hit is a licensed-word reading of a q-silent pivot |

## (i) Constant-geometry model: same chart/patch data, different class maps

**What the candidate's Lean mentions.** `exact_interaction` (GSTNativeCenteredPatchBirth.lean:56-70)
and `sevenReturn_jets` (:81-103) take `(ev : Fin 3 → R →+* K) (c : K →+* R) (hc) (hsep) (m)`;
`translated_exterior_all` (GSTNativeWaveIIExteriorBirth.lean:81-94) takes `(j t i : Nat) (ht : t ≤ 2)`.
None of the three statements contains a `HodgeBigradedBettiData`, a cycle, `cycleClass`,
`hodgeBigrading` or a reading `q`. `GLMJanW16.CandidateSource` restates them verbatim and

```lean
theorem candidateSource_record_blind (H₀ H₁ : HodgeBigradedBettiData V) ... :
    CandidateSource ev c hc hsep m j t i ht :=
  ⟨GSTNativeCenteredPatchBirth.exact_interaction ev c hc hsep m,
    GSTNativeCenteredPatchBirth.sevenReturn_jets ev c hc hsep m,
    GSTNativeWaveIIExteriorBirth.translated_exterior_all j t i ht⟩
```

holds at every pair of records on every world; the proof term never mentions `V`, `H₀`, `H₁`.

**The countermodel.** Fix any world `V`, any `H : HodgeBigradedBettiData V`, a grade `p`, a ticket
`α ∈ rationalHodgeSubspace (H.hodgeBigrading p)`, a reading `q` with `q α ≠ 0`, a codimension-`p`
point `x : CodimensionPoint V.X p`, and ANY patch data `(R, K, ev, c, m)` and arithmetic data
`(j, t, i)` satisfying `hc`, `hsep`, `ht`. Two records on this very `V`:

* `H₀ := GSTClassicalHodgeStage2GSemanticRigidity.zeroCycleClassData H` (:42-46):
  `analytification := H.analytification`, `hodgeBigrading := H.hodgeBigrading`,
  `cycleClass := fun _ => 0`.
* `H₁ := GLMJanW16.hitDatum V H p ((pointRead x).smulRight α)`: same analytification, same
  bigrading, `cycleClass p Z = pointRead x Z • α` and `0` at other grades.

`GLMJanW16.candidate_source_without_target`:

```lean
CandidateSource ev c hc hsep m j t i ht ∧
  ¬ TicketAccept V (zeroCycleClassData H) p α q ∧
  TicketAccept V (hitDatum V H p ((GSTNativeStalkPacket.pointRead x).smulRight α)) p α q
```

Truth values: candidate source TRUE at both records; acceptance target **FALSE at `H₀`**, **TRUE at
`H₁`** (through the genuine atom `codimensionPointCycle V.X p x ∈ pulseSet V p`, whose class at `H₁`
is `α`). `constant_geometry_model` records that the two data agree on `analytification` and on
`hodgeBigrading p'` at every grade `p'`, so `α` is a ticket at both (`zeroCycleClassData_ticket`).
The pulse set and the atom cycle depend on `V.X` only (GSTNativeActualPulseRange.lean:24-26,
GSTNativeCodimensionCyclePresentation.lean:33-48): the chart data is literally identical.

**The degenerate records the repo already ships, and what each adds.**

* `zeroCycleClassSpine H₀` (GSTClassicalHodgeGeometricCycleClassSpine.lean:162-181) is a
  `GeometricCycleClassSpine V H₀`: the failing record satisfies every spine law
  (`GLMJanW16.zeroRecord_has_spine`). Adding spine laws does not repair the candidate. A full
  `ClassicalG0Inputs` with this class map is `GLMW62.glmZeroInputs` (GLM-PROPOSED).
* `stashBigrading` (GSTPositiveDimensionalLiveCoreKit.lean:216-220): with this legal G0-B field the
  rational Hodge fibre at every positive grade is `⊥` (`rationalHodgeSubspace_stash_eq_bot`, :239),
  so `GLMJanW16.stash_ticket_is_zero : α = 0` for every ticket. No `q` with `q α ≠ 0` exists: the
  target is VACUOUSLY TRUE at positive grade with the same zero class map. Truth thus also flips
  with the bigrading alone (stash: vacuous; honest bigrading + zero class map: false).
* `pureStepG0Inputs D spine` (GSTPureStepBigrading.lean:595-601) is the other extreme: its fibre is
  the whole carrier at every chart (`pureStepG0Inputs_fiber_top`, :620-630), so the target there
  demands surjectivity of the born class map onto all of `H^{2p}`.
* `modelWorldFamily_not_GSTHypothesis_of_nonempty_offWorld` (GSTOffWorldWeightZero.lean:340-351):
  the repo itself proves that a family assembled from the model worlds fails at every nonempty
  off-world. This blocks any repair that instantiates the candidate only at model worlds.

**Why the repair is not a small one.** Everything the candidate proves is compatible with
`cycleClass = 0`. To conclude `q (cl Z) ≠ 0` it needs a law the zero map violates: nonvanishing of
`cl` on a specific pulse. For the prescribed `q` that is the target itself, or, for a single
point, the forbidden chosen q-visible atom. By `GSTNativeActualQFSL.source_iff_hodge` (:51-70)
the hit at `(p, α, q)` is equivalent to `α ∈ LinearMap.range (H.cycleClass p)`.

VERDICT: BREAKS THE CANDIDATE. Countermodel term: `(V, H₀ := zeroCycleClassData H, R, K, ev, c, m,
j, t, i)` for any admissible patch data. Truth values: `CandidateSource` = TRUE and
`TicketAccept V H₀ p α q` = FALSE; at `H₁ := hitDatum V H p ((pointRead x).smulRight α)` (same `V`,
analytification, bigrading, `α`, `q`): `CandidateSource` = TRUE, `TicketAccept` = TRUE. The three
lemmas cannot imply the target; the missing ingredient is a record-dependent admission law, which
is the unpaid ticket comparison.

## (ii) Label/address mismatch

**The record** (GSTGeometricTargetSpaceExtension.lean:146-201):

```lean
  labelCarrier : Fin shape.holes → Option (CodimensionPoint V.X p)          -- :165
  labelAddress : Fin shape.holes → GSTPermanentGeometryReserve.Address       -- :167
  hnav : ∀ (i : Fin shape.holes) (x : CodimensionPoint V.X p),
    labelCarrier i = some x → core.nav x = gate i                            -- :191-192
  hpacket : packet = GSTPersistentDFold.Program.holePacket shape labelAddress holes  -- :195
```

`labelCarrier` occurs only in `hnav`; `labelAddress` occurs only in `hpacket`. No field relates
`labelCarrier i` to `labelAddress i`. The birth is read through the address alone
(`packet_birth`, :504-512): `P.birth d e.packet = ∑ j, e.holes j • P.source d (e.labelAddress j)`.
`Address := Option GeometricAddress` (GSTPermanentGeometryReserve.lean:38-42); `source k none = 0`
(:48-52); the owner's program is `GatedPulses.program (source k)` (:90-95) with
`source d i := if d = i then z i else 0` (GSTPersistentDFoldGraph.lean:119-123).

**The term.** `GLMJanW16.idleAddressExtension V p ell H c` : `GeometricTargetExtension
(GSTPermanentGeometryReserve.program (V, p) H) V p ell` with

```lean
  shape := GSTPermanentGeometryReserve.canonicalNShape 1
  gate := fun _ => (1 : ℚ)
  holes := fun _ => (1 : ℚ)
  labelCarrier := fun _ => (Option.some c : Option (CodimensionPoint V.X p))
  labelAddress := fun _ => (Option.none : GSTPermanentGeometryReserve.Address)
  packet := GSTPersistentDFold.Program.holePacket ... (fun _ => Option.none) (fun _ => (1 : ℚ))
```

Every field holds (`hstage : (canonicalNShape 1).holes ≤ gstTernaryWorldFactorS 0`, i.e. `1 ≤ 1`;
`hnav` by `rfl` as in the owner's `full_cardinal_grading`, :628-670). The single hole is nonzero,
its carrier label is a genuine codimension-`p` point whose gate `hnav` certifies, and its address is
idle. Consequences, `GLMJanW16`:

```lean
theorem idleAddressExtension_birth ... (d : GSTPermanentGeometryReserve.Address) :
    (GSTPermanentGeometryReserve.program (V, p) H).birth d (idleAddressExtension V p ell H c).packet = 0
theorem idleAddressExtension_violates ... :
    ¬ CarrierAddressCompatible (V, p) (idleAddressExtension V p ell H c).shape
      (idleAddressExtension V p ell H c).holes (idleAddressExtension V p ell H c).labelCarrier
      (idleAddressExtension V p ell H c).labelAddress
```

where `CarrierAddressCompatible k s holes labelCarrier labelAddress : Prop :=
∀ i : Fin s.holes, holes i ≠ 0 → ∃ x : CodimensionPoint k.1.X k.2,
labelCarrier i = some x ∧ labelAddress i = some ⟨k, x⟩`.

**What the compatibility lemma must say.** (a) For every nonzero hole, the address is `some ⟨k, x⟩`
on the extension's own chart `k` at the SAME genuine point `x` that `labelCarrier i` names; then,
when the schedule activates `d = labelAddress i`, the hole's birth is `holes i • [x] ≠ 0`
(`pointRead x [x] = 1`). (b) Record equality alone is not enough, as the owner notes: the law must
be proved for an admission and the class read `q (cl [x]) ≠ 0` derived separately;
`CarrierAddressCompatible` only prevents a nonzero hole from emitting zero. The owner's two
constructions never exercise the mixed case: `lattice_remembered_in_reserve` (:419-463) uses
`labelCarrier := none` with a real `label`; `full_cardinal_grading` (:628-670) uses `holes := 0`.

VERDICT: BREAKS THE CANDIDATE's admission route through the D-fold record. Countermodel term:
`idleAddressExtension V p ell H c` — every record field holds, `holes 0 = 1 ≠ 0`,
`labelCarrier 0 = some c`, `labelAddress 0 = none`, and `birth d packet = 0` at every fold `d`. Any
admission argument of the form "nonzero hole at a genuine carrier forces a nonzero birth" is false
at this term. The candidate's three lemmas do not themselves touch this record; the repair is a
`CarrierAddressCompatible` law on `GeometricTargetExtension` plus an independently proved class read.

## (iii) Fully disjoint returns

**What "return" means in the Lean.** `sevenReturn H f g := 4*centered H f g 2 1 + 3*centered H f g 1 2`
(GSTNativeCenteredPatchBirth.lean:73-74), `centered_eq : centered H f g a b = a*b*f*g` (:16-18),
`sevenReturn_eq : sevenReturn H f g = 14*f*g` (:76-79). A "return" is the ring element `2*f*g`;
the only carrier data are the three marks `(R, K, ev)`, so disjointness can only be tested as
annihilation or through the three reads.

**The reads are forced.** With `MarkJets` := the six memberships `f-1 ∈ ker(ev 0)^m`,
`f ∈ ker(ev 1)^m`, `f-1 ∈ ker(ev 2)^m`, `g ∈ ker(ev 0)^m`, `g-1 ∈ ker(ev 1)^m`,
`g-1 ∈ ker(ev 2)^m` (implied by the conclusion of `exact_interaction`,
`GLMJanW16.markJets_of_interaction`), and `0 < m`:

```lean
theorem interaction_reads ... (hm : 0 < m) (hj : MarkJets R K ev m f g) :
    ev 0 (f * g) = 0 ∧ ev 1 (f * g) = 0 ∧ ev 2 (f * g) = 1
theorem interaction_ne_zero ... : f * g ≠ 0
theorem returns_meet_at_center ... (hf : ev 2 f = 1) (hg : ev 2 g = 1) (H : R) :
    ev 2 (GSTNativeCenteredPatchBirth.centered H f g 2 1 *
      GSTNativeCenteredPatchBirth.centered H f g 1 2) = 4
theorem disjoint_returns_force_two_eq_zero ... (h : centered H f g 2 1 * centered H f g 1 2 = 0) :
    (2 : K) = 0
```

So all seven returns (four copies of `centered .. 2 1 = 2fg`, three of `centered .. 1 2 = 2fg`)
read `2` at `C` and `0` at `L, R`; pairwise annihilation forces characteristic 2. The interaction
cannot be hidden from the marks when `0 < m` and `2 ≠ 0` in `K`. In the three-mark model
`R = Fin 3 → K`, `ev i = Pi.evalRingHom _ i` (`threeMark_hc`, `threeMark_hsep`),
`threeMark_interaction : (single 0 1 + single 2 1) * (single 1 1 + single 2 1) = single 2 1`: the
interaction is exactly the center point.

**Two cases where the interaction does NOT occur (missing hypotheses).**

* `m = 0`: `(RingHom.ker ev)^0 = ⊤` (`GLMJanW16.ker_pow_zero`), so every jet condition holds for
  every `f, g` (`jets_vacuous_order_zero`); `f = g = 0` is admissible and gives
  `centered = sevenReturn = 0` (`interaction_can_vanish_order_zero`). The owner's selector is also
  identically zero at order zero: `wave 0 u = 1 - (1 - u^0)^0 = 0` (`wave_order_zero`), so the
  witness built inside `exact_jets` is the zero jet. Both theorems are stated for any `m : Nat`.
* `(14 : K) = 0` (characteristics 2 and 7): `sevenReturn_zero_forces_14_eq_zero` shows the center
  conclusion `sevenReturn - 14 ∈ ker(ev 2)^m` then reads `0`.

**Limit.** The candidate's returns are sections, not cycles. The owner's "seven copies of interior
`C`" and "fully disjoint returns would also cancel `Z`" (research/proof-assembly/gst-auto-runs/
2026-12-31-2353-ist.md:10,17) are cycle-level statements with no counterpart in these Lean
definitions; nothing here separates geometric supports on `X`.

VERDICT: CANDIDATE SURVIVES, after adding the hypotheses `0 < m` and `(14 : K) ≠ 0`. Closing lemmas:
`interaction_reads`, `interaction_ne_zero`, `returns_meet_at_center`,
`disjoint_returns_force_two_eq_zero`. Without those hypotheses the statement is vacuous at `m = 0`
(`interaction_can_vanish_order_zero`) and at characteristic 2 or 7.

## (iv) Global q-silent local branches

**The world** (GLMSingleWord.lean:156-203): `Wit := Fin 3 → ℚ`, `X w = ![0, w 0, 0]`,
`Y w = ![0, 0, w 0]`; `X_sq`, `Y_sq`, `X_Y_sq`, `Y_X_sq` : all four products vanish. Licensed words
are `word c a b := c • 1 + a • X + b • Y` (:225-226), with `word_apply : word c a b w = c • w +
a • X w + b • Y w` (:228-231).

**Exact arithmetic** (coordinates in `(e₀, e₁, e₂)`, `x = e₁`, `y = e₂`):

```
word c a b e₀ = (c, a, b)      word c a b x = (0, c, 0)      word c a b y = (0, 0, c)
(word c a b) * (word c' a' b') = word (c*c') (c*a' + c'*a) (c*b' + c'*b)      -- GLMJanW16.word_mul
q := proj₀ :   q (word c a b x) = 0   for every (c, a, b);   q e₀ = 1;   d := proj₁ : d (word c a b x) = c
X * Y = Y * X = X^2 = Y^2 = 0                                            -- GLMJanW16.letters_product_zero
```

The silent plane `ker q = span {e₁, e₂}` is killed by both letters, so every word acts on it as the
scalar `c`. Products of words are words, so the same holds for every product of licensed words:

```lean
theorem silent_under_products (ws : List (Module.End ℚ Wit))
    (hws : ∀ W ∈ ws, ∃ c a b : ℚ, W = GLMSingleWord.word c a b) :
    ∀ w : Wit, LinearMap.proj 0 w = 0 → LinearMap.proj 0 ((ws.prod) w) = 0
theorem witness_target_true :
    ∃ Z : Wit, LinearMap.proj 0 ((LinearMap.id : Wit →ₗ[ℚ] Wit) Z) ≠ 0
```

This is the content of the kernel-checked `GLMSingleWord.witness_no_push` (:296-307): `q e₀ ≠ 0`,
`q x = 0`, `d x ≠ 0`, and `q (word c a b x) = 0` for all `c a b`. The pivot `x` is silent to `q` but
visible to another reading `d` — the shape of "interior `C` is not prechosen q-visible". At this
world `cl = id` is surjective, so the acceptance target is TRUE (`Z = e₀`), while every licensed-word
reading of the pivot is FALSE.

**Implication.** Let a candidate produce its witness as `Z = W · Z₀`, where `Z₀` is a pivot cycle
with `q (cl Z₀) = 0` and `W` is built from licensed letters (D-fold `nativeFold`, `response`,
schedules: all ℚ-linear in the packet). Its hit `q (cl Z) ≠ 0` is then FALSE at the witness world
although the target is TRUE there, so it is not a proof of the target: a hit exists only outside
the orbit of the pivot. The candidate under test reads its hit on scalars of `[C]`-type cycles
(`4Δ₂₁ + 3Δ₁₂`, `+7` baseline, exterior `+4` at `t = 2`), with `C` not prechosen q-visible. That
q-visibility cannot come from the wave or fold algebra applied to `C`; it needs a pulse outside the
word orbit of `C` with an independently proved read, or a proof that `C` itself is q-visible.
Selecting such a pulse by `q` is the forbidden chosen atom.

VERDICT: BREAKS THE CANDIDATE for every candidate whose hit is a reading of a licensed word on a
q-silent pivot. Countermodel term: `(Wit, cl := LinearMap.id, letters X, Y, q := LinearMap.proj 0,
d := LinearMap.proj 1, pivot x := ![0,1,0], ticket α := ![1,0,0])`. Truth values: target TRUE
(`q (id e₀) = 1 ≠ 0`); candidate hit FALSE (`q ((ws.prod) x) = 0` for every list `ws` of licensed
words); product interaction of the two letters FALSE (`(X * Y) w = 0` for all `w`).

## Audit: `GSTNativeActualQFSL.actual_q_hit_iff_atom_hit`

GSTNativeActualQFSL.lean:72-76:

```lean
theorem actual_q_hit_iff_atom_hit (p : ℕ)
    (q : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ) :
    (∃ Z ∈ pulseSet V p, q (H.cycleClass p Z) ≠ 0) ↔
    (∃ x : GSTNativeCodimensionCyclePresentation.CodimensionPoint V.X p,
      q (H.cycleClass p (GSTNativeCodimensionCyclePresentation.codimensionPointCycle V.X p x)) ≠ 0)
```

**What "atom hit" means.** `CodimensionPoint X p := {x : X // Order.coheight x = p}`
(GSTNativeCodimensionCyclePresentation.lean:33-34): a genuine scheme point of `V.X` of coheight
`p`, i.e. the generic point of an irreducible closed subset of codimension `p`.
`codimensionPointCycle X p x` (:37-48) is the unit rational algebraic cycle supported at that
point. "Atom hit" = some such point's unit cycle has a class with nonzero `q`-read.

**Proved or assumed.** Proved, not assumed (:77-92). Forward: by contradiction; if no atom hits,
`packet_roundtrip` (GSTNativeActualPulseRange.lean:35-53) rewrites `Z` as the realization of its
finite presentation by genuine points, `linearMap_realizeFiniteCodimensionPresentation`
(GSTNativeCodimensionCyclePresentation.lean:135-145) distributes `q` over the finite sum, and every
term is zero. Backward: `genuine_atom_mem` (GSTNativeActualPulseRange.lean:28-30, through
`actual_original_X_atom`). The proof uses classical reasoning (`by_contra`, a `CompactSpace`
instance) and no spine law. The file requests `#print axioms actual_q_hit_iff_atom_hit` at :108;
this worker did not run Lean and does not re-certify the printed set.

**What it does and does not give.** (a) It is a theorem about an arbitrary ℚ-linear `H.cycleClass p`;
it is record-blind like the candidate's lemmas: at the zero record both sides are FALSE
(`GLMJanW16.atom_hit_zeroCycleClassData`). (b) It reduces any hit to a single-atom hit, so a hit by
a combination such as `7[C]` exists only if some genuine codimension-`p` point of `V.X` already has
a `q`-nonzero class. (c) It supplies no such point: the forward direction is by contradiction and
produces no witness. (d) It does not license choosing the point by `q`; the owner's rule against a
chosen q-visible atom still applies to any construction that uses it that way.

## Repairs that are actual gaps, and the companion file

1. Add `0 < m` and `(14 : K) ≠ 0` to any use of `exact_interaction`/`sevenReturn_jets` as a
   nonvanishing statement (§iii).
2. Add a carrier–address compatibility law to `GeometricTargetExtension` (§ii);
   `GLMJanW16.CarrierAddressCompatible` is the minimal form.
3. The class map must enter somewhere: no record-blind lemma can yield the target (§i, §iv). The
   needed law is an independently proved nonzero read on an explicit cycle, which is the ticket
   comparison the work order names as unpaid.

Owner names consumed by `GLMProposed/GLMJanW16.lean`, each read at `4b21d8a4`:
`GSTNativeCenteredPatchBirth.sectionAt/centered/centered_eq/sevenReturn/sevenReturn_eq/
exact_interaction/sevenReturn_jets` (:11-18, :56-103); `GSTNativeMarkedFiniteJet.wave`
(GSTNativeMarkedFiniteJet.lean:9); `GSTNativeWaveIIExteriorBirth.exteriorShift/
translated_exterior_all` (:54-56, :81-94); `GSTClassicalHodgeStage2GSemanticRigidity.zeroCycleClassData`
(:42-46); `GSTClassicalHodgeGeometricCycleClassSpine.GeometricCycleClassSpine/zeroCycleClassSpine`
(:60-92, :162-181); `GSTPositiveDimensionalLiveCoreKit.stashBigrading/
rationalHodgeSubspace_stash_eq_bot` (:216-220, :239); `GSTNativeActualPulseRange.pulseSet/
genuine_atom_mem` (:24-30); `GSTNativeCodimensionCyclePresentation.CodimensionPoint/
codimensionPointCycle` (:33-48); `GSTNativeStalkPacket.pointRead/pointRead_atom`
(GSTNativeStalkPacket.lean:16-22); `GSTGeometricTargetSpaceExtension.GeometricTargetExtension/
coreChart/packet_birth` (:146-201, :127-137, :504-512); `GSTGeometricTargetSpace.enrichWithCarry/
zero_lt_four` (:138-147, :83); `GSTPermanentGeometryReserve.Address/source/program/canonicalNShape`
(:38-52, :90-95, :346); `GSTPersistentDFold.Program.holePacket` (GSTPersistentDFoldCore.lean:121-123);
`GSTPersistentDFoldGraph.GatedPulses.program` (:119-123); `GSTNCohomology.NShape` and
`GSTNCohomologyV3.HoleCoordinates` (waves/GSTNCohomology.lean:74, waves/GSTNCohomologyV3.lean:27);
`GLMSingleWord.Wit/X/Y/word/word_apply/X_sq/Y_sq/X_Y_sq/Y_X_sq` (:156-231).
