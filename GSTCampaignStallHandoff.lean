import GSTOwnerBottSupportLanding
import GSTOwnerPrimeNativeBatch

/-!
# THE STALL-HANDOFF PIPELINE — the conditional module (Wave 6, task W6-4)

W5-d's THEOREM SHP (the stall-handoff pipeline) + THEOREM S2C (the
seed-to-certificate bridge), delivered in the `GSTUniversalGenuineClosure`
discipline: every remaining mathematical input is a NAMED grade-labeled
`Prop`-valued gate, and the pipeline theorem is a ONE-APPLICATION
composition of the corpus's own kernel-checked pieces — zero new
mathematics, zero placeholder gaps.

## The chart datum (the corpus's own charge/recycling configuration)

The gates and the discharge are stated over the charge/recycling types of
`GSTOwnerBottSupportLanding` §ChargeRecycling, instantiated at `K = ℚ`
(the corpus's own rational-instantiation pattern):

* `A` — the actual cycle group (a `ℚ`-module); `red : A →+ B` — the
  coefficient read: an actual cycle's read class in the integral read
  space `B`;
* `r : B →ₗ[ℚ] F` — the modular read into the residual read-target
  letters `F`; `delta : B →ₗ[ℚ] T` — the Bockstein charge map into the
  charge space `T`; `hzero`/`hexact` — the coefficient exactness laws,
  carried VERBATIM in the hypothesis shape of the corpus recycling law
  `GSTOwnerBottSupportLanding.integral_read_iff_charge_recycled`
  (Landing:447);
* `cl : A →ₗ[ℚ] F` — the chart's linear native read map, welded to the
  recycling composite on actual cycles by the structural compatibility
  `hweld : ∀ a, cl a = r (red a)` (the read of an actual cycle's class is
  the same computed linearly or through the integral coefficient system).

## The two stages (W5-d §1.2), as the two named gates

* **STAGE 1 (the composite bulk — the protection theorem).** At the
  firing depth the composite certifies a native sector `W₁` of
  RECYCLABLE directions — every certified direction is the read of a
  charge-free (recycled) read class — carrying at least TWO independent
  jointly native directions (the seed lattice of S2C(a)). Gate:
  `StageOneNativeSector` (§1). The linear weld `W₁ ≤ LinearMap.range cl`
  — NB:132's own hypothesis, "consumed verbatim" per W5-d §2.1 item 1 —
  is NOT assumed: it is DERIVED inside the discharge by the corpus
  recycling law Landing:447 (a charge-free read class is the read of an
  ACTUAL cycle), which is exactly the content of that law.
* **STAGE 2 (the handoff — the Route-A one-cycle certificate).** ONE
  prime `ell`, ONE residual basis `coord : (F ⧸ W₁) ≃ₗ[ℚ] (Fin c → ℚ)`
  (the seed-anchored coordinates of S2C(a)), ONE actual certificate read
  family `R` with integral coordinate table `D` whose mod-`ell`
  reduction matches the corpus's own unit-upper-triangular highJets
  pattern. Gate: `HandoffCertificate` (§1) — the I-MODTATE content stated
  in the exact hypothesis shape the batch certificate theorems consume
  (`GSTOwnerPrimeNativeBatch.original_source_of_one_residual_jet_batch`,
  NB:132; the W = 0 case is `universal_source_of_one_modular_jet_batch`,
  NB:107).

## The pipeline theorem

`stall_handoff_discharge` (§3): `StageOneNativeSector + HandoffCertificate
⟹ Function.Surjective cl` — the chart's native sources: every residual
target letter is the read of an ACTUAL cycle (W5-d (d)). The proof
applies Landing:447 once (the weld) and NB:132 once (the handoff, with
the stage-one native sector as its quotient input); everything else is
pure logic.

## Sector identification receipts (§2, one application each)

The stage-one sector is the composite's canonical charge kernel —
`stage_one_sector_eq_canonical_charge_kernel` applies
`GSTOwnerBottSupportLanding.canonical_charge_kernel` (Landing:506): the
recyclable sector `Submodule.map r delta.ker` IS the kernel of the
canonical obstruction map `ω = (map delta r.ker).mkQ ∘ (delta ∘ s)` (the
composite's engine law, W1-e A5/A6 of SHP-1); and the exact stage-one
rank accounting (certified recyclable dims + canonical obstruction rank
= total) is `stage_one_rank_accounting`, applying
`GSTOwnerBottSupportLanding.canonical_charge_rank` (Landing:533) — the
corpus form of the STALL accounting (W4-g R23).

## NO-MERCY SHIP LABEL (R23, mandatory, inherited from W5-d §F)

This module is the pipeline ARCHITECTURE, not a proof of chart-HC.
Stage 1 is a protection theorem with an exact price list; stage 2
localizes the remaining HC-grade content into the one named certificate
gate. NOTHING unconditional is claimed: both gates are explicit named
hypotheses of the discharge, and the descent step (e) of SHP (the
primitive-open comparison converting read combinations into actual
native sources on the ambient chart) plus the pattern-side realization
of `hmod` (Lemma ED + Lemma ML — the address side) remain the campaign's
named classical leaves (W5-d SHP-5), NOT claimed here.
-/

noncomputable section

namespace GSTCampaignStallHandoff

section Pipeline

variable {A B F T : Type*}
  [AddCommGroup A] [Module ℚ A]
  [AddCommGroup B] [Module ℚ B]
  [AddCommGroup F] [Module ℚ F]
  [AddCommGroup T] [Module ℚ T]

/-! ## §1 The two named gates of the pipeline -/

/-- **GATE 1 — STAGE ONE: the composite's certified native sector at the
firing depth** (grade: stage-1 supply — the machine-verified composite
accounting of W4-g STALL + W3-c Thm C, here taken as the named supply;
its own Lean formalization is a separate campaign debt).

MISSING INPUT (HYPOTHESIS STAGE-1): the composite's stage-one output at
a live chart, stated over the corpus's charge/recycling types. Two
components:

* (SO-a) THE CERTIFIED SECTOR IS RECYCLABLE: `W₁ ≤ Submodule.map
  r delta.ker` — every certified direction of the sector is the modular
  read of a CHARGE-FREE read class (the composite's recycling
  accounting: the certified directions are the recycled/uncharged reads
  on the batch's own supports; the composite is receipt-free, R23). By
  Landing:506 this sector is exactly the composite's canonical charge
  kernel `ker ω` (see §2) — the firing-depth kernel of the canonical
  obstruction map. This is the recycling-language form of stage 1's
  `W₁ ≤ range cl` output: the linear weld is DERIVED in the discharge by
  the recycling law Landing:447, not assumed.
* (SO-b) THE KERNEL COUNT: `2 ≤ finrank W₁` — the firing-depth kernel
  carries at least TWO independent jointly native directions (the seed
  lattice Λ_seed = ℤ⟨r_j⟩ + Λ_U of S2C(a), which spans W₁ rationally;
  the ≥2 native reads of the mission statement, forced by
  `c > 3^{n*} ≥ κ(n*)·τ_charge`). NOT consumed by the discharge: the
  handoff is rank-agnostic by construction (W5-d Corollary: no I-LIVE,
  I-DIST, I-RANK or window count at stage 2); the count is the
  protection theorem's own guarantee, recorded here because it is part
  of what stage 1 honestly certifies. -/
def StageOneNativeSector
    (W₁ : Submodule ℚ F) (r : B →ₗ[ℚ] F) (delta : B →ₗ[ℚ] T) : Prop :=
  W₁ ≤ Submodule.map r delta.ker ∧ 2 ≤ Module.finrank ℚ W₁

/-- **GATE 2 — STAGE TWO: the handoff certificate (I-MODTATE, one prime,
one lattice, one open variety)** (grade: HC-grade — the mod-`ell` lattice
bit; the pattern-side realization is the classical ED/ML leaf, W5-d
§2.1 items 2–3; the coordinate integrality [hcl] is free for actual
cycles).

MISSING INPUT (HYPOTHESIS STAGE-2): the I-MODTATE content, stated as the
hypothesis shape the batch certificate theorem NB:132 consumes. There is
ONE prime `ell`, ONE residual basis `coord` of `F ⧸ W₁`, and ONE actual
certificate read family `R : Fin (n+1) → A` with an integral coordinate
table `D : Fin (n+1) → Fin c → ℤ` such that:

* (HC-hcl) [the read side] `coord (W₁.mkQ (cl (R i))) j = (D i j : ℚ)`
  — the read coordinates of the certificate family in the residual
  basis are INTEGRAL (free: classes of actual cycles are integral
  reads; the Bockstein charge is never formed, Ω never exists);
* (HC-hmod) [the pattern side] `(D i j : ZMod ell) = highJets (ZMod ell)
  n c (unitPacket (ZMod ell) c) i j` — the mod-`ell` reduction of the
  coordinate table is the corpus's own unit-upper-triangular terminal
  read pattern (Lemma ED + Lemma ML realize arbitrary integral read
  tuples by deposit cycles on the address side — the classical leaf;
  the terminal matrix has unit diagonal and zero strictly-lower triangle
  mod `ell`, `batch_diagonal` NB:42 / `batch_zero_below` NB:47 — hence
  det ≡ 1 mod `ell`; machine re-verified at all 14 stall configurations,
  W5d_check Part D).

This is the mod-`ell` lattice surjectivity `L̃ = Λ_U + ℓL̃` in its
consumed form: by Theorem A-CERT (W3-g §2.2 — classical bridge, not
formalized here) the certificate data exist at `ell` iff chart-HC ∧
`ell ∤` the saturation index. NB:132's depth condition `c ≤ n` and the
primality `Fact ell.Prime` are carried as data by the discharge. -/
def HandoffCertificate
    (ell n c : ℕ) (cl : A →ₗ[ℚ] F) (W₁ : Submodule ℚ F)
    (coord : (F ⧸ W₁) ≃ₗ[ℚ] (Fin c → ℚ)) : Prop :=
  ∃ (R : Fin (n + 1) → A) (D : Fin (n + 1) → Fin c → ℤ),
    (∀ i j, coord (W₁.mkQ (cl (R i))) j = (D i j : ℚ)) ∧
    (∀ i j, (D i j : ZMod ell) =
      GSTOwnerPrimeJetCollision.highJets (R := ZMod ell) n c
        (GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c) i j)

/-! ## §2 The sector identification receipts (the composite's own engine
laws, one application each) -/

/-- **THE STAGE-ONE SECTOR IS THE CANONICAL CHARGE KERNEL.** The
composite's firing-depth kernel — the kernel of the canonical obstruction
map `ω = (map delta r.ker).mkQ ∘ (delta ∘ s)` over the carrier section
`s` — IS the recyclable sector of Gate 1: `ker ω = map r delta.ker`
(W1-e A5/A6, the composite's engine law of SHP-1; the weld of W5-d §2.1
item 1 from the composite's own side). One application of
`GSTOwnerBottSupportLanding.canonical_charge_kernel` (Landing:506). -/
theorem stage_one_sector_eq_canonical_charge_kernel
    (r : B →ₗ[ℚ] F) (delta : B →ₗ[ℚ] T) (s : F →ₗ[ℚ] B)
    (hsection : ∀ x, r (s x) = x) :
    LinearMap.ker ((Submodule.map delta r.ker).mkQ.comp (delta.comp s)) =
      Submodule.map r delta.ker :=
  GSTOwnerBottSupportLanding.canonical_charge_kernel r delta s hsection

/-- **THE STAGE-ONE RANK ACCOUNTING (the STALL law, corpus form).** The
exact loss formula: certified recyclable dimensions plus canonical
obstruction rank equals the whole residual target — `finrank (map r
delta.ker) + finrank ω.range = finrank F`. This is the Lean form of the
stage-one accounting `h_res = (h_res − κ(n*+1)·τ_charge) + h_∞` (W4-g
STALL, R23). One application of
`GSTOwnerBottSupportLanding.canonical_charge_rank` (Landing:533). -/
theorem stage_one_rank_accounting
    [FiniteDimensional ℚ F]
    (r : B →ₗ[ℚ] F) (delta : B →ₗ[ℚ] T) (s : F →ₗ[ℚ] B)
    (hsection : ∀ x, r (s x) = x) :
    Module.finrank ℚ (Submodule.map r delta.ker) +
      Module.finrank ℚ
        ((Submodule.map delta r.ker).mkQ.comp (delta.comp s)).range =
      Module.finrank ℚ F :=
  GSTOwnerBottSupportLanding.canonical_charge_rank r delta s hsection

/-! ## §3 THE PIPELINE THEOREM (SHP + S2C, the conditional form) -/

/-- **THE STALL-HANDOFF DISCHARGE.** STAGE 1 + STAGE 2 ⟹ THE CHART'S
NATIVE SOURCES: given the composite's certified native sector
(`hSO : StageOneNativeSector`) and the one-prime handoff certificate
(`hHC : HandoffCertificate`) on the chart's charge/recycling
configuration, the chart's native read map `cl` is SURJECTIVE — every
residual target letter of `F` is the read of an ACTUAL cycle. This is
W5-d's two-stage sector closure, CONCLUSION (d), delivered as one
surjectivity statement.

The proof is a one-application composition of the corpus's own pieces:

* **THE WELD (S2C(a))** — one application of the recycling law
  `GSTOwnerBottSupportLanding.integral_read_iff_charge_recycled`
  (Landing:447): a certified direction is the read of a charge-free
  read class, and a charge-free read class is the read of an ACTUAL
  cycle (witness `w = 0` on the uncharged class, exactness `hexact`).
  With the chart weld `hweld` this yields `W₁ ≤ LinearMap.range cl` —
  NB:132's own hypothesis `hW`, the stage-one native sector in the
  linear form, consumed verbatim.
* **THE HANDOFF (NB:132)** — one application of the residual jet-batch
  certificate
  `GSTOwnerPrimeNativeBatch.original_source_of_one_residual_jet_batch`:
  with the stage-one native sector as the quotient input (`hW`), the
  residual basis `coord` as the coordinate chart, and the certificate
  family `R`/table `D` of Gate 2 as the read input, the mod-`ell`
  unit-upper-triangular read pattern forces the FULL read map
  surjective.

NOT consumed: the kernel count (SO-b) — the handoff is rank-agnostic
(W5-d Corollary: stage 2 needs no I-LIVE/I-DIST/I-RANK/window input; it
fires even where the composite's window is empty). NOT claimed: the
descent (e) — the primitive-open comparison of SHP-5, a named classical
leaf of the campaign. -/
theorem stall_handoff_discharge
    (ell n c : ℕ) [Fact ell.Prime] (hc : c ≤ n)
    (cl : A →ₗ[ℚ] F) (red : A →+ B) (r : B →ₗ[ℚ] F)
    (delta : B →ₗ[ℚ] T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (hweld : ∀ a, cl a = r (red a))
    (W₁ : Submodule ℚ F)
    (hSO : StageOneNativeSector W₁ r delta)
    (coord : (F ⧸ W₁) ≃ₗ[ℚ] (Fin c → ℚ))
    (hHC : HandoffCertificate ell n c cl W₁ coord) :
    Function.Surjective cl := by
  obtain ⟨R, D, hcl, hmod⟩ := hHC
  obtain ⟨hsector, _⟩ := hSO
  -- THE WELD (S2C(a)): one application of the recycling law Landing:447
  -- — every certified direction of the stage-one sector is the actual
  -- read of an actual cycle, so the sector lies in the native range.
  have hW : W₁ ≤ LinearMap.range cl := by
    intro x hx
    obtain ⟨b, hb, hbx⟩ := Submodule.mem_map.mp (hsector hx)
    obtain ⟨a, ha⟩ :=
      (GSTOwnerBottSupportLanding.integral_read_iff_charge_recycled
        red r delta hzero hexact b).mpr
        ⟨0, map_zero r, by rw [map_zero delta, LinearMap.mem_ker.mp hb]⟩
    exact ⟨a, by rw [hweld a, ha, hbx]⟩
  -- THE HANDOFF (NB:132): one application of the residual jet-batch
  -- certificate, with the stage-one native sector as its quotient input.
  exact GSTOwnerPrimeNativeBatch.original_source_of_one_residual_jet_batch
    ell n c hc cl W₁ hW coord R D hcl hmod

end Pipeline

/-! ## §4 THE HYPOTHESIS LEDGER (the two named gates + the structural
chart data)

The complete remaining content of the pipeline at a chart, every item an
explicit named parameter of `stall_handoff_discharge`. Instantiating the
two gates on a live chart closes that chart's residual sector (given the
structural data); nothing less closes it, nothing more is needed at the
certificate stage.

| Gate | Missing input | Grade | Declared as | Consumed by |
|---|---|---|---|---|
| STAGE-1 | the composite's certified sector at the firing depth: recyclable directions (charge-free reads, = the canonical charge kernel `ker ω` by Landing:506) with ≥ 2 jointly native seed dims (W4-g STALL + W3-c Thm C — machine-verified arithmetic `W5d_check`, Lean-formalization debt) | stage-1 supply (machine-verified; Lean debt) | `StageOneNativeSector W₁ r delta` (§1) | `stall_handoff_discharge` (parameter `hSO`; the linear weld derived by Landing:447) |
| STAGE-2 | I-MODTATE at one prime: the one-cycle residual certificate — an actual read family with integral coordinates in the residual basis and the mod-`ell` unit-upper-triangular highJets pattern (≡ `L̃ = Λ_U + ℓL̃` by A-CERT, classical bridge) | HC-grade (+ the ED/ML pattern realization as classical leaf) | `HandoffCertificate ell n c cl W₁ coord` (§1) | `stall_handoff_discharge` (parameter `hHC`) |
| structural | `hzero`/`hexact` (Bockstein coefficient exactness — the standing hypotheses of the corpus recycling laws), `hweld` (the chart weld `cl = r ∘ red` on cycles), `coord` (the residual basis), `hc` + `Fact ell.Prime` (the certificate shape: depth ≥ c−1, primality) | classical / data | explicit parameters of `stall_handoff_discharge` | the weld step and the NB:132 application |

Receipts of the composite-side engine laws (one application each, §2):
`stage_one_sector_eq_canonical_charge_kernel` (Landing:506),
`stage_one_rank_accounting` (Landing:533) — the STALL accounting's corpus
form, `certified + stall = total`.
-/

/-! ## Receipts (conditional form: no placeholder gap, no sorry, no new
axiom) -/

#check StageOneNativeSector
#check HandoffCertificate
#check stage_one_sector_eq_canonical_charge_kernel
#check stage_one_rank_accounting
#check stall_handoff_discharge
#print axioms stage_one_sector_eq_canonical_charge_kernel
#print axioms stage_one_rank_accounting
#print axioms stall_handoff_discharge

end GSTCampaignStallHandoff

end -- noncomputable section

/-!
MODULE STATUS (Wave 6, task W6-4 — the stall-handoff pipeline, CONDITIONAL
FORM). The two named gates of W5-d's closure architecture are delivered
as grade-labeled `Prop`-valued definitions — `StageOneNativeSector` (the
composite's certified recyclable sector with the ≥ 2 jointly native seed
count, stated over the corpus's charge/recycling types of
`GSTOwnerBottSupportLanding` §ChargeRecycling) and `HandoffCertificate`
(the I-MODTATE one-prime certificate data in the exact hypothesis shape
consumed by the residual jet-batch certificate
`GSTOwnerPrimeNativeBatch.original_source_of_one_residual_jet_batch`
NB:132) — and the pipeline theorem `stall_handoff_discharge`
composes, in one application each: the recycling law
`GSTOwnerBottSupportLanding.integral_read_iff_charge_recycled`
(Landing:447) for the S2C(a) weld (`W₁ ≤ LinearMap.range cl` — NB:132's
`hW`), and NB:132 itself for the handoff. The two sector receipts of §2
are one-application restatements of Landing:506 and Landing:533. ZERO
placeholder tokens, ZERO `sorry`, ZERO new axioms; expected axiom set
for every `#print axioms` receipt above: `[propext, Classical.choice,
Quot.sound]`.

ADAPTATION NOTES (blueprint vs corpus, honest):
1. NB:132's ACTUAL signature (read in full, not from memory) consumes
   `(ell n c : ℕ) [Fact ell.Prime] (hc : c ≤ n)`, the sector `W` with
   `hW : W ≤ LinearMap.range cl`, the residual basis
   `coord : (H ⧸ W) ≃ₗ[ℚ] (Fin c → ℚ)`, the family `R : Fin (n+1) → A`
   and table `D : Fin (n+1) → Fin c → ℤ` with `hcl` (integral
   coordinates of `W.mkQ (cl (R i))`) and `hmod` (the highJets/unitPacket
   mod-`ell` pattern). Gate 2 was stated in exactly this shape; `hc` and
   `Fact ell.Prime` are carried as data by the discharge.
2. The stage-one gate states the composite's output in the composite's
   own recycling language (`W₁ ≤ map r delta.ker` + the seed count),
   NOT in the linear form `W₁ ≤ range cl`: the linear weld is the
   content of the recycling law Landing:447 and is DERIVED inside the
   discharge, so that the discharge is genuinely the stated
   one-application composition (NB:132 + the recycling law).
3. The kernel count (SO-b, `2 ≤ finrank W₁`) is recorded in the gate
   but NOT consumed by the discharge — faithful to the architecture:
   the handoff is rank-agnostic (W5-d Corollary).
4. Descent (e) and the ED/ML pattern realization remain named classical
   leaves; the A-CERT equivalence (certificate data ⟺ chart-HC ∧
   ℓ-coprimality) is documented, not formalized.

REGISTRATION NOTE for the push protocol: registered as a NEW ROOT of
`GSTOwnerMatchingWaveBirthLib` (`"GSTCampaignStallHandoff"` appended to
the roots list of lakefile.toml, after `"GSTOwnerBottSupportLanding"` —
DONE at delivery time). It imports only corpus modules
(`GSTOwnerBottSupportLanding`, `GSTOwnerPrimeNativeBatch`) and adds no
import-cone reach beyond the existing owner lane.

BUILD VERIFICATION NOTE (honest, sandbox limitation): no Lean toolchain
is installed in this delivery sandbox (no `lake`/`lean` binary; the
`HCProof` lake project and its `v4.33.0-rc2` + Mathlib toolchain are not
materialized here), so the module was NOT machine-compiled in this
sandbox. Every identifier was grep-verified against the compiled corpus
sources (Landing:447/:506/:533, NB:20/:132, JetCollision:193) and every
proof step mirrors compiled corpus patterns (`Submodule.mem_map.mp`
3-component obtain Landing:518; anonymous range-membership constructor
NB:153; `rintro` on a `≤` goal JetCollision:294; the `.mpr` existential
witness form). The owner's Lean run at the registered root is the
pending machine check.
-/
