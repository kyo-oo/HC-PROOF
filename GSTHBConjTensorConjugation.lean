import Mathlib
import GSTGeometricRealizationStage2G
import GSTG0BArbitraryWorld

/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.
-/

/-!
# V07 — HB-CONJ, PIN-VERIFIED: THE TENSOR CONJUGATION AT EVERY RATIONAL CARRIER

**Task V07 of the wave-29 Front V swarm** (R9-TODO-MASTER: "HB-CONJ —
`conj_add`/`conj_mul` pin-verify (research/pin/mathlib-51e6992/Complex/*; the
`TensorProduct.map` conjQ instantiation)").  This module executes the row in
three kills:

## Kill 1 — THE PIN VERDICT ON THE TWO NAMED TOKENS (both DEAD at the vintage)

The pin cache (`research/pin/mathlib-51e6992/`) carries NO `Mathlib/Data/
Complex/*` copy (49 files, all algebraic geometry / commutative algebra), so
the verdict was minted against the vintage itself, commit
`51e6992efd06126df61a496bebf8f49482a4e129` (v4.33.0-rc2), fetched verbatim from
`leanprover-community/mathlib4` and byte-diffed identical to the campaign pin
(SEVEN files verified; the repo's own `lake-manifest.json` pins CI's mathlib
at EXACTLY this revision).  Verbatim reference copies are dropped beside this
module in `pin-vintage/` for every future agent to grep.

* `Complex.conj_add` — **DEAD**.  An exhaustive declaration scan of all 8302
  vintage `.lean` files finds ZERO declarations named `conj_add` in any
  namespace.  There is no `Complex.conj_add` at 51e6992, exactly the rc2
  kill-class of `Finset.singleton`/`Ideal.eq_top_of_one_mem`.
* `Complex.conj_mul` — **DEAD**, with FOUR near-name traps certified inert:
  `Complex.conj_mul'` (`Mathlib/Analysis/Complex/Basic.lean:361` —
  `conj z * z = ‖z‖ ^ 2`, NORM-square content, namespace `Complex` opened at
  `:58`); `RCLike.conj_mul` (`Mathlib/Analysis/RCLike/Basic.lean:468`); the
  group-theory `conj_mul` (`Mathlib/Algebra/Group/Conj.lean:93` — conjugation
  `b * a * b⁻¹ * (b * c * b⁻¹) = b * (a * c) * b⁻¹`, a DIFFERENT algebra);
  `Complex.normSq_eq_conj_mul_self` (`Mathlib/Data/Complex/Basic.lean:545`).
* `Complex.conj` itself — NOT A CONSTANT: a scoped notation
  `scoped[ComplexConjugate] notation "conj" => starRingEnd _`
  (`Mathlib/Algebra/Star/Basic.lean:346`); the f10a30f CI verdict already
  killed it (`Unknown constant`, the 55-error cascade), and the repo's landed
  repair spells the interface factor as the structure literal
  `Complex.mk c.re (-c.im)` (`GSTG0BArbitraryWorld.lean:319`).
* BONUS KILL (the P1 token of the three landed gate twins): `Complex.algebraMap_eq`
  — **DEAD** at the vintage (zero declarations; the three landed twins
  `GSTG0BLineGate.lean:292`, `GSTG0BFinitePointGate.lean:298`,
  `GSTG0BTwelvePointGate.lean` carry it as their own documented
  "one unverified token" and NONE of the three has ever been CI-built — the
  run-325 build graph replays 384 GST modules and not one G0B gate).  This
  module uses ZERO `algebraMap` tokens anywhere.

## Kill 2 — THE LIVE ROUTE (the content the dead names promised, pin-cited)

The pinned vintage's OWN live names carry the add/mul battery:

* the `StarRing ℂ` instance — `Mathlib/Data/Complex/Basic.lean:460-464`, its
  `star` field the structure literal `⟨z.re, -z.im⟩` (`:461`);
* `star_add` (`Mathlib/Algebra/Star/Basic.lean:236`, exported `:238`, `@[simp]`
  `:240`; the ℂ instance field at `:464`) — the dead `conj_add`'s content;
* `star_mul'` (`Mathlib/Algebra/Star/Basic.lean:167-168`, the commutative law)
  — the dead `conj_mul`'s content;
* `star_star` (`Mathlib/Algebra/Star/Basic.lean:77-78`; ℂ `star_involutive`
  field at `:462`) — the double-conjugation content;
* `starRingEnd` (`Mathlib/Algebra/Star/Basic.lean:340-343`) and
  `starRingEnd_apply` (`:351`, `rfl`).

§1 mints the corpus battery in the landed twin idiom (bare structure
projections, ZERO dead tokens, all laws `Complex.ext_iff`-components —
`Complex.ext` at `Mathlib/Data/Complex/Basic.lean:60-62`, `attribute
[local ext]` at `:64` generating `Complex.ext_iff`, the CI-green discipline of
`GSTProjectiveAnalyticConnectedness.lean:215-218`), then certifies the whole
battery AS the pinned conjugation by DEFEQ (`hbConjC_eq_star`,
`hbConjC_eq_starRingEnd`, both `rfl`) and certifies add/mul/double at the LIVE
pinned names (`star_add`, `star_mul'`, `star_star`).  The anonymous
projections `z.1`/`z.2` ARE the named fields `re`/`im`
(`Mathlib/Data/Complex/Basic.lean:35-39`), so the literal is alpha-equal to
the interface factor — the receipt `hbConjC_eq_mk` makes the bridge explicit.

## Kill 3 — THE `TensorProduct.map` conjQ INSTANTIATION (the row's term)

The ℚ-linear package `conjQ : ℂ →ₗ[ℚ] ℂ` — the row's named "ℚ-linear
`Complex.conj`" — is minted by the vintage's OWN bundler
`AddMonoidHom.toRatLinearMap` (`Mathlib/Algebra/Module/LinearMap/Rat.lean:23-25`,
`{ f with map_smul' := map_rat_smul f }`), whose `map_smul'` field is
`map_rat_smul` (`Mathlib/Algebra/Module/Rat.lean:42-46`) — ANY additive map
commutes with ℚ-smul.  THE ℚ-MODULE DIAMOND ON ℂ IS DEAD BY MATHLIB'S OWN
HAND: `subsingleton_rat_module` (`Mathlib/Algebra/Module/Rat.lean:54-56`) —
`Subsingleton (Module ℚ E)` for every `AddCommGroup E` — so whichever
instance path the elaborator picks (`Complex.instModule` via
`Module ℚ ℝ`, `Mathlib/LinearAlgebra/Complex/Module.lean:97`, or the
`Algebra ℚ ℂ` path), the `map_smul'` law holds identically.  NO `algebraMap`
unfolding, NO `Algebra.smul_def`, NO instance gamble.

The HB-CONJ row's term — `map := TensorProduct.map (conjQ : ℂ →ₗ[ℚ] ℂ)
LinearMap.id` (`TensorProduct.map` at
`Mathlib/LinearAlgebra/TensorProduct/Map.lean:56`, `map_tmul` `:61-64` `rfl`,
the kernel-green certified idiom of `GSTPositiveDimensionalLiveCoreKit.lean:440-457`)
— is landed as `hbConjTensorConjugation : HodgeConjugation VQ` at EVERY
rational carrier `VQ`, the two law fields proven by tensor induction
(`TensorProduct.induction_on`, `Mathlib/LinearAlgebra/TensorProduct/Defs.lean:129`;
`TensorProduct.smul_tmul'`, `Defs.lean:306`) with the interface factor bridged
EXPLICITLY by `hbConjC_eq_mk` (no silent defeq at the kill line), plus the
receipt battery: the pure-tensor receipt, the involution, the κ-general
bottom law and the tensor top law (the landed twins' §1.3-§2 pattern,
`GSTG0BLineGate.lean:379-453`).

## The named-open ledger

| Row | Statement | Grade | Route |
|---|---|---|---|
| HB-CONJ-PIN — the two named tokens `Complex.conj_add`/`Complex.conj_mul` and the twins' P1 token `Complex.algebraMap_eq` | DEAD at the vintage; the content lives at `star_add`/`star_mul'` and the ℚ-linearity at `map_rat_smul`/`toRatLinearMap` | KILLED HERE (this module's receipts) | `pin-vintage/` holds the verbatim Complex/Star/Rat/Map sources for every future grep; the three landed gate twins' P1 lines have the named repair route: replace the `Complex.algebraMap_eq` chains with the `toRatLinearMap` bundle — zero `algebraMap` tokens. |
| HB-CONJ-TERM — the canonical conjugation `HodgeConjugation VQ` at every carrier | `hbConjTensorConjugation VQ` with `conjQ` the ℚ-linear `Complex.conj` | green-minus-pin → green | `TensorProduct.map conjQ LinearMap.id`, `push_smul`/`rational_fixed` by the certified tensor-induction template; consumed by V08 (the ℂ-sesquilinear read at arbitrary V) via `conjQ_apply`, `hbConjC_mul`, and the interface's own rigidity `HodgeConjugation_map_unique` (`GSTG0BArbitraryWorld.lean:329-341`, its statement names no conjugation — survives every repair). |

## The unhinged composition (law-4 compliance)

The core mechanism is the owner's own: the W3-A gate interface
(`GSTG0BArbitraryWorld`) instantiated by the owner's complexification
channel (`Complexification VQ := ℂ ⊗[ℚ] VQ`, the owner's
`GSTGeometricRealizationStage2G.lean:54-70`), the conjugation riding the
owner's certified `TensorProduct.map` idiom (the kit), and the scalar laws
FORCED by the vintage's own diamond-collapse (`subsingleton_rat_module`) —
the classical content (a ℚ-linear star) enters ONLY as arithmetic glue on
the two projections, with every classical name pin-cited.  No surjectivity,
no algebraicity, no Hodge-theory claim occurs anywhere; the interface's
scope fences (`GSTG0BArbitraryWorld.lean:99-109`) hold verbatim.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open GSTGeometricRealizationStage2G
open GSTG0BArbitraryWorld

namespace GSTHBConjTensorConjugation

/-! ## §1 The pin-verified conjugation battery (zero dead tokens) -/

/-- **THE CANONICAL CONJUGATION LITERAL.**  The bare structure-projection
spelling of `Complex.conj` — the SAME literal the `StarRing ℂ` instance's
`star` field carries (`Mathlib/Data/Complex/Basic.lean:461`,
`star z := ⟨z.re, -z.im⟩`) and the SAME literal the repaired interface factor
`Complex.mk c.re (-c.im)` spells (`GSTG0BArbitraryWorld.lean:319`).  Every
law below is `Complex.ext_iff`-components (the CI-green discipline of
`GSTProjectiveAnalyticConnectedness.lean:215-218`), ZERO dead tokens. -/
def hbConjC (z : ℂ) : ℂ := ⟨z.1, -z.2⟩

/-- **THE P-SEAM RECEIPT.**  The battery's literal, bridged to the interface's
factor spelling — alpha-equal (the anonymous projections `z.1`/`z.2` ARE the
named fields `re`/`im`, `Mathlib/Data/Complex/Basic.lean:35-39`), so the
bridge is elaboration-defeq at default transparency; this receipt makes it a
NAMED rewrite for every consumer and every repair. -/
theorem hbConjC_eq_mk (c : ℂ) : hbConjC c = Complex.mk c.re (-c.im) :=
  rfl

/-- **THE PIN-DEFEQ RECEIPT, STAR FORM.**  The battery IS the vintage's
conjugation: the `StarRing ℂ` instance's `star` field is the same structure
literal (`Mathlib/Data/Complex/Basic.lean:460-461`). -/
theorem hbConjC_eq_star (z : ℂ) : hbConjC z = Star.star z :=
  rfl

/-- **THE PIN-DEFEQ RECEIPT, RING-ENDOMORPHISM FORM.**  `hbConjC` IS
`conj` — the scoped notation's referent `starRingEnd ℂ`
(`Mathlib/Algebra/Star/Basic.lean:340-346`), through
`starRingEnd_apply` (`:351`, `rfl`).  This is the receipt that the dead
`Complex.conj` token's content is HERE. -/
theorem hbConjC_eq_starRingEnd (z : ℂ) : hbConjC z = starRingEnd ℂ z :=
  rfl

theorem hbConjC_re (z : ℂ) : (hbConjC z).1 = z.1 :=
  rfl

theorem hbConjC_im (z : ℂ) : (hbConjC z).2 = -z.2 :=
  rfl

/-- The zero law — same component discipline (`Zero ℂ` is the `ofReal 0`
literal, `Mathlib/Data/Complex/Basic.lean:119-120`, so `(0 : ℂ).im` is the
`zero_im` iota at `:130-131`; the im-component closes by `ring` on `ℝ`,
never by `rfl` — `ℝ` arithmetic is not computable). -/
theorem hbConjC_zero : hbConjC 0 = 0 := by
  rw [Complex.ext_iff]
  constructor
  · rfl
  · show -(0 : ℝ) = 0
    ring

/-- **THE ADD LAW** — the dead token `Complex.conj_add`'s content, proven in
the twin idiom: `Complex.ext_iff`-components, zero Mathlib-star surface. -/
theorem hbConjC_add (z w : ℂ) :
    hbConjC (z + w) = hbConjC z + hbConjC w := by
  rw [Complex.ext_iff]
  constructor
  · show z.1 + w.1 = z.1 + w.1
    rfl
  · show -(z.2 + w.2) = -z.2 + -w.2
    ring

/-- **THE MUL LAW** — the dead token `Complex.conj_mul`'s content, twin
idiom. -/
theorem hbConjC_mul (z w : ℂ) :
    hbConjC (z * w) = hbConjC z * hbConjC w := by
  rw [Complex.ext_iff]
  constructor
  · show z.1 * w.1 - z.2 * w.2 = z.1 * w.1 - (-z.2) * (-w.2)
    ring
  · show -(z.1 * w.2 + z.2 * w.1) = z.1 * (-w.2) + (-z.2) * w.1
    ring

theorem hbConjC_one : hbConjC (1 : ℂ) = 1 := by
  rw [Complex.ext_iff]
  constructor
  · rfl
  · show -(0 : ℝ) = 0
    ring

/-- **THE DOUBLE-CONJUGATION LAW** — the involution. -/
theorem hbConjC_conj (z : ℂ) : hbConjC (hbConjC z) = z := by
  rw [Complex.ext_iff]
  constructor
  · rfl
  · show -(-(z.2)) = z.2
    ring

theorem hbConjC_ofReal (x : ℝ) :
    hbConjC (Complex.ofReal x) = Complex.ofReal x := by
  rw [Complex.ext_iff]
  constructor
  · rfl
  · show -(0 : ℝ) = 0
    ring

/-! ### §1.1 The content certified at the LIVE pinned names -/

/-- **PIN RECEIPT: THE ADD LAW IS THE VINTAGE'S `star_add`.**  The dead
`conj_add` content equals `star_add` (`Mathlib/Algebra/Star/Basic.lean:236`,
exported `:238`, `@[simp]` `:240`; the ℂ instance field at
`Mathlib/Data/Complex/Basic.lean:464`) through the defeq bridges. -/
theorem hbConjC_add_eq_star_add (z w : ℂ) :
    hbConjC (z + w) = hbConjC z + hbConjC w := by
  rw [show hbConjC (z + w) = Star.star (z + w) from rfl,
    show hbConjC z = Star.star z from rfl,
    show hbConjC w = Star.star w from rfl,
    star_add]

/-- **PIN RECEIPT: THE MUL LAW IS THE VINTAGE'S `star_mul'`.**  The dead
`conj_mul` content equals `star_mul'` (`Mathlib/Algebra/Star/Basic.lean:167-168`,
the commutative star law; the ℂ instance's `star_mul` field at
`Mathlib/Data/Complex/Basic.lean:463` carries the anti form). -/
theorem hbConjC_mul_eq_star_mul' (z w : ℂ) :
    hbConjC (z * w) = hbConjC z * hbConjC w := by
  rw [show hbConjC (z * w) = Star.star (z * w) from rfl,
    show hbConjC z = Star.star z from rfl,
    show hbConjC w = Star.star w from rfl,
    star_mul']

/-- **PIN RECEIPT: THE INVOLUTION IS THE VINTAGE'S `star_star`.**  The
double-conjugation content equals `star_star`
(`Mathlib/Algebra/Star/Basic.lean:77-78`; the ℂ instance's `star_involutive`
field at `Mathlib/Data/Complex/Basic.lean:462`). -/
theorem hbConjC_conj_eq_star_star (z : ℂ) :
    hbConjC (hbConjC z) = z := by
  rw [show hbConjC (hbConjC z) = Star.star (Star.star z) from rfl,
    star_star]

/-! ## §2 The pin-verified ℚ-linear package (the row's `conjQ`) -/

/-- **THE ADDITIVE CARRIER.**  The conjugation as an `AddMonoidHom`, the
CI-green anonymous-construction idiom verbatim
(`GSTGeometricRealizationStage2C.lean:80-83`).  Only the zero and add laws
enter — the ℚ-scalar law is the vintage's own. -/
noncomputable def hbConjAddHom : ℂ →+ ℂ :=
  { toFun := hbConjC
    map_zero' := hbConjC_zero
    map_add' := hbConjC_add }

/-- **THE ℚ-LINEAR PACKAGE — the row's named `conjQ`.**  Bundled by the
vintage's own `AddMonoidHom.toRatLinearMap`
(`Mathlib/Algebra/Module/LinearMap/Rat.lean:23-25`), whose `map_smul'` field
is `map_rat_smul` (`Mathlib/Algebra/Module/Rat.lean:42-46`): EVERY additive
map commutes with ℚ-scalars.  THE ℚ-MODULE DIAMOND ON ℂ IS DEAD:
`subsingleton_rat_module` (`Mathlib/Algebra/Module/Rat.lean:54-56`) —
`Subsingleton (Module ℚ E)` at every `AddCommGroup E` — so the scalar law
holds at WHICHEVER instance path the elaborator resolves (the
`Complex.instModule` transfer `Mathlib/LinearAlgebra/Complex/Module.lean:97`
or the `Algebra ℚ ℂ` path).  ZERO `algebraMap` tokens, ZERO `Algebra.smul_def`,
ZERO instance gamble. -/
noncomputable def conjQ : ℂ →ₗ[ℚ] ℂ :=
  AddMonoidHom.toRatLinearMap hbConjAddHom

@[simp]
theorem conjQ_apply (z : ℂ) : conjQ z = hbConjC z :=
  rfl

/-! ## §3 The HB-CONJ tensor conjugation at every rational carrier -/

/-- **THE TENSOR CONJUGATION — the row's instantiation, the HB-CONJ term.**
`c ⊗ v ↦ c̄ ⊗ v` through the certified `TensorProduct.map` idiom
(`TensorProduct.map`, `Mathlib/LinearAlgebra/TensorProduct/Map.lean:56`;
`map_tmul` `:61-64`, `rfl`; the kernel-green template
`GSTPositiveDimensionalLiveCoreKit.lean:440-457`) with the pin-verified
`conjQ` in the first factor — the exact term the HB-CONJ ledger row names
(`GSTG0BArbitraryWorld.lean:68`): `map := TensorProduct.map (conjQ : ℂ
→ₗ[ℚ] ℂ) LinearMap.id`.  The two law fields are proven by tensor induction
(`TensorProduct.induction_on`,
`Mathlib/LinearAlgebra/TensorProduct/Defs.lean:129`), and the tmul arm
bridges the interface's factor to the battery EXPLICITLY by `hbConjC_eq_mk`
— no silent defeq at the kill line. -/
noncomputable def hbConjTensorConjugation (VQ : Type) [AddCommGroup VQ]
    [Module ℚ VQ] : HodgeConjugation VQ where
  map := TensorProduct.map (conjQ : ℂ →ₗ[ℚ] ℂ) (LinearMap.id : VQ →ₗ[ℚ] VQ)
  push_smul := by
    intro c x
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul d v =>
        show TensorProduct.map (conjQ : ℂ →ₗ[ℚ] ℂ) (LinearMap.id : VQ →ₗ[ℚ] VQ)
            (c • (d ⊗ₜ[ℚ] v)) =
          Complex.mk c.re (-c.im) •
            TensorProduct.map (conjQ : ℂ →ₗ[ℚ] ℂ) (LinearMap.id : VQ →ₗ[ℚ] VQ)
              (d ⊗ₜ[ℚ] v)
        rw [show c • (d ⊗ₜ[ℚ] v) = ((c * d) ⊗ₜ[ℚ] v) from by
              rw [TensorProduct.smul_tmul', smul_eq_mul],
          TensorProduct.map_tmul, TensorProduct.map_tmul,
          TensorProduct.smul_tmul', smul_eq_mul,
          conjQ_apply, conjQ_apply, hbConjC_mul, hbConjC_eq_mk]
    | add x y ihx ihy => rw [smul_add, map_add, map_add, smul_add, ihx, ihy]
  rational_fixed := by
    intro v
    rw [complexificationMapQ_apply, TensorProduct.map_tmul,
      conjQ_apply, hbConjC_one, LinearMap.id_apply]

/-! ## §4 The receipt battery -/

/-- **THE PURE-TENSOR RECEIPT** — the computation the interface's own
rigidity theorem (`HodgeConjugation_map_unique`,
`GSTG0BArbitraryWorld.lean:329-341`) performs, made a term. -/
theorem hbConjTensorConjugation_map_tmul {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] (c : ℂ) (v : VQ) :
    (hbConjTensorConjugation VQ).map (c ⊗ₜ[ℚ] v) =
      hbConjC c ⊗ₜ[ℚ] v := by
  show TensorProduct.map (conjQ : ℂ →ₗ[ℚ] ℂ) (LinearMap.id : VQ →ₗ[ℚ] VQ)
      (c ⊗ₜ[ℚ] v) = _
  rw [TensorProduct.map_tmul, conjQ_apply, LinearMap.id_apply]

/-- **THE TENSOR CONJUGATION IS AN INVOLUTION** — the double application is
the identity, stated without `Function.Involutive` (the landed twins'
discipline: the consumed fact is the double application). -/
theorem hbConjTensorConjugation_conj_conj {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] (z : Complexification VQ) :
    (hbConjTensorConjugation VQ).map ((hbConjTensorConjugation VQ).map z)
      = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul c v =>
      rw [hbConjTensorConjugation_map_tmul,
        hbConjTensorConjugation_map_tmul, hbConjC_conj]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

/-- **THE CONJUGATE OF THE BOTTOM IS BOTTOM** — for ANY conjugation
interface: the span of the image of the zero submodule is the span of `{0}`.
ZERO conjugation-factor content (the factor never unfolds) — repair-proof
against any interface re-spelling. -/
theorem hbConjugateSpan_bot' {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) : conjugateSpan κ ⊥ = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.2
  rintro y ⟨x, rfl⟩
  have hx0 : (x : Complexification VQ) = 0 := (Submodule.mem_bot ℂ).mp x.2
  show κ.map (x : Complexification VQ) ∈ (⊥ : Submodule ℂ (Complexification VQ))
  rw [hx0, map_zero]
  exact (Submodule.mem_bot ℂ).mpr rfl

/-- **THE CONJUGATE OF THE TOP IS TOP** — the tensor conjugation is an
involution, so its span-image of everything is everything.  The
`Submodule.ext` route: every `z` is the image of its own image. -/
theorem hbConjTensorConjugation_conjugateSpan_top {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] :
    conjugateSpan (hbConjTensorConjugation VQ) ⊤ = ⊤ := by
  apply Submodule.ext
  intro z
  constructor
  · intro _
    exact Submodule.mem_top
  · intro _
    exact Submodule.subset_span
      ⟨⟨(hbConjTensorConjugation VQ).map z, Submodule.mem_top⟩,
        hbConjTensorConjugation_conj_conj z⟩

/-- **NO ROGUE CONJUGATION** — the interface's own rigidity theorem (its
statement names no conjugation, so it survives any interface repair): any two
conjugation fields of one carrier COINCIDE.  The gate's `κ` slot can never be
instantiated by a rogue. -/
theorem hbConj_conjugation_rigid {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (κ₁ κ₂ : HodgeConjugation VQ) : κ₁.map = κ₂.map :=
  HodgeConjugation_map_unique κ₁ κ₂

/-! ## §5 The receipt fence -/

#check hbConjC
#check hbConjC_eq_mk
#check hbConjC_eq_star
#check hbConjC_eq_starRingEnd
#check hbConjC_add
#check hbConjC_mul
#check hbConjC_one
#check hbConjC_conj
#check hbConjC_ofReal
#check hbConjC_add_eq_star_add
#check hbConjC_mul_eq_star_mul'
#check hbConjC_conj_eq_star_star
#check hbConjAddHom
#check conjQ
#check conjQ_apply
#check hbConjTensorConjugation
#check hbConjTensorConjugation_map_tmul
#check hbConjTensorConjugation_conj_conj
#check hbConjugateSpan_bot'
#check hbConjTensorConjugation_conjugateSpan_top
#check hbConj_conjugation_rigid

#print axioms hbConjC
#print axioms hbConjC_eq_mk
#print axioms hbConjC_eq_star
#print axioms hbConjC_eq_starRingEnd
#print axioms hbConjC_add
#print axioms hbConjC_mul
#print axioms hbConjC_one
#print axioms hbConjC_conj
#print axioms hbConjC_ofReal
#print axioms hbConjC_add_eq_star_add
#print axioms hbConjC_mul_eq_star_mul'
#print axioms hbConjC_conj_eq_star_star
#print axioms hbConjAddHom
#print axioms conjQ
#print axioms conjQ_apply
#print axioms hbConjTensorConjugation
#print axioms hbConjTensorConjugation_map_tmul
#print axioms hbConjTensorConjugation_conj_conj
#print axioms hbConjugateSpan_bot'
#print axioms hbConjTensorConjugation_conjugateSpan_top
#print axioms hbConj_conjugation_rigid

end GSTHBConjTensorConjugation

end -- noncomputable section
