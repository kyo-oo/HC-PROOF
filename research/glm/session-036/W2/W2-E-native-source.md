# W2-E — `GSTOwnerNativeSourceConstruction.lean`: native source construction and its `hZ`

Repo: `repos/HC-PROOF` @ `d3b2308571471bdc95d08dff7ae2b28d4a712d00` (branch `glm53/universal-gst-word`).
File: `GSTOwnerNativeSourceConstruction.lean`, 116 lines, read in full. Owner Lean is the source;
everything of mine is labelled GLM-PROPOSED. Companion Lean: `glm/lean/GLMPairE.lean` (unchecked).

## 0. Answer

The file does not construct a native seed cycle at any (V, p), let alone an arbitrary one. It
contains no `V`, no weight, no `codimensionCycles`, no `cycleClass`, no Hodge subspace and no
correspondence word (0 occurrences of each: `codimensionCycles`, `cycleClass`, `AlgebraicCycle`,
`V.X`, `SmoothProjectiveComplexScheme`, `rationalHodgeSubspace`, `RealizedCorrespondence`).
Its "native source columns" are a field `Z : Fin c → A` of a supplied structure over an abstract
ℚ-module `A` (:64), and `hZ` (:95) is a hypothesis of its only theorem, passed on verbatim to the
owner's algebraic engine (:97-98). The conclusion is `Function.Surjective D.cl` (:96) — surjectivity
of an abstract finite read, not a statement about a cycle class.

Downstream, `hZ` is re-derived for constructed columns (`GSTNativeColumnConstruction.lean:150-154`
and three sibling arms), but every constructor lands in an abstract `A` (or in `Fin c → ℚ`) from a
supplied transport or gate; no importer instantiates `A` with `codimensionCycles V.X p`.

## 1. Top-level declarations

Imports `GSTOwnerBottSupportLanding`, `Mathlib.Data.ZMod.Basic` (:1-2); `universe u v` (:45);
`namespace GSTOwnerNativeSource` (:48-116). Three declarations:

| line | declaration | signature |
|---|---|---|
| 55-78 | `structure OwnerSourceDatum (A : Type u) (H : Type v) [AddCommGroup A] [Module ℚ A] [AddCommGroup H] (c : ℕ)` | fields below |
| 86-98 | `theorem owner_native_source_landing` | quoted below |
| 109-111 | `def OwnerExactnessGap` | quoted in §2 |

Fields of `OwnerSourceDatum` (:60-78):
```lean
  cl : A →ₗ[ℚ] (Fin c → ℚ)            -- :60
  P : H →+ (Fin c → ℤ)                -- :62
  Z : Fin c → A                       -- :64   "native source columns"
  x : Fin c → H                       -- :66   b : Fin c → H (:68)   e : Fin c → H (:70)
  t : Fin c → ℕ                       -- :72   ν : Fin c → ℕ (:74)
  d : ℤ                               -- :76
  R : Matrix (Fin c) (Fin c) ℤ        -- :78
```

The only declaration carrying `hZ`, and the only theorem (:86-98, proof included):
```lean
theorem owner_native_source_landing
    {A : Type u} {H : Type v} [AddCommGroup A] [Module ℚ A] [AddCommGroup H]
    (ell c v : ℕ) [Fact ell.Prime] (D : OwnerSourceDatum A H c)
    (hbudget : ∀ j, D.t j + v < D.ν j)
    (hd : (D.d : ZMod ell) ≠ 0)
    (hdiag : ∀ i, (D.R i i : ZMod ell) = 1)
    (htri : ∀ i j, j < i → (D.R i j : ZMod ell) = 0)
    (hcarry : ∀ j, D.b j = ((ell : ℤ) ^ D.t j) • D.x j + ((ell : ℤ) ^ D.ν j) • D.e j)
    (hproj : ∀ i j, D.P (D.x j) i = (ell : ℤ) ^ v * D.d * D.R i j)
    (hZ : ∀ i j, D.cl (D.Z j) i = (D.P (D.b j) i : ℚ)) :
    Function.Surjective D.cl :=
  GSTOwnerBottSupportLanding.source_of_projected_support_batch ell c v
    D.cl D.P D.Z D.x D.b D.e D.t D.ν hbudget D.d hd D.R hdiag htri hcarry hproj hZ
```
Declarations producing a `codimensionCycles V.X p` element: **none**. There is no constructed cycle
to quote. The nearest object is the field `Z` and the law `hZ`; the nearest *constructor* in the
corpus is downstream and abstract (`GSTNativeColumnConstruction.lean:92-94`):
```lean
def nativeColumn {A : Type u} {H : Type v} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup H] {c ell : ℕ} (T : NativeColumnTransport A H c ell) (j : Fin c) : A :=
  T.ρ (T.b j)
```
where `ρ : H →+ A` (:80), `htx`, `hte` (:85, :87) are supplied fields of `NativeColumnTransport`.
`:113-114` are `#print axioms owner_native_source_landing` / `#print axioms OwnerExactnessGap`.

## 2. Hypothesis inventory

| name | file:line | position | class |
|---|---|---|---|
| `Z : Fin c → A` | :64 | structure field | SUPPLIED-NO-CONSTRUCTOR (here) |
| `hZ` | :95 binder, :98 argument | theorem hypothesis | SUPPLIED-NO-CONSTRUCTOR |
| `hbudget` | :89 | theorem hypothesis | SUPPLIED-NO-CONSTRUCTOR (owner input, `GSTOwnerBottSupportLanding.lean:147`) |
| `hd` | :90 | theorem hypothesis | SUPPLIED-NO-CONSTRUCTOR (:148) |
| `hdiag`, `htri` | :91, :92 | theorem hypothesis | SUPPLIED-NO-CONSTRUCTOR (:150-151) |
| `hcarry` | :93 | theorem hypothesis | SUPPLIED-NO-CONSTRUCTOR (:152) |
| `hproj` | :94 | theorem hypothesis | SUPPLIED-NO-CONSTRUCTOR (:153) |
| `OwnerExactnessGap` | :109-111 | unproved `def` (not consumed in this file) | TARGET-IN-DISGUISE (conclusion form) |

**`hZ`.** `git grep -n "hZ" -- GSTOwnerNativeSourceConstruction.lean` returns exactly two lines,
:95 (binder) and :98 (argument) — hypothesis positions only. Repo-wide, `hZ` is a binder in the
upstream engine (`GSTOwnerBottSupportLanding.lean:154`, `:180`), a rewrite (`:159`) and an argument
(`:185`); in the importers it appears as a proof-local `have hZ :` built from a constructed-column
theorem (`GSTNativeColumnConstruction.lean:150`, `GSTHZColumnsDivision.lean:314`,
`GSTDFoldBirthColumnFactory.lean:388`), or as an unrelated binder (`GSTDFoldBirthColumnFactory.lean:573,588`;
`rintro ⟨Z, hZ⟩` at `GSTHZColumnsDivision.lean:229,610` is a range membership). No declaration
concludes `hZ`; the matching law as a conclusion is `owner_native_columns`
(`GSTNativeColumnConstruction.lean:101-104`) and its siblings `owner_native_columns_of_division`
(`GSTHZColumnsDivision.lean:284`), `hz_graph_exotic_column_read` (`GSTHZColumnsGraphExotic.lean:471`),
`hz_saturated_residual_column_read` (`GSTHZColumnsSaturatedBirth.lean:292`),
`factory_columns_match` (`GSTDFoldBirthColumnFactory.lean:217`). Each of those is a theorem about
elements of an abstract `A` or of `Fin c → ℚ`, obtained from supplied data (§6).

**`OwnerExactnessGap` (:109-111):**
```lean
def OwnerExactnessGap {A B T : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup T] (ownerRead : A →+ B) (ownerCharge : B →+ T) : Prop :=
  ∀ b : B, ownerCharge b = 0 → ∃ a : A, ownerRead a = b
```
Instantiate `A := codimensionCycles V.X p`, `ownerRead := H.cycleClass p` and any
`ownerCharge : RationalSingularCohomology H.analytification (2 * p) →+ T` with kernel
`rationalHodgeSubspace (H.hodgeBigrading p)`. It then unfolds to
`∀ b, b ∈ rationalHodgeSubspace (H.hodgeBigrading p) → ∃ Z : codimensionCycles V.X p, H.cycleClass p Z = b`,
which is the weight-`p` part of `EveryHodgeClassIsRationalAlgebraic H`
(`GSTClassicalHodgeExactClayStatement.lean:49-54`) and the explicit witness form of
`BigradedBettiHodgeStatement V H` (`bigradedBettiHodgeStatement_iff_explicit_witness`,
`GSTGeometricRealizationStage2G.lean:163-175`). That is the per-weight CONCLUSION the target
delivers, by `RealizedCorrespondenceKrylovCertificate.exists_cycle`
(`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:140-146`). The target at (V, p) is
`∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic`
(`GSTHodgeSingleHypothesisOrbitCore.lean:29-34`, under `GSTHypothesis data := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)`,
`GSTHodgeProofSpine.lean:15-16`). So `OwnerExactnessGap` is weaker than the target's certificate
(no word, no spanning) and equal to what the certificate proves; it is carried as a field `hexact :
∀ y : Fin c → ℚ, delta y = 0 → ∃ a : A, cl a = y` by two importers
(`GSTHZColumnsGraphExotic.lean:361`, `GSTHZColumnsSaturatedBirth.lean:190`), where it is the
landing theorem's own conclusion `Function.Surjective D.cl` restricted to `ker delta`.

## 3. Target dependence

* Arguments whose type mentions `V`, its cohomology or the weight: **none**. The file's variables
  are `A H : Type`, `ell c v : ℕ`, `d : ℤ`, indices `i j : Fin c`. Nothing is quantified over
  `SmoothProjectiveComplexScheme` or `Nat`-weights.
* Seed type: `D.Z j : A`. After the (nowhere performed) instantiation
  `A := codimensionCycles V.X p` it is a genuine Mathlib algebraic cycle with rational
  coefficients — `codimensionCycles X p : Submodule ℚ (AlgebraicCycle X ℚ)` with carrier
  `{Z | Z.support ⊆ {x : X | Order.coheight x = p}}` (`GSTGeometricRealizationStage2D.lean:42-45`),
  `AlgebraicCycle X R := Function.locallyFinsupp X R` (Mathlib `AlgebraicCycle/Basic.lean:44`) — not
  an infinite formal sum. In the corpus the only instantiations are `A := Fin c → ℚ`
  (`GSTHZColumnsDivision.lean:544`) and abstract `A` (`GSTHZColumnsGraphExotic.lean:336`,
  `GSTHZColumnsSaturatedBirth.lean:168`, `GSTNativeColumnConstruction.lean:77`).
* Word: the file has none. The target's word is `C.word : RealizedCorrespondenceWord V H p`
  (`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:55`), chosen per (V, p) before the Hodge
  targets are quantified (`exists_cycle : ∀ alpha, alpha ∈ U → ∃ Z, H.cycleClass p Z = alpha`).
  Whether that word is independent of the Hodge classes of the fibre is not addressed by this file.
* The target's seed field carries only membership: `seed_hodge : H.cycleClass p seedCycle ∈
  rationalHodgeSubspace (H.hodgeBigrading p)` (`:60-62`); no nonvanishing is required.

## 4. Import status

* Inventory row (`research/proof-assembly/module-inventory.md:1366`):
  `| [GSTOwnerNativeSourceConstruction](../../GSTOwnerNativeSourceConstruction.lean) | research/archive | — | 1 | 1 |`.
  Role `research/archive`, historical lanes `—`, 1 local import, registered once as a lake root
  (`lakefile.toml:2223`, in `GSTOwnerMatchingWaveBirthLib`, `:2221-2223`).
* Lane root importing it: **none**. No `LANES` entry (`scripts/gst-proof/import-map.py:11-90`) lies
  in its reverse import cone (6 modules: `GSTNativeColumnConstruction`, `GSTDFoldBirthColumnFactory`,
  `GSTHZColumnsDivision`, `GSTHZColumnsGraphExotic`, `GSTHZColumnsSaturatedBirth`,
  `GSTSupplyLedgerCensus`; all `research/archive`, `—`). The nearest lane root is the upstream
  `GSTOwnerBottSupportLanding` ("owner Bott support landing", diagnostic) which this file imports.
* `git grep -n "import GSTOwnerNativeSourceConstruction"`:
  `GSTHZColumnsDivision.lean:4`, `GSTHZColumnsGraphExotic.lean:4`, `GSTHZColumnsSaturatedBirth.lean:4`,
  `GSTNativeColumnConstruction.lean:1`, `GSTSupplyLedgerCensus.lean:19`.
  (`GSTDFoldBirthColumnFactory.lean` reaches it through `GSTNativeColumnConstruction`.)
* The file's own import cone (72 modules) already contains `GSTGeometricRealizationStage2D`
  (`codimensionCycles`), `GSTGeometricRealizationStage2G` (`HodgeBigradedBettiData`,
  `rationalHodgeSubspace`) and `GSTProjectiveOverC` (`SmoothProjectiveComplexScheme`); the file uses
  none of them.

## 5. GLM-PROPOSED: the smallest lemma (GLMPairE.lean, unchecked)

`U` is `rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p)`. The `∈ U`
conjunct is free for every genuine cycle (`canonical_algebraic_is_hodge`,
`GSTCanonicalGenuineFamily.lean:321-328`); the content is `≠ 0`. With the datum's `A` instantiated by
the native cycle module, two hypotheses turn the owner's column into a native seed — and neither is in
the datum, in `hZ`, or in `NativeColumnTransport`:

```lean
theorem native_seed_of_factored_read (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    {Hs : Type} [AddCommGroup Hs] {c : ℕ}
    (D : GSTOwnerNativeSource.OwnerSourceDatum (codimensionCycles V.X p) Hs c)
    (hfac : ∃ ev : RationalSingularCohomology (inp.analytification V) (2 * p) →ₗ[ℚ] (Fin c → ℚ),
        D.cl = ev.comp ((canonicalGenuineFamilyOf inp V).cycleClass p))
    (j i : Fin c) (hne : D.P (D.b j) i ≠ 0)
    (hZ : ∀ i j, D.cl (D.Z j) i = (D.P (D.b j) i : ℚ)) :
    NativeSeedAt inp V p
```
where `NativeSeedAt inp V p := ∃ Z : codimensionCycles V.X p, cycleClass p Z ∈ U ∧ cycleClass p Z ≠ 0`.
`hfac` says the abstract read is a linear read of the GENUINE cycle class; without it a nonzero
receipt (`hZ` + `hne`) is a read-level fact and proves nothing about the class. The every-weight
form with the requested quantifier structure is `NativeSeedEveryWeight := ∀ V p, NativeSeedAt inp V p`
(GLMPairE.lean); `fiber_nontrivial_of_nativeSeedAt` proves it forces
`Nontrivial (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)` for every (V, p), so it
fails at every weight with trivial Hodge fibre. `NativeSeedLaw` is therefore stated guarded by
that nontriviality, with `NativeSeedLawInputs` (`∀ V p, Nontrivial fibre → ∃ Hs c D, factorization ∧
nonzero receipt ∧ matching law`) as the hypotheses it needs, and `nativeSeedLaw_of_inputs` proves
the implication. Nothing in the corpus produces those inputs at an arbitrary (V, p).

Relation to the target (GLMPairE.lean, §3): `GSTHypothesis_unfold` is the definitional unfolding
`∀ V p, ∃ C : RealizedCorrespondenceKrylovCertificate V (canonicalGenuineFamilyOf inp V) p, C.IsKrylovCyclic`;
`orbit_law_at_weight_iff_certificate_at_some_seed` restates it per weight as "a seed `Z`, a
certificate `C` with `C.seedCycle = Z`, `C.IsKrylovCyclic`"; `seed_class_ne_zero_of_cyclic` proves the
target's seed has nonzero class whenever the fibre is nontrivial; `nativeSeedAt_of_orbit_law`
derives `NativeSeedAt` from the target. The converse is not proved and is not expected: a seed
supplies neither `word` nor `IsKrylovCyclic`.

## 6. Supplied under another name (in this file)

| file:line | name | what is supplied |
|---|---|---|
| `:64` | `Z : Fin c → A` | the wanted native source columns (the would-be seeds), as a datum field |
| `:95` | `hZ` | the matching of the wanted columns to the receipts `P (b j)` of the landed support |
| `:94` | `hproj` | the integral receipts of the carriers, `P (x j) i = ℓ^v * d * R i j` |
| `:93` | `hcarry` | the decomposition of the landed support `b j` into carriers `x j`, `e j` |
| `:109-111` | `OwnerExactnessGap` | existence of a source over every charge-free class (the per-weight Hodge conclusion, §2) |
| `:96` | `Function.Surjective D.cl` | the only separation the file states: surjectivity of an abstract finite read |

Downstream inputs of the same kind (for orientation): `ρ`, `htx`, `hte`
(`GSTNativeColumnConstruction.lean:80,85,87`); `gate`, `α`, `hread`, `hsq`
(`GSTHZColumnsDivision.lean:546-554`); `hEnil`, `hzero`, `hexact`, `hsatellite`, `hcarryE`
(`GSTHZColumnsGraphExotic.lean:347-378`); `res`, `hzero`, `hexact`, `hbirth`, `hdepth`
(`GSTHZColumnsSaturatedBirth.lean:175-205`). `GSTSupplyLedgerCensus.lean:54` records the claim that
"the division arm DISCHARGES it with minted columns as `Z`"; the minted columns are
`divisionColumn D j := fun i => if h : D.gate i ≠ 0 then (D.P (D.b j) i : ℚ) / D.gate i else 0`
(`GSTHZColumnsDivision.lean:568-570`) — vectors in `Fin c → ℚ`, not cycles on any `V.X`.
