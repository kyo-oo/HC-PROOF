# LANE 6-a (relaunch, wave 6) — Law 3 module receipt

Agent: lane 6-a relaunch, "GST fold mod-3 unitality (Law 3)". Repo read-only
at `/home/z/my-project/hc-repo`, HEAD `06bc960`. Toolchain Lean
v4.33.0-rc2 + Mathlib v4.33.0-rc2, CI only (no local lake/elan/Mathlib
oolans exist in this sandbox — the module has NOT been locally compiled;
every uncertain name is flagged below with a one-line repair).

## Deliverables

1. `GSTFoldMod3Unitality.lean` — 198 lines (limit 260), single
   `import Mathlib`, namespace `GSTFoldMod3Unitality`, zero
   sorry/admit/native_decide, no new `axiom` declarations, English-only
   docstrings. No repo imports, no cone/registration dependencies, no
   push/registration performed.
2. This receipt.

## Theorems (actual signatures)

Section helper lemmas (no size index):

- `isUnit_cast_iff_ne_zero (x : ℤ) : IsUnit ((x : ZMod 3)) ↔ ((x : ZMod 3)) ≠ 0`
- `isUnit_mul_of_isUnit_zmod3 {a b : ZMod 3} (ha : IsUnit a) (hb : IsUnit b) : IsUnit (a * b)`

Over `variable (n : Type) [Fintype n] [DecidableEq n]`:

- `det_mod3 (T : Matrix n n ℤ) : (T.map (fun x => (x : ZMod 3))).det = ((T.det : ZMod 3))`
- `isUnit_map_of_isUnit_det (T : Matrix n n ℤ) (h : IsUnit ((T.det : ZMod 3))) : IsUnit (T.map (fun x => (x : ZMod 3)))`   [task item 1, forward]
- `isUnit_det_of_isUnit_map (T : Matrix n n ℤ) (h : IsUnit (T.map (fun x => (x : ZMod 3)))) : IsUnit ((T.det : ZMod 3))`  [task item 1, backward]
- `mod3_unital_iff (T : Matrix n n ℤ) : IsUnit ((T.det : ZMod 3)) ↔ IsUnit (T.map (fun x => (x : ZMod 3)))`
- `mod3_covariance (T F : Matrix n n ℤ) (hT : IsUnit ((T.det : ZMod 3))) (hF : IsUnit ((F.det : ZMod 3))) : IsUnit (((T * F).det : ZMod 3)) ∧ IsUnit (((F * T).det : ZMod 3))`  [item 2]
- `unitality_criterion (l v : ℤ) (T : Matrix n n ℤ) (hdet : T.det = -(l * v)) : IsUnit ((T.det : ZMod 3)) ↔ ¬ (3 ∣ l * v)`  [item 3; det formula as hypothesis]
- `digit_regular_transport (T F : Matrix n n ℤ) (hT : IsUnit ((T.det : ZMod 3))) (hF : IsUnit ((F.det : ZMod 3))) : IsUnit (((T * F).map (fun x => (x : ZMod 3))).det) ∧ IsUnit (((F * T).map (fun x => (x : ZMod 3))).det)`  [item 5; det-level and matrix-level spellings both present]

Fixture at `Fin 3`:

- `FROZEN_ENTRIES : Fin 3 → Fin 3 → ℤ := ![![25, 0, 0], ![0, 0, -625], ![0, 1, -14]]`
- `frozen_fold_det : (Matrix.of fun (i j : Fin 3) => FROZEN_ENTRIES i j).det = 15625`  [item 4]
- `frozen_fold_receipt : IsUnit (((Matrix.of fun (i j : Fin 3) => FROZEN_ENTRIES i j : Matrix (Fin 3) (Fin 3) ℤ)).det : ZMod 3)`  [item 4]
- `frozen_fold_not_three_dvd : ¬ (3 ∣ (25 * (-625 : ℤ)))`  [criterion applied to the frozen fold]

`#print axioms` is emitted for all 12 theorems. Expected output for each:
`[propext, Classical.choice, Quot.sound]` (the two `letI : Fact (Nat.Prime 3)`
instances are `decide`-proved, so they add nothing).

## Frozen fixture: RECOVERED

Entries `{{25, 0, 0}, {0, 0, -625}, {0, 1, -14}}`, `det = 15625 = 5 ^ 6`,
family `det = -(l * v)` at `(l, u, v) = (25, -14, -625)` (so
`u = -14` matches the char-poly term `+14x`). Sources, in the order used:

1. Wave-6 lane-6f `DISCOVERY.md` (the only full-read of this lane):
   char poly `(x - 25)(x^2 + 14x + 625)`, `det = 15625 = 5^6`, mod-3 census.
   The companion block `[[0, v], [1, u]]` is algebraically forced by
   `x^2 + 14x + 625 = x^2 - u*x - v`.
2. Confirmed by targeted grep in the repo (no file reads):
   - `research/proof-assembly/classical-determinantal-fold.wl:3`:
     `M={{25,0,0},{0,0,-625},{0,1,-14}};`
   - `research/proof-assembly/weil-seed-discriminator.wl:2`:
     `t={{25,0,0},{0,0,-625},{0,1,-14}};`
3. Cross-checked against the previous (dead) incarnation's draft module
   via grep only (never read): `frozenFold = !![25, 0, 0; 0, 0, -625; 0, 1, -14]`,
   `frozenFold_eq : frozenFold = fixtureFold 25 (-14) (-625)`, family
   `fixtureFold l u v = !![l, 0, 0; 0, 0, v; 0, 1, u]` with
   `det = -(l * v)` (draft lines 313-356).

## Two-method numeric check (REQUIRED for the fixture; PASSED)

`/home/z/.venv/bin/python` with sympy 1.14.0 and cypari2 (PARI/GP 2.17.2):

| quantity | sympy | PARI/GP | agree |
|---|---|---|---|
| `det [[25,0,0],[0,0,-625],[0,1,-14]]` | 15625 | 15625 | yes, `= 15625 = 5^6` |
| `15625 mod 3` | 1 | 1 | yes, unit in F_3 |
| `-(25 * (-625))` | 15625 | — | matches fixture det formula |
| char poly | `x^3 - 11x^2 + 275x - 15625` | `x^3 - 11x^2 + 275x - 15625` | = `(x-25)(x^2+14x+625)` |
| `3 ∣ 25 * (-625)` | False | False | criterion RHS holds |

## Mathlib API names: verified vs asserted

### Verified by repo grep (CI-green repo files at HEAD 06bc960)

- `ZMod.intCast_zmod_eq_zero_iff_dvd` — `GSTCardinalTernaryCapacity.lean:119`,
  used as `(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hzero` with
  `hzero : ((a i - e i : ℤ) : ZMod 3) = 0`; the `.mp` destructures to an
  integer-dvd witness (`∃ q : ℤ, _ = 3 * q`), so the iff is
  `(a : ZMod n) = 0 ↔ (n : ℤ) ∣ a`. Exactly the shape needed by
  `unitality_criterion`.
- `Matrix.det_mul` — `GSTClassicalHodgeGeometricKrylovMomentDeterminant.lean:220`.
- `isUnit_iff_ne_zero` — `GSTClassicalHodgeGeometricKrylovMomentDeterminant.lean:127`,
  `GSTClassicalHodgeGeometricMatrixRankLanding.lean:273`.
- `Int.castRingHom` — `GSTCardinalMixedRadixCapacity.lean:127,137` (same lines
  also corroborate `RingHom.mapMatrix`, not used here).
- `Matrix.det_fin_three` — `GSTTargetWordRecovery.lean:78`
  (`Matrix.det_fin_two` at `GSTMathboxCMNumberBridge.lean:119`).
- `not_congr` — `waves/GSTWaveCohomologyV2.lean:55`,
  `GSTFourPowerHappyProvider.lean:243`, and ~8 more sites.
- `isUnit_one` — `research/pin/mathlib-51e6992/RingTheory_Ideal_Prime.lean:57`
  (pinned Mathlib source tree shipped in the repo).
- Backup-only (verified, NOT used in the delivered proofs, kept for the
  repair loop): `isUnit_iff_exists_inv` — `GSTQuadricSmoothness.lean:1155`,
  `GSTFiniteLineSmoothness.lean:930`; `Matrix.mul_nonsing_inv` —
  `GSTActualXHodgeResidualProjection.lean:2496`;
  `Matrix.det_transpose`, `Matrix.det_diagonal` —
  `GSTClassicalHodgeGeometricKrylovMomentDeterminant.lean:220`.

### Asserted from knowledge (risk-ranked, exact repair hints)

1. `RingHom.map_det` — used ONCE as the bare-term proof of `det_mod3`:
   `(Int.castRingHom (ZMod 3)).map_det T`, assumed type
   `(T.map ⇑f).det = ⇑f T.det` (map-first direction), matching the previous
   incarnation's draft (line 92, identical usage). Confidence ~80%.
   Repair if red: if the statement is `f M.det = (M.map f).det`, append
   `.symm`; if the name differs, port via `Matrix.det_apply` +
   `map_sum/map_prod` (about 10 lines) — `det_mod3` is isolated so the blast
   radius is one line.
2. `Matrix.isUnit_iff_isUnit_det` — used twice (forward at
   `isUnit_map_of_isUnit_det`, backward at `isUnit_det_of_isUnit_map`);
   commander-suggested name; Mathlib `Matrix/NonsingularInverse.lean`.
   Confidence ~85-88%. Repair: replace both usages with the constructive
   route via `isUnit_iff_exists_inv.mpr ⟨M⁻¹, Matrix.mul_nonsing_inv M hdet,
   Matrix.nonsing_inv_mul M hdet⟩` (all three names verified/backup-verified
   except `Matrix.nonsing_inv_mul`, the standard partner of the verified
   `mul_nonsing_inv`).
3. `neg_eq_zero` — used once in `unitality_criterion` (`rw [neg_eq_zero]`).
   Confidence ~85%. Repair: `IsUnit.neg` ping-pong (old draft lines 331-338)
   or `neg_ne_zero`, both one-word substitutions.
4. `mul_ne_zero` — core Mathlib (`NoZeroDivisors`). Confidence ~98%.
5. `Int.cast_ofNat` / `Int.cast_neg` / `Int.cast_mul` — only reached through
   the `push_cast` tactic's simp set (tactic itself certain; the old draft's
   identical `push_cast` endgame corroborates the specific rewrites).
6. `ZMod 3` field structure via `letI : Fact (Nat.Prime 3) := ⟨by decide⟩`
   — standard pattern; works whether or not Mathlib already registers the
   `Fact` globally (a local duplicate instance is harmless here because the
   statements never mention `Field (ZMod 3)`).
7. `!![...]` / `![...]` matrix literals and the eta/`Matrix.of` definitional
   bridge in `frozen_fold_det` — confidence ~90%, but INSURED: that theorem
   is double-routed as `first | (show + det_fin_three + norm_num) | decide`,
   so CI passes if either route works (kernel `decide` was the previous
   draft's sole route for the identical claim).

## Proof-insurance notes for the commander

- `frozen_fold_det`: two independent routes (explicit `Matrix.det_fin_three`
  expansion via `norm_num`; kernel `decide`). CI needs only one.
- `frozen_fold_receipt`: endgame copied tactic-for-tactic from the previous
  draft's `frozenFold_mod3_unital` (`15625 = 3 * 5208 + 1`, `(3 : ZMod 3) = 0`
  by `decide`, `zero_mul`, `zero_add`, `isUnit_one`).
- `mod3_covariance` / `digit_regular_transport`: only `Matrix.det_mul`,
  `push_cast`, and the field-helper `isUnit_mul_of_isUnit_zmod3`
  (verified names) beyond `det_mod3`.
- Apropos connection (not imported, docstring-referenced only):
  `GSTMod3RegularSeed.lean`'s header states "digit regularity is
  `GL_n(F_3)`-covariant under mod-3-unital folds" (lane B8, Law 1 seed);
  `digit_regular_transport` is that covariance's Law 3 matrix statement,
  and `frozen_fold_not_three_dvd` instantiates `unitality_criterion`.

## Scope discipline vs the dead incarnation

The previous draft (413 lines) violated the new constraints: it imported
`GSTMod3RegularSeed` (repo import — now forbidden), exceeded the 260-line
limit, and expanded into orbit/iterate machinery (`foldAddressIterate`,
`shiftedOrbitFrame`, `hodgeOrbit`, cyclic-transport sections) beyond Law 3.
The relaunch keeps only the Law 3 content (items 1-5 of the brief), pure
Mathlib import, 198 lines. The old draft was never read in full; only
targeted greps extracted its skeleton, the frozen-fold entries, and two
proof scripts (det-commutation term; receipt endgame).

## Reading budget (cap 4 files)

- Full reads: 1 of 4 — `campaign/wave6/lane-6f/DISCOVERY.md` (the Read tool
  persisted it to a temp file due to size; only the 2 KB preview was
  consumed). Not needed: the `.wl` files (single-line fixture greps
  sufficed), `B8_breakthrough_lane.md` (fixture already recovered and
  cross-confirmed twice), `GSTMod3RegularSeed.lean` (declaration-skeleton
  grep only).
- Everything else was targeted grep (repo Lean name verification, .wl fixture
  lines, old-draft fragments), as permitted by the brief.

## Next actions for the commander

1. CI the module (only file: `campaign/wave6/lane-6a/GSTFoldMod3Unitality.lean`;
   it can be registered as-is since it has no imports beyond Mathlib).
2. If red, repair in this order (highest-risk first): `RingHom.map_det`
   (one line), `Matrix.isUnit_iff_isUnit_det` (two sites, constructive
   fallback ready), `neg_eq_zero` (one word). All other names are
   repo-verified.
3. Optionally wire `digit_regular_transport` into the cone consumer
   (`GSTMod3RegularSeed`-side frame-regularity) in a registration wave —
   deliberately NOT done by this lane (no repo writes).
