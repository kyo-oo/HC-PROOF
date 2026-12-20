# SEGMENT-RECEIPT — R8-R04a (head cluster of GSTQuadricPointsGateDischarge)

FILE OWNED/EDITED: `/home/z/my-project/hc-repo/GSTQuadricPointsGateDischarge.lean` (in place; no git, no lake).
SEGMENT: error file `strike-drops/CI-0e53bfd-VERDICT/GSTQuadricPointsGateDischarge.errors.txt` LINES 1–150 ONLY —
the six head roots `:115`, `:116`, `:145`, `:126`, `:154`, `:156`. Nothing past the boundary was touched.

## Fixes (all statements FROZEN — signatures byte-identical; only headers/bodies/docstrings respelled)

1. **:115 `Unknown constant Ideal.eq_bot_iff.mpr`** (+ :116 cascade "no goals") — the name does not exist in the
   pin vintage. Respelled the `complexBase_subsingleton` proof onto the division-ring receipt:
   `rcases Ideal.eq_bot_or_top z.asIdeal with h | h` + `absurd h z.isPrime.ne_top`.
   * Pins: `Ideal.eq_bot_or_top` — pin `research/pin/mathlib-51e6992/RingTheory_Ideal_Lattice.lean:107`
     (`variable [DivisionSemiring K] (I : Ideal K)`; exact fit for ℂ); `z.isPrime.ne_top` — `Ideal.IsPrime.ne_top`;
     green twin `complexBaseSubsingleton` `GSTProjectivePointsGate.lean:1241-1248` (twin module CI-green in run 323);
     same-route use already green inside this file at `GSTQuadricPointsGateDischarge.lean:543` (old numbering).
   * Dead names removed: `Ideal.eq_bot_iff`, `by_contra hr0`, `inv_mul_cancel₀`, `Ideal.eq_top_iff_one`.
2. **:126 `Unknown constant PrimeSpectrum.nonempty`** — no such constant in pin/corpus. Respelled
   `complexBasePoint` as the direct constructor `(⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum (CommRingCat.of ℂ))`
   (`complexBase := Spec (.of ℂ)` is an abbrev, `GSTProjectiveOverC.lean:37`, so the ascription lands).
   * Pins: `Ideal.bot_prime` — pin `RingTheory_Ideal_Prime.lean:96`
     (`[Nontrivial α] [NoZeroDivisors α]`); green twin `GSTProjectivePointsGate.lean:1254-1255`.
3. **:145 parse error "unexpected token 'open'; expected 'lemma'"** — malformed declaration header: the docstring
   preceded `open Classical in`. The `open … in` modifier must come FIRST; docstring-after-`open` is the pattern
   that already parsed clean at old :159 (and twin :1271). Header reordered accordingly. `open Classical in`
   kept (template discipline; no `split`).
4. **:154/:156 application type mismatches** — root cause: `have hk₀ := Nat.find hP` made `hk₀` opaque, breaking
   both `⟨hk₀, hk₀'⟩ : Fin n` and `Nat.find_min hP hlt …` (needs `↑j < Nat.find hP`). Body replaced with the
   green twin `exists_fin_min` proof verbatim: `⟨Nat.find hP, hk₀'⟩` witness, `hnot` at `Nat.find hP`, plus the
   twin's `hco`/`rw [Fin.le_def, hco]`/`omega` close (the old one-line `Fin.le_def.mpr (by omega)` tail was
   also not twin-attested).
   * Pins: `Nat.find_spec` — twin `GSTProjectivePointsGate.lean:1263`; `Nat.find_min` (toolchain
     lean4:v4.33.0-rc2 signature `hlt : m < Nat.find h`, result `False`) — twin `GSTProjectivePointsGate.lean:1265-1266`;
     `Fin.le_def` — twin `:1268`. Statement identical word-for-word to twin `:1258-1259`.

## Evidence discipline

- `GSTProjectivePointsGate.lean` is NOT among the 19 failing modules of run 323 (`ERRORS-SUMMARY.txt`) — its §0
  is the same-carrier green twin of this head cluster; all three proof bodies are its verbatim/respelled attested text.
- Zero banned tokens introduced (no `sorry`/`admit`/`native_decide`/new axioms); no other file touched.
- Downstream consumers unchanged: names `complexBase_subsingleton`, `complexBasePoint`, `exists_fin_min`,
  `finMin`, `finMin_spec`, `finMin_unique` all kept (used at e.g. old :541-545, :774-784, :868-893, :1131-1196).
- Left for other segments (outside boundary): :189/:190, :232, :499, :810, :873, :896/:897, :1044, :1090+;
  stale prose mentions of `PrimeSpectrum.nonempty`/`Ideal.eq_bot_iff` in the module footer docs (old :1327-1328)
  are harmless prose — no kernel impact, not my segment.

## Line shifts

Head section grew by 4 lines net (old 111–157 → new 114–161). Old error line numbers below :161 shift by +4/+5;
re-run CI will re-key them.
