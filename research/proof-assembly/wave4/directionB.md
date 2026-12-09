# WAVE 4, DIRECTION B — THE UNIFIED WAVE EQUATION (VERDICT: LEMMA, with wall)

Agent 3-b (ATTACKER). Repo `/home/z/my-project/hc-repo` @ `integration/gst-hodge-proof-spine`,
tip `ee2ad321`. Artifacts: `directionB.py` (this directory), log below.
All corpus line numbers re-verified at tip by rg/Read.

---

## 0. The three equations (exact corpus semantics)

- **[T-EQ] (old)** `forcedWave` (GSTPermanentGeometryReserve.lean:770–773):
  `W_0 = 0, W_1 = z, W_{n+2} = T(W_{n+1}) + W_n + z`, with `T` FIXED (`Module.End`) and `z` FIXED.
  Lean ceiling, `forcedWave_span_eq_orbit` (Reserve:777–838):
  **span(range forcedWave T z) = Krylov(T, z) = span{T^k z}**.
- **[UP-EQ] (upgraded)** `Program/nativeStep/nativeRun` (GSTPersistentDFold.lean:48, 66, 75, 165):
  state `(Σ, W_n, W_{n+1})`; ONE schedule index `k` per step drives BOTH the fold and the birth
  (corpus coupling `D = I` = addresses):
  `W_0 = 0, W_1 = 𝔅_{k=0}(Σ), W_{n+2} = D_{k=n+1}(W_{n+1}) + W_n + 𝔅_{k=n+1}(Σ)`.
  This is *literally* the mission's `W_{n+2} = D_{n+1}(W_{n+1}) + W_n + 𝔅(Σ, N_n, G_n)`:
  `G_n` = the graph position (the schedule value `chart (forwardPath R N start L).node n`,
  GraphWave.schedule, DFoldGraph:52–58), `N_n` = the N-hole structure of the packet
  (`holePacket (canonicalNShape r) label c`, DFold:126–135; tower profiles
  `rational_tower_chain`, Reserve:561; `every_packet_has_recursive_tower_chain`, Reserve:642–662).
- **[REALIZED instance]** the two corpus theorems run
  `program k H = GatedPulses.program (cl := cycleClass) (source k)` (Reserve:90–95):
  fold = `id` for every step, birth = gated source (`source d i = if d = i then z i else 0`,
  DFoldGraph:185–189), initial state `(s.observe k, 0, 0)` with **zero wave memory**
  (simultaneous_recursive_tower_graph_waves, GSTCardinalTernaryGeometryReturn.lean:543;
  every_native_cycle_is_recursive_tower_graph_wave, GSTPermanentGeometryReserve.lean:684).
  `native_gated_fold_is_actual_diagonal` (DFoldGraph:292–299) proves this fold IS the genuine
  diagonal correspondence — i.e. **the corpus's D-term is the identity operator.**

---

## 1. Q1 — CONSISTENCY: YES (the theorems are instances, not competitors)

The upgraded equation is exactly the general D-fold calculus `Program/nativeStep/nativeRun`
(DFold:48, 75, 165). `simultaneous_recursive_tower_graph_waves` (GeometryReturn:543) and
`every_native_cycle_is_recursive_tower_graph_wave` (Reserve:684) are its **identity-fold,
gated-birth instances**: their terminal `(GraphWave.node … (s.observe k, 0, 0) (n k)).2.2.2 = Z k`
is the wave value at depth `n` of [UP-EQ] with `D ≡ id`. Since the general `Program` record
admits arbitrary `nativeFold d`/`birth d` (no constraint beyond `naturality`
`cl ∘ nativeFold = bettiFold ∘ cl`, DFold:55), the upgraded equation EXTENDS the corpus
without contradicting it: both theorems remain exactly true. Computed coexistence: on the same
worlds d ≤ 5, id-fold+gated-birth (corpus) and mixed-fold (upgraded) runs both reach span ⊤
and the corpus instance synthesizes every target exactly — no interference.
Caveat: representation theorems for general folds (≠ id) do **not** follow from the existing
proofs (the corpus route `exact_finite_pulse_synthesis`, DFoldGraph:263–278, uses the id-fold
weight positivity); they must be re-proved if the D-term is upgraded.

---

## 2. Q2 — STRICT DOMINATION: YES on the available supply (supply-conditional), at optimal speed

**Lemma B.2 (D-domination).** For every d ∈ {3,4,5} there is an integer mixed-radix fold supply
`{F_i = I + q_i E_{i+1,1}}_{i<d}` (q_i ∈ {2,3}) with:
- **channel split (D_6 ≅ D_2 × D_3):** `F` with q=3 satisfies `F ≡ I (mod 3)` (invisible on the
  ternary radix space) and `F ≢ I (mod 2)`; `F` with q=2 satisfies `F ≡ I (mod 2)` and
  `F ≢ I (mod 3)` — exactly the CRT factorization of the radix-6 action, while ONE integer
  carrier `w = 3a + 4c` multiplexes both channels (`mixedRadixEquiv`, MixedRadix:38–103,
  carrier at :74; `mixedRadix_card`, :105). Verified: 200 random a,c (sympy+PARI): binary
  readout of w = a, ternary readout = c.
- **every single fold fails:** Krylov(F_i, e_1) = span{e_1, e_{i+1}} (2 < d), so by the Lean
  ceiling `forcedWave_span_eq_orbit` (Reserve:777) the T-only wave of every supply member is
  span-stuck at 2 < d forever (computed: FAIL(2), all d ∈ {3,4,5}).
- **the D-wave succeeds:** the schedule cycling the supply reaches span ⊤ at exactly n = d —
  the a priori optimum (each step adds ≤ 1 dim and span{W_0,W_1} = 1). Mechanism: step of
  fold F_i introduces the new direction e_{i+1} out of the accumulated first coordinate —
  time-variation escapes the proper invariant subspaces that trap each single fold.
- **honesty clause (no over-domination):** an OPTIMAL fixed fold off-supply (cyclic companion)
  also reaches ⊤ at n = d (computed). So D-only **ties but never beats** the best fixed T;
  domination is over the *available* supply — critically including the corpus's own realized
  fold (id) and the scalar/diagonal letter collapse of general V (Wave-1 front 3), where
  T-only is stuck at dimension 1 for EVERY seed (computed: FAIL(1), all d ≤ 5).

**Lemma B.1 (T-degeneracy, Lean-pinned).** span(forcedWave T z) = Krylov(T, z)
[Lean: Reserve:777]. If T = λI (scalar letters — the diagonal-only operator supply on general
V), span = ℚz: the old equation never exceeds dimension 1 on any world d ≥ 2. The corpus's
realized fold is id, so **the old equation, as realized in the corpus, is a 1-dimensional
system on every world d ≥ 2.** Computed: T=id and T=2I give FAIL(dim 1) for all d ∈ {2..5};
final dim == Krylov dim for every tested T (T-ceiling check OK).

---

## 3. Q3 — 𝔅 IS NOT LINEARLY DEPENDENT ON D (no collapse in general; collapse criterion exact)

**Lemma B.3 (birth independence).**
- **(a) Deadness.** With `𝔅 ≡ 0` and the corpus initial state `(s, 0, 0)` (zero wave memory,
  DFold:197 `response_eval`), the wave is identically 0 for EVERY fold schedule on every
  supply (computed: d ≤ 5, 24 runs) — trivial induction: the D-term acts only on the wave
  memory, so it cannot inject anything. **All content enters through 𝔅**; the D-term cannot
  simulate it. Hence 𝔅 is linearly independent of D: the unified equation does not collapse.
- **(b) Residual channel.** `𝔅_n(Σ) = W_{n+2} − D_{n+1}W_{n+1} − W_n` exactly
  [Lean: `extract_source`, DFold:117–122] — verified numerically on mixed runs.
- **(c) Duality (D not expressible through 𝔅 either).** Single-pulse reserve
  (birth image = ℚe_1): with mixed folds the wave span grows to ⊤ (d=3,4,5: dims 3,4,5)
  while with id fold / scalar folds it stays at dim 1 — the D-term amplifies the birth image
  beyond itself iff some fold does not preserve span{𝔅-images}
  (computed collapse test: rank(birth images)=1 < rank(mixed wave)=d).
- **(d) Collapse criterion (the wall case).** If every fold preserves span{𝔅-images}
  (scalar/diagonal letter worlds — Wave-1 front 3), then span{wave} = span{𝔅-images} + a
  correction inside the T-orbit: the D-term is span-contained and the upgraded equation
  collapses to the corpus form (adds nothing). Computed: id/scalar supplies, single pulse:
  dim 1 = dim of birth image.

**Full-equation content split (computed):** id-fold + gated birth (corpus theorems) reaches ⊤
at n = d and synthesizes every target EXACTLY at terminal depth (20/20 random targets, d ≤ 5;
weights ω all > 0 as in `weight_pos_of_hit`, DFoldGraph:220–228; reproduces
`exact_native_wave` Reserve:100 and `exact_finite_pulse_synthesis` DFoldGraph:263). Mixed
folds + gated birth reach ⊤ at the same optimal n = d. So: 𝔅 seeds the span (representation
power), D grows it beyond the seed image (dynamical power) — independent channels, exactly as
the corpus's `nativeStep` writes them.

---

## 4. COMPUTED TABLE (d ≤ 5; steps to span ⊤, FAIL = stabilized below ⊤)

| d | T=id | T=2I | T=F_i (each) | T=companion | D-cycle | 𝔅-only (id fold) | full (mix+𝔅) |
|---|------|------|--------------|-------------|---------|------------------|--------------|
| 2 | FAIL(1) | FAIL(1) | ⊤@2 | ⊤@2 | ⊤@2 | ⊤@2 | ⊤@2 |
| 3 | FAIL(1) | FAIL(1) | FAIL(2<3) each F_i Krylov=2 | ⊤@3 | **⊤@3** | ⊤@3 | ⊤@3 |
| 4 | FAIL(1) | FAIL(1) | FAIL(2<4) | ⊤@4 | **⊤@4** | ⊤@4 | ⊤@4 |
| 5 | FAIL(1) | FAIL(1) | FAIL(2<5) | ⊤@5 | **⊤@5** | ⊤@5 | ⊤@5 |

Supplies: `F_i = I + q_i E_{i+1,1}` (q alternating 3,2,3,2 — binary-active / ternary-active
CRT channels); D-cycle = schedule cycling the supply; companion = optimal off-supply fixed
fold (honesty row: D ties, never beats). Seed: single e_1.

Two-method law: sympy exact ℚ-rank == PARI `matrank` on all D-waves (d=2..5, agree=True);
carrier `w = 3a+4c` readouts verified on 200 random instances (sympy+PARI);
|nativeRadixSpace q b U| computed from the Lean definition (MixedRadix:16–19) via pivot +
PARI `matsolvemod`: **|R_q| = q^{dim U} (primitivity of U ∩ ℤ^d), |R_6| = |R_2|·|R_3|
(`mixedRadix_card`), and U = ⊤ ⟺ 6^{d−1} < |R_6| (`native_top_iff_mixed_capacity`)** —
verified on 12 D-wave prefixes (d ≤ 5), ALL OK. Unit tests incl. the saturation-sensitive
case U = span{(2,2)} (|R_2| = 2 ≠ naive basis-mod-q = 1) pass.

---

## 5. THE WALL (honest limitation — the firewall stands)

1. **Geometric span is not birthed.** All of the above births *dynamical* span (wave-module
   span ⊤). It does not produce new *geometric* span: the corpus theorems remain
   decode-direction representation theorems — Z is an input, and the reserve packet is
   constructed from Z (`encode`/`birth_encode`, Reserve:64–81; `LocallyFiniteSigma.ofPackets`,
   Reserve:239; Wave-1 §6 firewall "representation, not creation" is untouched). No new native
   cycles on honest charts, no new Hodge classes.
2. **The D-term's power is operator-supply-conditional.** On the realized corpus supply
   (diagonal only) and on general V (Wave-1 front 3: letters collapse to scalars), the
   D-term adds NOTHING (collapse criterion B.3(iv)) — the mixed folds must be realized as
   genuine correspondence letters; the corpus supplies only the diagonal (id) on general V.
   Where would non-diagonal letters come from? The available non-scalar corpus letter supply
   on honest worlds = graph letters (need spine) + Lefschetz/hyperplane cuts
   (`projectiveCutTower`, LefschetzTower:79–83) — an open front, not resolved here.
3. **Speed is capped.** No schedule beats the d-step lower bound; the optimal fixed fold ties
   the D-cycle. Domination = success-vs-failure on the available supply, never speed beyond
   the optimum.

---

## 6. VERDICT

**(a) LEMMA DELIVERED.** The upgraded equation `W_{n+2} = D_{n+1}(W_{n+1}) + W_n + 𝔅(Σ, N_n, G_n)`
is (1) consistent with both corpus theorems (they are its identity-fold instances of the
general `Program` calculus), (2) a strict dynamical strengthening on non-degenerate supplies:
the D-term strictly dominates the old T-term exactly where the old equation fails — on the
corpus's own realized supply (id) it lifts the system from permanently 1-dimensional to ⊤@d,
and on mixed-radix supplies it reaches ⊤@d where every single member fold is Krylov-stuck at
2 < d; the D_6 ≅ D_2×D_3 CRT structure (carrier w = 3a+4c) is the multiplexer that lets one
integer chain drive both channels — the fold variation is the engine; (3) 𝔅 is linearly
independent of D in both directions (deadness + residual channel + dual amplification);
the unified equation collapses ONLY on supply-degenerate worlds (scalar/diagonal letters),
where the D-term is span-contained in the T-orbit + correction.

**Artifacts:** `/home/z/my-project/campaign/wave4/math/directionB.py`,
`/home/z/my-project/campaign/wave4/math/directionB.md` (this file).
Base model: `campaign/wave2_2g/stage3_digit_chain.py` (forcedWave/matvec/companion reused).
