# LANE 6-f RECEIPT — Sigma/D-fold source-birth discovery (wave 6, B8 role)

Repo read-only: `hc-repo` @ `06bc960` (`integration/gst-hodge-proof-spine`). No repo file
modified. Weapons: sympy 1.14.0 + PARI/GP 2.17.2 (cypari2); every load-bearing number
verified on BOTH (scripts + outputs in `compute/`). Deliverable: `DISCOVERY.md` (full
derivations, proofs at tiers, file:line receipts, committable module specs).

## DISCOVERED (numbered; NOT restatements of Laws 1–6)

1. **LAW 7 — kernel-free tolerance transfer (F1′)** [COMMUTABLE, spec V.1] + [Tier-0 demo].
   The cross-world payload (F1) needs NO middle cyclicity: one ℓ¹-packet (< 1) per center
   basis vector inside the recover image of the middle-orbit span suffices. Includes the
   norm-transport lemma: in the shadow-adapted middle basis the transported ℓ¹ norm is
   the partial (shadow-block) norm, constant exactly 1, kernel invisible. F1 is the
   gap-zero case; strictness evidenced by a computed non-cyclic middle certificate
   (rank 2 in rank 3, full frame det 0) that still delivers the payload (ranks/dets/gaps
   two-method: `frontA_l1_demo*.py/.out`).
2. **LAW 8 — ℓ¹-widened adelic window return** [COMMUTABLE, spec V.2].
   Mixed-modulus windows may now MISS by ℓ¹-error < 1/q: ∀ q > 1 ∃ d, v ∈ U with
   ‖v − decode(a + q·d)‖₁ < 1/q ⟹ decode a ∈ U. Proof = the green separator + the
   argmax Hölder chain; window modulus q = |t| + Σ|c_i| + 1. SHARPNESS computed
   (two-method): constant tolerance ε ≡ 1 is FALSE (min gap exactly 1 on the witness
   instance), vanishing is necessary; positive control verified.
3. **LAW 9 — radix-brittleness of the mod-3 regular-seed law** [Tier-0 two-method +
   CLASSICAL + committable piece V.4].
   (a) Negative answer to "does every CM-type integral cubic admit a mod-3-regular
   frame?": family T_m = I + 3·comp(x³−m) (m non-cube) — no rational root (cubic
   discharge fires), yet det[s,T_ms,T_m²s] = 27·(a³+mb³+m²c³−3mabc) ≡ 0 mod 3 for ALL
   seeds (symbolic identity + 0/27 census, two-method).
   (b) Exact criterion: mod-q regular seed exists ⟺ T mod q cyclic; bad radices ⊆
   divisors of disc(char poly) (cofinite good set; classical squarefree⟹cyclic).
   (c) Density tables (two-method): frozen fold 0/8 (q=2), 4/9 (q=3), 0/125 (q=5),
   288/343 (q=7), 1200/1331 (q=11), 1728/2197 (q=13); T₂ 1/2 (q=2), 0/27 (q=3),
   96/125 (q=5), 342/343 (q=7); T₅ 3/8, 0/27, 4/5, 342/343.
   (d) The two gates (cubic discharge vs regular-seed) are INCOMPARABLE (frozen fold vs
   T_m); their union misses the mixed spectrum (rational root + CM pair + I mod 3:
   gap fixture I+3·comp(x³−1), cyclic over ℚ with seed e₁, det = 27); adelic radix
   variation closes the gap (radix-2 rescue, density 3/8). disc census: frozen
   −2²⁰·3²·5⁴, T_m −3⁹m², non-cyclic ⊆ divisors, two-method.
4. **LAW 10 — mixed-radix capacity domination: NO enlargement** [COMMUTABLE, spec V.3;
   CLASSICAL proof; Tier-0 instances].
   (i) Carrier embeddings |rec_6| ≥ |rec_3|, ≥ |rec_2| (z = 4c, 3a — the corpus's
   3a+4c carrier); (ii) CRT bound |rec_6| ≤ |rec_2|·|rec_3|; (iii) DICHOTOMY:
   6^n < |rec_6| ⟹ 2^n < |rec_2| ∨ 3^n < |rec_3|. So the corpus's
   native_top_of_recurrent_mixed_capacity is subsumed by its prime siblings — the
   composite radix NEVER discharges a chart a prime radix could not. Meta-law: adelic
   mixing helps on the existential (window) axis, is void on the cardinal (capacity)
   axis. Honest model instances at rank 2 (two-method: `frontC_capacity*.py/.out`):
   A: 4/3/12 (mixed via binary), B: 2/5/10 (mixed via ternary), C: 2/3/6 (silent) —
   all corners consistent with 10a/b/c.
5. **LAW 11 — the mod-3 unit-transfer twin + kernel-free meta-law** [COMMUTABLE spec V.5;
   Tier-0 demo]. Shadow-block mod-3 unit digits in the middle-orbit span transfer to
   center unit-digit witnesses (address-integral recover in the adapted basis is the
   matrix [I|0], integral for free) ⟹ payload without middle cyclicity. Unified
   meta-law: the transfer gates only ever need the center-relevant directions
   (archimedean ℓ¹ or 3-adic digits); middle cyclicity pays for ker(recover).

## TIERS / WHAT IS WHAT

* **Committable glue (specs in DISCOVERY.md Part V, none yet formalized):**
  GSTToleranceTransferL1 (Law 7), GSTL1AdelicWindow (Law 8), GSTRadixCapacityDomination
  (Law 10 — cheapest, closes a corpus redundancy), GSTPrimeRadixRegularSeed (Law 9's
  base-free half), GSTTransferredMod3Units (Law 11). All consume CI-green pieces only
  (file:line receipts in the doc); expected axiom profile [propext, Classical.choice,
  Quot.sound].
* **Tier-0 evidence (two-method, scripts + outputs in `compute/`):** all density tables,
  the 27·Moore identity, the 0/27 obstructions, cyclic-reduction census, disc
  factorizations, rank/det/gap demo numbers, capacity instance counts, window-law
  sharpness (min gap = 1) and positive control.
* **Classical (outside Mathlib 4.33, proven in the doc):** norm-transport lemma,
  regular-frame criterion (squarefree ⟹ cyclic reduction; bad ⊆ disc divisors),
  domination proofs 10a/b/c, carrier embeddings.
* **NOT touched (honesty ledger):** the HC defect wall — Laws 7/8/11 are transfer/
  arithmetic gates; on defect channels the witness request remains HC-equivalent
  (B8's Doubter verdict stands). Law 10 is a no-free-lunch law, not a new discharge.

## NEXT ROUND (priority)

1. Implement V.3 (domination — small, makes a corpus theorem a corollary), then V.1/V.2
   (the two tolerance-transfer laws), then V.4/V.5.
2. Run the F1′ gate on the corpus's real middle-world fixtures (Weil spectrum
   625/25/−14/−625) to exhibit the first genuinely non-cyclic middle certificate with
   full center payload.
3. Radix-search tool for integral folds: good-radix table + densities (scripts here are
   the prototype); integrate with the frozen-fold seed search (4/9 at radix 3, 6/7-class
   densities at radix 7).

The engine never stops; it never lies.
