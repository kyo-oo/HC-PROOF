# W16 (B.16) — Audit whether q survives the whole global push (GLM worker 16, 2027-01-01)

Pins: repo `58c25b32` (`glm53/universal-gst-word`; owner lines re-read with `git show`, no checkout); DOT `c928fd72`
(0953 §2, 0923 §2-3) as re-derived in W06, W07, W10, W12, W13, W14. Siblings W02, W03, W06-W15, FOR-DOT read in
full; nothing repeated. CHECK, not a proof: `python3 -I /tmp/w16_check/check_w16.py`, CHECKS 1-8, 0 failures (exact
rationals). No Lean was run. Labels: OWNER (file:line at the pin) / GLM-PROPOSED (Lean, unchecked) / GLM-INFERENCE
(paper) / OPEN. Setting: `X` smooth projective, `n ≥ 2p`, `H` ample, ticket `α` rational (p,p), `α·H = 0`, detector
`q(x) = ∫_X α∪x` (abstractly any `q` with `q α ≠ 0`), centre `C` of codim `c < p`, `π : B → X` proper birational,
mutation `I² ⊆ J ⊆ I` (`I = I_C`, common resolution), jump bank `𝔅` = grade-p primes of `X` on `C_reg` where the
conormal rank drops, `cl := H.cycleClass p`, `Z_J := transport π p (E_J^p∩[B])`, `Z_I := transport π_I p (E_I^p∩[B_I])`.

## 0. Verdict

1. FULL-READ IDENTITY (GLM-INFERENCE, §2.1). `q (cl Z_J) = q (cl Z_I) + (−1)^{p−1} Σ_{W∈𝔅} κ_W · q (cl [W])` with
   `κ_W > 0` INDEPENDENT of q: `w_{p,c,l_W}` (rank jump, W10/W12), `m_W^{p−c}` (symbolic, W06/W12),
   `e(Q_W)·w_{p,c,l_W}` (excess, W13). The item's `λ_W(q)` is `(−1)^{p−1}κ_W`; its only q-dependence is the choice
   of the free exponents `m_W`. Baseline `Z_I = π_*E_I^p = (−1)^{p−1} s_{p−c}(N_{C/X})∩[C]` (W07 §4, DOT 0923 §2)
   is a native codim-p cycle on X supported on C: a residual Segre-type cycle, NOT a bank read.
2. BASELINE (§2.3). It cannot be forced to 0 from the bigrading: two Hodge records with one bigrading, ticket and
   detector give baselines 0 and 1 on the same cycle (CHECK 6). q-independent sufficient conditions are
   cohomological (`cl(s_{p−c}(N)∩[C]) ∈ H·H^{2p−2}(X)`); the equilateral ample carrier satisfies one, but W13 §5
   blinds every grade-p prime of that carrier as well.
3. SURVIVAL (§3, Lemma S). The full read is nonzero whenever `|q(cl Z_I)| + Σ_{W≠W₀} κ_W|v_W| < κ_{W₀}|v_{W₀}|`
   (triangle inequality = W06 L2 with the baseline as `base`); it is 0 with blind bank and blind baseline
   (consistent); it can ALSO be 0 with seen components (cancellation), the failure mode.
4. DICHOTOMY, exact (§3, Proposition D). For a fixed non-circular mutation with independent exponents:
   `∃ m, q (cl Z_{J(m)}) ≠ 0` ⟺ `q (cl Z_I) ≠ 0 ∨ ∃ W ∈ 𝔅, q (cl [W]) ≠ 0`; either way some grade-p prime ON C
   is visible, and if every prime on C is blind every push through C reads 0 (`supp Z_J ⊆ C`, W15). The item's
   literal first alternative ("some prime on C visible ⟹ the push can be made to see it") is FALSE for a fixed
   bank (CM2: visible primes on C outside `supp Z_I ∪ 𝔅`); it holds only if the jump locus is re-chosen from q (W08 T1).
5. INDEPENDENCE AUDIT (§4.1). DOT's superincreasing schedule is computed from `v_i = q(cl[W_i])` and `|q(cl Z_I)|`;
   its theorem (W06 L2, W14 C2) takes `vis i₀ ≠ 0` as a HYPOTHESIS, the "preselected q-visible atom" form W03 §2(b)
   forbids for an acquisition. No bank violation (the bank carries no detector argument), but NOT an acquisition:
   it presupposes `∃ i, v_i ≠ 0`, the open `ForcedJumpAcquisition` (W11 §1), and adds nothing to the atom `W_{i₀}`.
6. SINGLE FIXED PATTERN: REFUTED (§4.2, CM1). For every fixed `m*` the failure set is the hyperplane
   `{(b,v) : b + (−1)^{p−1} Σ (m_i^*)^d v_i = 0}`, containing `(0, ((m₂^*)^d, −(m₁^*)^d, 0, …))` for `N ≥ 2`.
   Cardinal `(1,2)` is killed by `v = (2^d, −1)`; the item's `(1, −2^d)` kills the reversed `(2,1)` and reads
   `1 − 4^d ≠ 0` on `(1,2)` (CHECK 3). The diagonal `(1,…,1)` reads `b` on EVERY reduced complete-cut bank
   (`Σ v_i = 0` for primitive detectors, W03 Claim 1), so W11's single exponent never sees them (CHECK 5).
7. BEST FIXED PROCEDURE (§4.3). A fixed SCHEDULE of `N+1` patterns `1, 2₀, …, 2_{N−1}` (W06 L1, W14 C1): failure
   set exactly `{(b,v) = (0,0)}`, and `N+1` is the MINIMUM size (CHECK 4). Cost: `N+1` pushes with per-prime
   exponents (W14 `bankIdeal`), not one.
8. ANSWER. q survives the whole push through C exactly when it already sees a prime the push carries
   (`supp Z_I ∪ 𝔅`): the push is a lossless carrier of that visibility (`N+1` fixed reads) or a lossy one (one
   read, a hyperplane of failures); it is never a source. The acquisition `∃ W ∈ 𝔅 ∪ supp Z_I, q (cl [W]) ≠ 0`
   stays OPEN (W09 `CenterAcquisition`, W11 `ForcedJumpAcquisition`).

## 1. Target statement (abstract reads; owner names in §7)

`C E` ℚ-spaces, `cl : C →ₗ[ℚ] E`, `q : E →ₗ[ℚ] ℚ`, `s := (−1)^{p−1}`, bank atoms `w : ι → C`, weights
`κ : ι → ℚ`, baseline `ρ : C`, push `γ : C` with `hγ : γ = ρ + s • ∑ i, κ i • w i`. Write `b := q (cl ρ)`,
`v i := q (cl (w i))`. Owner dictionary (exact names in §7):

| geometric object | abstract | paid where |
|---|---|---|
| `Z_J = π_*E_J^p` (native codim-p cycle on X, `supp ⊆ C`) | `γ` | W15 `transport`, `transport_support_subset` |
| `Z_I = π_*E_I^p = (−1)^{p−1} s_{p−c}(N_{C/X})∩[C]` | `ρ` | W07 §4, DOT 0923 §2 |
| `[W]`, `W ∈ 𝔅` | `w i = codimensionPointCycle V.X p (W i)` | OWNER GSTNativeCodimensionCyclePresentation.lean:37-48 |
| `κ_W` (W10/W12/W13) | `κ i > 0` | GLM-INFERENCE (paper), PAID in DOT |
| `q (cl [W])`, `q (cl Z_I)` | `v i`, `b` | W07 `read_of_pushed_cycle` (OWNER `packet_roundtrip`, `linearMap_realizeFiniteCodimensionPresentation`) |

(T) For every `q` with `q α ≠ 0`: `∃ m ∈ ℕ^𝔅, q (cl Z_{J(m)}) ≠ 0` ↔ `q (cl Z_I) ≠ 0 ∨ ∃ W ∈ 𝔅, q (cl [W]) ≠ 0`,
and a fixed schedule `Σ_N = {1, 2₀, …, 2_{N−1}}` (a function of `N = |𝔅|` only) decides the left side.

## 2. (a) The full-read decomposition and the baseline

**2.1 Identity (GLM-INFERENCE over DOT + W15 + OWNER).** On the common resolution `E_J = σ*E_I + F`
(W10 §2.4, W12 §2), and `π_*(E_J^p − E_I^p) = (−1)^{p−1} Σ_{W∈𝔅} κ_W [W]` with ONE sign for every component (W12
§6 sign law; the mixed terms `E^{p−k}F^k` push with both signs, the total does not). W15 `transport` (OWNER
`shiftedPushforward`, GSTClassicalHodgeShiftedCyclePushforward.lean:112-116) gives `Z_J = Z_I + s • Σ_W κ_W • [W]`
in `codimensionCycles V.X p`; OWNER `packet_roundtrip` (GSTNativeActualPulseRange.lean:35-36) and
`linearMap_realizeFiniteCodimensionPresentation` give `q (cl Z) = Σ_x Z(x) • q (cl (atom x))` for EVERY native `Z`
(W07 `read_of_pushed_cycle`). Linearity of `q ∘ cl` gives, for `v_W := q (cl [W])` and `b := q (cl Z_I)`:

 (F) `q (cl Z_J) = b + (−1)^{p−1} Σ_{W∈𝔅} κ_W v_W`,  equivalently `Q(J) = Q(I) − Σ_{W∈𝔅} κ_W v_W`,
     `Q(I) = (−1)^p b = − q (cl (s_{p−c}(N_{C/X}) ∩ [C]))`.

`supp Z_J ⊆ supp Z_I ∪ 𝔅` and `supp Z_I ⊆ C` (W15 `transport_support_subset` with `t := C`, from `J ⊆ I_C`).
DOT's `Q(J) − Q(I) = −w·q([W])` is (F) minus its own baseline; the FULL read carries `b` as one more unknown.

**2.2 What `b` is.** `Z_I` is the push through the UN-mutated centre; its components are those of the Segre cycle
`s_{p−c}(N_{C/X})∩[C]`, codim-`(p−c)` subvarieties of `C` (grade-p primes of `X` on `C`) with Segre-polynomial
coefficients. They are jump-free and need not lie in `𝔅`: `b` is NOT a bank read. It IS the read of a native codim-p
cycle: `b ≠ 0` makes `Z_I` a January witness, and OWNER `native_bank_hit_atom` (GSTNativeBankSearch.lean:42-58) on
the presentation of `Z_I` returns a visible prime of `supp Z_I ⊂ C` (W07 L4; OWNER `exceptional_read_exit`,
GSTNativeBlowupGradeSplit.lean:49-52, is the abstract core). `b ≠ 0`: residual hit; `b = 0`: clean difference read.

**2.3 Can the baseline be made 0 by a choice independent of q?**
(a) Not from the bigrading: the two-record test. `HodgeBigradedBettiData` carries `hodgeBigrading` and
`cycleClass` as separate fields (OWNER GSTGeometricRealizationStage2G.lean:126-137). On W02's Wit world with
`D₁` (`U = Wit`), `cl₃ w = ![w0, w1, 0]`, `cl₄ w = ![0, w1, w2]` (W02 Finding 3), the SAME cycle `Z = e₂`, the
SAME detector `q = proj 2` and ticket `α = e₀ + y` (`q α = 1`) give `q (cl₃ Z) = 0` and `q (cl₄ Z) = 1` (CHECK 6).
One bigrading, one admissible detector set `{q | q α ≠ 0}`, two baselines. A rule that chooses `C` from
`(D, U, α, q)` alone therefore cannot certify `b = 0`; any such rule must constrain `cl (s_{p−c}(N)∩[C])`, i.e.
geometry of `X` together with the cycle-class map.
(b) Using q. Choosing `C` with `q (cl Z_I) = 0` uses q before the hit and only DELETES a residual hit; choosing
`C` with `q (cl Z_I) ≠ 0` assumes a hit. Both are W08 T1 (choosing function with a detector argument).
(c) q-independent sufficient conditions (GLM-INFERENCE; hard Lefschetz authenticates only). For primitive tickets
`∫α·(Hβ) = ∫(αH)β = 0` and the common kernel of all `q_α` is exactly `H·H^{2p−2}(X)`; so `b = 0` for every
primitive detector ⟺ `cl (s_{p−c}(N_{C/X})∩[C]) ∈ H·H^{2p−2}(X)`. Sufficient: (i) equilateral carrier (`C` a
smooth complete intersection of `c` members of `|dH|`): `s_{p−c}(N)∩[C] = (−1)^{p−c} binom(p−1, c−1) d^p h^p∩[X]`,
killed since `q(h^p) = 0`; (ii) `s_{p−c}(N) = 0` (trivial normal bundle, CM2); (iii) DOT's "normal Chern
H-polynomial": a special case of (i).
(d) (i)/(iii) blind the bank too (W13 §5: `[W]_X = [C]·γ`, `q([W]) = d^c ∫(αh)h^{c−1}γ = 0`): with an ample
complete-intersection carrier the whole route reads 0; the live case is a non-ample carrier with uncontrolled
baseline. CHECK 8 (`P³×P³`, primitive `α'`, `p = 3`): type-(1,2) carrier `P²×Q` has `q'(s₁(N)∩[C]) = 2` (seen,
`Q(I) = −2`, W08 R7), equilateral `P²×P²` has 0. So the baseline is made 0 q-independently only by choices that
also blind the bank, or by degenerate normal bundles; otherwise it rides through (F) and §4.3's schedule handles it.

## 3. (b) Survival criterion and the dichotomy

**Lemma S (GLM-INFERENCE; Lean S0-S5 in §7).** Abstract setting of §1 with `s ≠ 0`, `κ i > 0`; S0 is (F) itself.
* S2 (survival). If for some `i₀`, `|b| + Σ_{i≠i₀} |κ i * v i| < |κ i₀ * v i₀|`, then `q (cl γ) ≠ 0`.
  Proof: a vanishing read gives `s κ i₀ v i₀ = −(b + s Σ_{i≠i₀} κ i v i)`, so
  `|κ i₀ v i₀| ≤ |b| + Σ_{i≠i₀} |κ i v i|` (triangle inequality), a contradiction. ∎ (CHECK 1: 4000 banks.)
  Symbolic law (`κ W = m_W^{p−c}`): S2 holds for `m_{W₀}` large whenever `v_{W₀} ≠ 0` (W06 L2/W14 C2; the schedule
  is a function of `(b, v)`). Rank-jump law (`κ W = w_{p,c,l_W}` fixed): S2 is a condition, not a choice (W12 §6).
* S3 (consistency). `v ≡ 0 ∧ b = 0 ⟹ q (cl γ) = 0` for every weights. Also `v ≡ 0 ∧ b ≠ 0 ⟹ q (cl γ) = b ≠ 0`
  for every weights (residual hit, §2.2).
* S4 (one read). `q (cl γ) ≠ 0 ⟹ b ≠ 0 ∨ ∃ i, v i ≠ 0`. The converse FAILS at fixed weights: `b = −s Σ κ i v i`
  with `v ≠ 0`, or W12 M1 (`v = (1, −1)`, `κ = (1, 1)`, `b = 0`).
* S5 (fixed schedule). Symbolic law, independent exponents `m ∈ ℕ^𝔅`, `readAt m := b + s Σ_i (m i)^d v i`, `d = p−c ≥ 1`:
  `readAt (update 1 i 2) − readAt 1 = s (2^d − 1) v i` (the baseline cancels: why DOT's laws are difference reads), so
  `readAt = 0` on `Σ_N := {1, 2₀, …, 2_{N−1}}` (a function of `N = |𝔅|` only) ⟺ `v ≡ 0 ∧ b = 0` (CHECK 2).

**Proposition D (dichotomy through C; GLM-INFERENCE).** Fix `(X, H, α, q)`, `q α ≠ 0`, a centre `C`, a mutation with
bank `𝔅` and independent exponents.
* D1. If every grade-p prime of `X` lying on `C` is q-blind, then `q (cl Z) = 0` for every codim-p cycle `Z` with
  `supp Z ⊆ C` (OWNER `read_of_pushed_cycle`), hence for every `Z_J` (every mutation, every exponents). The route
  through `C` reads 0 (consistent, S3); no January witness lives on `C`.
* D2. `∃ m, q (cl Z_{J(m)}) ≠ 0` ⟺ `b ≠ 0 ∨ ∃ W ∈ 𝔅, v_W ≠ 0` (⇐ S5, ⇒ S4). Either side exhibits a q-visible
  grade-p prime of `X` on `C`: in `𝔅`, or in `supp Z_I ⊂ C` through `native_bank_hit_atom` applied to `Z_I`.
* D3. Survival ⟹ some grade-p prime on `C` is visible. The converse FAILS for a fixed bank (CM2, §5): a visible
  prime of `C \ (supp Z_I ∪ 𝔅)` is carried by no push of this mutation; it is seen only after re-choosing the
  jump locus to contain it (symbolic mutation at `W` alone: `b − m^d v_W`, `m ∈ {1, 2}`, cannot vanish for both),
  and selecting `W` uses q (W08 T1).
* D4 (the item's dichotomy, corrected). "Some grade-p prime `W ⊂ C` visible" is NECESSARY, not sufficient; the exact
  form is "some prime of `𝔅` visible, or a nonzero baseline read" (D2). The second alternative is sound as stated:
  if every prime on `C` is blind, the whole route through `C` reads 0 (D1); its converse fails (CM2).

## 4. (c) Independence audit: data-dependent weights versus fixed schedules

**4.1 Does DOT's superincreasing schedule violate the owner's rule?** The rule (W03 §2(b), W08 T1): the bank is a
fixed function whose type carries no detector argument; q is consulted only after the bank exists; the hit is a
THEOREM from geometry of the bank and a Hodge-direction property of q, never a hypothesis `∃ x ∈ bank, q (cl (atom x)) ≠ 0`
(preselected atom) or `q (cl (bank)) ≠ 0` (assumed visible bank). DOT's schedule (W06 L2, W14 C2): `m i = M^(i+1)`,
`i₀ = max {i | v i ≠ 0}`, `M^d > (|b| + Σ_{i<i₀}|v i|)/|v i₀|`; its inputs are every `v i` (q read on EVERY bank
atom before any push) and `b`.
* Bank clause respected (the bank is q-blind, W11 §4.3, W14 §4); weight clause inapplicable (a weight is not an atom).
* Acquisition clause VIOLATED in substance: the theorem (W06 `pushRead_superincreasing_ne_zero`, W14 `one_shot_of_active`)
  proves `f (m) ≠ 0` FROM the hypothesis `vis i₀ ≠ 0`, i.e. `q (cl (codimensionPointCycle V.X p W_{i₀})) ≠ 0`, the
  preselected-q-visible-atom hypothesis itself. Given all `v i`, `∃ i, v i ≠ 0` is already decided and `W_{i₀}` is
  already a January witness (OWNER `actual_q_hit_iff_atom_hit`, GSTNativeActualQFSL.lean:72-92); `q ↦ v ↦ m(v) ↦ Z_{J(m)}`
  transfers a KNOWN atom hit to a push hit and acquires nothing (W08 T1 "hit assumed"; W14 §5 "circular unless a
  priori bounds exist").
* Verdict: NOT a non-circular acquisition; legitimate only as the normal form of (F) (W08 T2 caveat on W06 `pushRead`).
  DOT's uniform constant (W14 C3: `M^d > N·B`) removes the dependence on `v` but keeps `∃ i, v i ≠ 0` and adds the
  bound `B`, an ASSUMPTION.

**4.2 A single fixed pattern is refuted (CM1).** Fix `m* ∈ ℕ^N`, `d ≥ 1`, `s ≠ 0`. The full read
`b + s Σ_i (m_i*)^d v i` is a linear form on `(b, v) ∈ ℚ^{N+1}`; its failure set is the hyperplane
`H(m*) = {(b, v) | b + s ⟨(m*)^d, v⟩ = 0}`. It has measure zero in `ℝ^{N+1}`, and it contains the integral vector
`(0, (m₂*)^d, −(m₁*)^d, 0, …)` for every `N ≥ 2` (CHECK 3, 2000 patterns). "Measure zero" is therefore no
guarantee: visibility vectors are integral (W14 C3) and constrained, not generic.
* Cardinal `(1, 2)`: killed by `v = (2^d, −1)`, since `1·2^d + 2^d·(−1) = 0`. The item's `(1, −2^d)` reads
  `1 − 2^d·2^d = 1 − 4^d ≠ 0` on `(1, 2)`; it kills the reversed pattern `(2, 1)`: `2^d·1 + 1·(−2^d) = 0`.
* Diagonal `(1, …, 1)` (W11 `jumpRows`: ONE exponent `H^m`): the read is `b + s m^d Σ_i v i`. On a reduced
  complete-cut bank with a primitive detector `Σ_i v i = q (cl (ambient)) = 0` (W03 Claim 1, W11 §4.4, W14 §6), so
  the read is `b` for EVERY `m`: the single-exponent mutation never sees a primitive detector on a complete-cut
  bank (CHECK 5). The forced constraint is itself a measure-zero set that this pattern hits identically.
* Best single pattern. For `N ≥ 2` none dominates: every pattern fails on a hyperplane through the origin that
  contains a nonzero integral vector of size `≤ max_i (m_i*)^d`. The superincreasing pattern `m i = M^(i+1)` with
  `M^d > N·B` fails NOWHERE on the integer box `{(b, v) ∈ ℤ^{N+1} | |v i| ≤ B, |b| ≤ B}` except at the origin
  (W14 C3): the same hyperplane, placed outside the box. So the exact failure set of a bounded pattern is `H(m*)`
  (unbounded data) and `H(m*) ∩ box = {0}` (bounded data, `M^d > N·B`).

**4.3 The non-circular alternative: a fixed schedule, and `N+1` is its minimum size.** Let `T` be a finite set of
patterns fixed from `N` alone. Its failure set is `∩_{m∈T} H(m)`, the kernel of the linear map
`(b, v) ↦ (b + s ⟨m^d, v⟩)_{m∈T}` whose matrix has rows `u_m := (1, s (m^d)_0, …, s (m^d)_{N−1}) ∈ ℚ^{N+1}`.
Hence the failure set is `{0}` ⟺ the rows `u_m` span `ℚ^{N+1}`; this needs `|T| ≥ N+1`, and
`Σ_N := {1, 2₀, …, 2_{N−1}}` attains it because `u_{2_i} − u_1 = s (2^d − 1) e_{i+1}` (CHECK 4: 1500 random
schedules with `|T| ≤ N` have rank `≤ |T| < N+1`; `Σ_N` has rank `N+1`). Procedure (W08 T1 passes: no detector
argument before the reads):
1. Fix the centre, the mutation and the bank `𝔅` from `(c, p)` alone (W11 §4); build the `N+1` ideals `J(m)`,
   `m ∈ Σ_N`, with per-prime exponents (W14 `bankIdeal`); push each (W15 `transport`) and read `r m := q (cl Z_{J(m)})`.
2. If some `r m ≠ 0`: return `Z_{J(m)}`, a native codim-p cycle with nonzero q-read.
3. Else: `v ≡ 0 ∧ b = 0` is a THEOREM (S5): bank and baseline are blind through `C` (D1-type failure, reported).
Cost of non-circularity: `N+1` blow-ups (`N` if the baseline is known blind, §2.3 (c)), not one. A one-push
procedure with q-independent weights does not exist beyond `N = 1` (CM1); the one-shot needs q on every atom first.

## 5. Counter-models and failed identities

* CM1 (single fixed pattern; CHECK 3). `N = 2`, `b = 0`, `d ≥ 1`, pattern `(m₁, m₂)`, two visible primes with
  `v = ((m₂)^d, −(m₁)^d)`: the read is `s ((m₁)^d (m₂)^d − (m₂)^d (m₁)^d) = 0`. Cardinal `(1,2)`: `v = (2^d, −1)`.
* CM2 (gap in the literal dichotomy; CHECK 7). `X = (P¹)⁴`, `p = 2`, `α = (h₁−h₂)(h₃−h₄)`, `q (h_i h_j) = σ_iσ_j`
  (`σ = (−1,1,−1,1)`) on cross pairs, 0 on same pairs (W07 §3). Centre `C = {x₂ = 0}` (`c = 1`), `N_{C/X}` trivial,
  so `s₁(N) = 0`, `Z_I = 0`, `b = 0`. Bank `𝔅 = {W' = {x₁ = x₂ = 0}}`, `q (cl W') = 0`. Every push through
  `(C, J)` reads 0 for every exponents, while `C` carries visible grade-p primes: `{x₂ = x₃ = 0}` (`q = −1`) and
  `{x₂ = x₄ = 0}` (`q = 1`), both outside `supp Z_I ∪ 𝔅`. D3's converse fails.
* CM3 (cancellation with everything seen; W12 M1). Rank-jump law, `p = 2`, `c = 1`, two jump primes
  `v = (1, −1)`, fixed `κ = (1, 1)`, `b = 0`: read 0, permanent within the law (no free exponent).
* Failed identity 1: "`q (full push) = Σ_{bank} λ_W q ([W])`" (the item's (a) without the baseline). False: CHECK 8
  (W07 E2 / W08 R7) has full read 2 with every bank read 0. Correct form: (F).
* Failed identity 2: "one fixed weight pattern independent of q detects every nonzero visibility vector with no
  cancellation". False (CM1). Next definition: a fixed SCHEDULE whose rows `u_m` span `ℚ^{N+1}`, minimum size `N+1`.
* Failed identity 3: "superincreasing weights give a non-circular one-shot hit": its hypothesis `v_{i₀} ≠ 0` IS the
  hit (§4.1). Next: the `N+1` reads of `Σ_N`, or an a priori bound `B` with `M^d > N·B` (W14 C3).
* Failed identity 4: "some visible prime on `C` ⟹ the push through `C` can be made to see it without using q" (CM2).

## 6. Paid / assumed / open

* PAID (OWNER): `native_bank_hit_atom` (GSTNativeBankSearch.lean:42-58), `actual_q_hit_iff_atom_hit`
  (GSTNativeActualQFSL.lean:72-92), `QFSL` (:42-46), `exceptional_read_exit` (GSTNativeBlowupGradeSplit.lean:49-52),
  `packet_roundtrip` (GSTNativeActualPulseRange.lean:35-36), `shiftedPushforward` (GSTClassicalHodgeShiftedCyclePushforward.lean:112-116),
  `codimensionPointCycle`, `linearMap_realizeFiniteCodimensionPresentation`, the record
  `HodgeBigradedBettiData` (GSTGeometricRealizationStage2G.lean:126-137), `ChartHodgeStatement` (GSTStratificationGate.lean:115-118).
* PAID (DOT, paper; re-derived in W06, W10, W12, W13): both multiplicities, the sign law, the symbolic law, the
  difference `Q(J) − Q(I)`; W15 `transport` and its support lemma (GLM-PROPOSED).
* GLM-INFERENCE (this item): (F), §2.2-2.3, Lemma S, Proposition D, §4.1-4.3, CM1-CM3. CHECKS 1-8 are not proofs.
* ASSUMED (classical; authenticates only): proper push-forward and projection formula; `cl ∘ π_* = π_* ∘ cl`
  (supplied field, W07 §5); hard Lefschetz (§2.3 (c)); Lefschetz hyperplane (W13 §5, quoted).
* OPEN: (i) `ForcedJumpAcquisition` / `CenterAcquisition` — a visible prime in `𝔅 ∪ supp Z_I` for arbitrary `V`;
  (ii) a blow-up `π` and `E_J^p ∩ [B]` as owner data (W07 §5 (i), (iii)); (iii) a priori bound `B` on the
  visibilities (W14 C3); (iv) whether a non-ample carrier with BOTH blind baseline and visible bank exists on
  arbitrary `V` (CHECK 7 is a product model with degenerate normal bundle); (v) the Lean of §7 (unchecked).

## 7. Candidate Lean statements for the integrator (GLM-PROPOSED, unchecked; no file written; no `sorry`)

Proofs given for S0-S4 are UNCHECKED sketches over Mathlib only; statements without a body carry their proof route.

```lean
namespace W16
open scoped BigOperators
variable {C E : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup E] [Module ℚ E]

/-- S0 = (F). `ρ` = baseline `Z_I`, `w i` = bank atom, `κ i = κ_W > 0`, `s = (−1)^(p−1)`. -/
theorem full_read_decomposition (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) {ι : Type*} (w : ι → C) (κ : ι → ℚ) (s : ℚ)
    (ρ γ : C) (hγ : γ = ρ + s • ∑ i, κ i • w i) :
    q (cl γ) = q (cl ρ) + s * ∑ i, κ i * q (cl (w i)) := by
  rw [hγ, map_add, map_smul, map_sum, smul_eq_mul]; simp only [map_smul, smul_eq_mul, Finset.mul_sum]

/-- S2. Dominance with the baseline read as free term (W06 L2 / W14 C2, no data-dependent schedule); use with
`a i := s * κ i * q (cl (w i))` after `full_read_decomposition` and `← Finset.mul_sum`. -/
theorem read_ne_zero_of_dominant {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ℚ) (a : ι → ℚ) (i₀ : ι)
    (h : |b| + ∑ j ∈ Finset.univ.erase i₀, |a j| < |a i₀|) : b + ∑ i, a i ≠ 0 := by
  intro h0
  rw [← Finset.sum_erase_add (Finset.mem_univ i₀) (fun i => a i)] at h0
  have h1 : a i₀ = -(b + ∑ j ∈ Finset.univ.erase i₀, a j) := by linarith
  have h2 : |b + ∑ j ∈ Finset.univ.erase i₀, a j| = |a i₀| := by rw [← h1, abs_neg]
  have h3 := le_trans (abs_add_le _ _) (add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ _))
  rw [h2] at h3; linarith

/-- S3. Consistency: blind bank and blind baseline ⟹ blind push. -/
theorem full_read_eq_zero_of_blind (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) {ι : Type*} (w : ι → C) (κ : ι → ℚ) (s : ℚ)
    (ρ γ : C) (hγ : γ = ρ + s • ∑ i, κ i • w i) (hbank : ∀ i, q (cl (w i)) = 0) (hbase : q (cl ρ) = 0) :
    q (cl γ) = 0 := by
  rw [full_read_decomposition q cl w κ s ρ γ hγ, hbase]; simp [hbank]

/-- S4 ⇒ (core of W07 L4). A seen push has a seen baseline or a seen bank atom. -/
theorem seen_push_forces (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) {ι : Type*} [Fintype ι] (w : ι → C) (κ : ι → ℚ) (s : ℚ)
    (ρ γ : C) (hγ : γ = ρ + s • ∑ i, κ i • w i) (hseen : q (cl γ) ≠ 0) :
    q (cl ρ) ≠ 0 ∨ ∃ i, q (cl (w i)) ≠ 0 := by
  by_contra h0; push_neg at h0; exact hseen (full_read_eq_zero_of_blind q cl w κ s ρ γ hγ h0.2 h0.1)

/-- S5. Normal form of (F) for independent symbolic exponents (`d = p − c`). -/
noncomputable def readAt (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) (s : ℚ) (d : ℕ) (ρ : C) {N : ℕ} (w : Fin N → C)
    (m : Fin N → ℕ) : ℚ := q (cl ρ) + s * ∑ i, ((m i : ℚ) ^ d) * q (cl (w i))

/-- S5 (statement only). Fixed schedule `Σ_N = {1, 2₀, …, 2_{N−1}}`, a function of `N` only (W08 T1): all reads
vanish iff bank AND baseline are blind. Route: `readAt (update 1 i 2) − readAt 1 = s ((2:ℚ)^d − 1) q (cl (w i))`
(`Finset.sum_eq_single`, `Function.update_self`, `Function.update_of_ne`, `Nat.one_lt_two_pow`), then `readAt 1 = q (cl ρ)`. -/
theorem schedule_iff (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) {d : ℕ} (hd : 0 < d) {s : ℚ} (hs : s ≠ 0) (ρ : C)
    {N : ℕ} (w : Fin N → C) :
    readAt q cl s d ρ w 1 = 0 ∧ (∀ i, readAt q cl s d ρ w (Function.update 1 i 2) = 0) ↔
      ((∀ i, q (cl (w i)) = 0) ∧ q (cl ρ) = 0)

/-- CM1 (statement only). Every fixed two-coordinate pattern has a VISIBLE bank that it reads as the baseline. -/
theorem single_pattern_killer (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) (s : ℚ) (d : ℕ) (ρ : C) (w : Fin 2 → C) (m₁ m₂ : ℕ)
    (h0 : q (cl (w 0)) = ((m₂ : ℚ) ^ d)) (h1 : q (cl (w 1)) = -((m₁ : ℚ) ^ d)) :
    readAt q cl s d ρ w ![m₁, m₂] = q (cl ρ)

/-- D1 (owner types; statement only). A centre whose grade-p points are all q-blind carries only q-blind pushes.
Route: W07 `read_of_pushed_cycle`, then W15 `transport_support_subset` puts the presentation support into `t`. -/
theorem transport_blind_of_center_blind {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) {p : ℕ}
    (hp : 0 < p) {X : Scheme.{0}} (f : X ⟶ V.X) [QuasiCompact f] (γ : codimensionCycles X p) {t : Set V.X}
    (hγ : ∀ x ∈ γ.1.support, f x ∈ t) (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (ht : ∀ x : CodimensionPoint V.X p, (x : V.X) ∈ t → q (H.cycleClass p (codimensionPointCycle V.X p x)) = 0) :
    q (H.cycleClass p (W15.transport f p hp γ)) = 0

/-- OPEN (never an axiom; W09 `CenterAcquisition` / W11 `ForcedJumpAcquisition` in push form). By D1 and
`seen_push_forces` it is a CARRIER of the atom acquisition on `supp Z_I ∪ 𝔅`, never a source (§3, §4). -/
def PushAcquisition (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) (hp : 0 < p) : Prop :=
  ∀ q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ, ∀ α : ClassicalHodgeFiber V H p,
    q α.val ≠ 0 → ∃ (B : SmoothProjectiveComplexScheme) (π : B.X ⟶ V.X) (hcπ : QuasiCompact π)
      (γ : codimensionCycles B.X p), q (H.cycleClass p (W15.transport π p hp γ)) ≠ 0
end W16
```
Integrator obligations: compile S0-S4 (`Finset.sum_erase_add`, `Finset.abs_sum_le_sum_abs`, `abs_add_le`, `abs_neg`
at the pinned Mathlib); the two-record witness of §2.3 (a) is W02's `witness_two_cl_disjoint` world with
`Matrix.mulVecLin` and `LinearMap.proj 2`; `readAt` is a normal form of (F), never the definition of the read (W08 T2).
