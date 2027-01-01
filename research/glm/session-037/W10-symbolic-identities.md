# W10 — DOT's three symbolic identities (strict transform / excess intersection), re-run  (GLM session 037)

## Assignment
Question (B.10, light): state DOT's three small symbolic identities exactly, check each independently by two code-disjoint exact
methods on `p ≤ 6`, `0 ≤ l ≤ c ≤ p`, and audit slice S10 (`MonolithBoundary.lean`, `waves/GSTWaveCohomology.lean`,
`GSTLefschetzCrown.lean`). Files: DOT `0953`/`0923`/`1023` reports (read); W06, W12 reports (read, not redone);
`/tmp/w10/{ctx,audit,audit2,check,check2,census}.py` (scratch). No Lean file, no git writes, no sub-agents.

## Answer in one sentence
Two of the three identities are exactly right and now have paper proofs (`2^p − 2 = Σ_{1≤a≤p−1} C(p,a)`; `(−1)^{p−1} = (−1)^{p+1}`
and `(−1)^p·(−1)^{p−1} = −1`), the weight's closed form is `w(p,c,c) = 2^p − Σ_{i≤p−c} C(p,i)` (not `< p−c`), but the
RECURRENCE AS PUT IN THE TASK, `w(p,c,l+1) = w(p,c,l) + C(p−c+l, l)`, is FALSE for the three-argument weight (35 of 56 cases,
first `(p,c,l) = (2,2,1)`: left 3, right 2); the true law doubles, `w(p,c,l+1) = 2w(p,c,l) + C(p−c+l, l)`; S10 feeds nothing.
Label: REDUCED (identities II, III and the corrected identity I: PROVED-PAPER; the task's literal recurrence: OBSTRUCTED)

## Exact statements relied on (file:line, quoted)
`research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md` (via W06 `:21-24`, confirmed by census):
* `:19` "Q(I)=(-1)^p q(π_*E_I^p)"  · `:24-26` "coeff_W(E_J^p−E_I^p)=(-1)^{p−1} Σ_{k=a}^p binom(p,k)[h^{k−a}](1+h)^(−r)(1−h)^(−1)
  =(-1)^{p−1}[z^{l−1}](1+z)^{p−r}/(1−z) =(-1)^{p−1} w_{p,c,l}, w=Σ_{j=0}^{l−1} binom(p−c+l,j)>0."
* `:28` "l=1 weight1, l=c weight Σ_{j<c}binom(p,j). … Thus Q(J)−Q(I)=−w q([W])."
`2027-01-01-0923-ist.md` (the strict-transform / excess paragraphs that 1023 cites):
* `:20` "Q(I)=(-1)^p q(π_* E^p)."  · `:23` "π_*E^p=(-1)^{p−1}i_*s_{p−c}(N) … Q(I)=−m^p q(i_*s_{p−c}(N))."
* `:29` "Actual phase normalized Q(∏_{i∈S}I_i)=(-1)^p q(ρ_*(ΣE_i)^p)."
* `:37` "Individual E_i^p pushes (−1)^{p−1}[Y_i]=(−1)^{p−1}d^pH^p, so blind. … Thus EVERY mixed exponent 1≤a≤p−1 on
  common graph pushes" → `:38` "ρ_*(E_1^a E_2^{p−a})=(−1)^{p−1}[Z]."  → `:40` "Q(J_1J_2)=−(2^p−2) q([Z])."
* `:43` "strict transform normal O(−E0)^c_i … Blow them, exceptions D_i, E_i=E0(total)+D_i. For k<c_i, σ_*D_i^k=0; for k≥c_i,
  σ_*D_i^k=(−1)^{k−1} binom(k−1,c_i−1) E0^{k−c_i}[Y_i']"  → `:44` "ρ_*(E_1^a E_2^{p−a})=(−1)^{p−1}(1−1_{a≥c₁}−1_{p−a≥c₂})[Z]"
  → `:46` "Q(J_1J_2)=−binom(p,c₁−1)q([Z])."
* `:47` "p=3 … Q(product)=−6q([Z])."  · `:54` "μ_a=(-1)^{p−1}coeff_W ρ_*(E_I^a E_J^{p−a})".
`2027-01-01-1023-ist.md`: `:27` "Both row banks generic conormal rank p on selected reduced shared primes ⇒ 0923
Q(product)=−(2^p−2)Σ q[W]"; `:43` "exceptional P^{p−1}, normal −h; push E^p=(-1)^{p−1}[Z]". (1023 has no other strict-transform /
excess paragraph; `:67`, `:69` use the words for the threefold-node class-group argument, with no symbolic identity.)

## Result
Scratch scripts `/tmp/w10/check.py`, `check2.py` (exact Python ints, 0.005 s; no sympy; largest loop 220 triples). Declared range
`0 ≤ l ≤ c ≤ p ≤ 6` (84 triples); extension `p ≤ 9` (220 triples). Method A = `math.comb` / `**`. Method B = Pascal triangle built by
addition only, `w` DEFINED by a recurrence from `w(p,c,0)=0`, `2^p` as the row sum, signs by parity `& 1`; Method C = enumeration of
subsets as bitmasks (`1 << p`, popcount). Verbatim key output (`p ≤ 6`): `I_literal_recurrence_mismatches: (35, [(2,2,1,3,2), (3,2,1,4,3),
(3,3,1,3,2)])` · `I_doubling_recurrence_mismatches: (0, [])` · `I_fixed-n_recurrence_mismatches: (0, [])` · `I_closedform_(<=p-c)_mismatches:
(0, [])` · `I_closedform_(<p-c)_mismatches: (28, [(0,0,0),(1,0,0),(1,1,1)])` · `II_core_A/B/C_mismatches: [0] [0] []` · `II_sign: ([], [])` ·
`III_A/B_mismatches: [] []`. Identical zero-mismatch counts on `p ≤ 9`.

**I. The weight `w(p,c,l) = Σ_{j<l} C(p−c+l, j)` (DOT 0953 `:24-26`, `:28`).** DOT writes no recurrence. The only recurrence on record is
W06's `w_succ : w n (l+1) = w n l + n.choose l`, which is about the TWO-argument `w n l` at FIXED `n`. The task transplanted it to the
three-argument weight, where the upper index `p−c+l` grows with `l`. Consequences:
* (I-a) `w(p,c,l+1) = w(p,c,l) + C(p−c+l, l)` — **FALSE**. Counterexample `(p,c,l) = (2,2,1)`: `w(2,2,2) = C(2,0)+C(2,1) = 3` but
  `w(2,2,1) + C(1,1) = 1+1 = 2`; also `(3,2,1)`: `4` vs `3`. 35 mismatches in the 56 cases with `l<c` (p ≤ 6); 120 of 165 on p ≤ 9.
  Label: OBSTRUCTED (counterexample). No statement of DOT is affected: DOT never uses it.
* (I-b) Correct law: **`w(p,c,l+1) = 2·w(p,c,l) + C(p−c+l, l)`**. Methods A and B (B builds `w` from this recurrence and compares with
  the Pascal partial sum): 0 mismatches, 56/56 cases (p ≤ 6), 165/165 (p ≤ 9). PROOF (paper). Put `n = p−c+l`. By Pascal's rule
  `C(n+1, j) = C(n, j−1) + C(n, j)` with `C(n,−1) = 0`, `w(p,c,l+1) = Σ_{j=0}^{l} C(n+1, j) = Σ_{j=0}^{l} C(n, j−1) + Σ_{j=0}^{l} C(n, j)
  = Σ_{i=0}^{l−1} C(n,i) + Σ_{j=0}^{l−1} C(n,j) + C(n,l) = 2w(p,c,l) + C(p−c+l, l)`. QED. Label: PROVED-PAPER (and VERIFIED-ON-RANGE).
* (I-c) Fixed-`n` law (W06's `w_succ`): `w_n(l+1) = w_n(l) + C(n,l)`, `w_n(l) := Σ_{j<l} C(n,j)`. Methods A, B: 0 mismatches for all
  `0 ≤ l ≤ n ≤ 12` (p ≤ 6; `n ≤ 18` for p ≤ 9). PROOF: the term `j = l` is the only new one. Label: PROVED-PAPER.
  This is the form the coefficient identity uses (`[z^{l−1}] (1+z)^n/(1−z)`, fixed `n`), so W06's Lean statement `w_succ` is right.
* (I-d) Closed form: **`w(p,c,c) = Σ_{j<c} C(p,j) = 2^p − Σ_{i=0}^{p−c} C(p,i) = Σ_{j=p−c+1}^{p} C(p,j)`** for `0 ≤ c ≤ p`. (DOT `:28`
  "l=c weight Σ_{j<c}binom(p,j)".) Methods A (`math.comb`, `2**p`) and B (recurrence-built `w`, row sum, both tails): 0 mismatches in
  all 28 pairs `(p,c)` with `c ≤ p ≤ 6` (28 pairs; p ≤ 9: 55 pairs). PROOF: `p−c+c = p`; binomial theorem `Σ_{j=0}^{p} C(p,j) = 2^p`;
  split at `c`; in `Σ_{j=c}^{p} C(p,j)` substitute `i = p−j` and use `C(p,p−i) = C(p,i)`. QED. Label: PROVED-PAPER.
  The variant suggested in the task, `2^p − Σ_{j<p−c} C(p,j)`, is FALSE on all 28 pairs (e.g. `(p,c) = (3,2)`: `w = 4`, variant `7`;
  `(p,p)`: `w = 2^p − 1`, variant `2^p`); the sum runs to `p−c` INCLUSIVE. Table: `w(3,c,c) = 0,1,4,7`; `w(4,c,c) = 0,1,5,11,15`;
  `w(6,c,c) = 0,1,7,22,42,57,63`.
* Not redone (W06 4495 triples, W12 1330 triples, two methods each): `[z^{l−1}] (1+z)^{p−r}/(1−z) = w(p,c,l)` and the Segre pushforward.

**II. The excess-intersection factor (DOT 0923 `:29`, `:37-38`, `:40`; cited 1023 `:27`).**
* Which binomial sum: DOT normalises the phase as `Q(J_1J_2) = (−1)^p q(ρ_*((E_1+E_2)^p))` (`:29` with `S = {1,2}`), expands
  `(E_1+E_2)^p = Σ_{a=0}^{p} C(p,a) E_1^a E_2^{p−a}`, discards the two pure terms `a = 0, p` because "Individual E_i^p pushes
  (−1)^{p−1}[Y_i] = (−1)^{p−1}d^pH^p, so blind" (`:37`), and reads every mixed term `1 ≤ a ≤ p−1` as `ρ_*(E_1^a E_2^{p−a}) = (−1)^{p−1}[Z]`
  (`:38`). So the factor is the MIXED part of the binomial row, `Σ_{a=1}^{p−1} C(p,a)`, and `Q(J_1J_2) = (−1)^p (−1)^{p−1} Σ_{a=1}^{p−1} C(p,a) q([Z])`.
* Combinatorial core `Σ_{a=1}^{p−1} C(p,a) = 2^p − 2`. Range `0 ≤ p ≤ 6` (and `p ≤ 9`). Method A: 0 mismatches for `p = 1..6` (p=0 fails,
  `0 ≠ −1`, vacuous: DOT needs `p ≥ 2`, `:37` "For p≥2"). Method B (interior of the Pascal row vs row sum minus the two ends): same.
  Method C (count of subsets of a p-set with `0 < |S| < p`, by bitmask): equals the interior sum on `p = 0..6`. Values `2, 6, 14, 30, 62`
  for `p = 2..6`; `6` matches DOT `:47` "Q(product)=−6q([Z])" at `p=3`. PROOF: `Σ_{a=0}^{p} C(p,a) = 2^p` and `C(p,0) = C(p,p) = 1`.
  Label: PROVED-PAPER.
* Sign assembly `(−1)^p·(−1)^{p−1} = −1`, hence `Q(J_1J_2) = −(2^p−2) q([Z])` with the bare minus of `:40` (and of 0953 `:28`
  "Q(J)−Q(I)=−w q([W]"). Methods A (`(-1)**k`) and B (parity): 0 mismatches, `p = 1..6` and `1..9`. PROOF: exponent `2p−1` is odd.
  Label: PROVED-PAPER.
* Bonus, the paragraph that literally says "strict transform" (`:43-46`): with `c₁ = ⌊p/2⌋+1`, `c₂ = ⌈p/2⌉+1`,
  `Σ_{a=0}^{p} C(p,a)(1 − 1_{a≥c₁} − 1_{p−a≥c₂}) = C(p, c₁−1)`. Checked `p = 4, 5, 6` (and `7, 8, 9`) by A and B: all agree;
  `c₁+c₂ = p+2`, `c_i < p` hold. PROOF of the sum: `a ≥ c₁` is killed by the first indicator, `a ≤ c₁−2` gives `p−a ≥ ⌈p/2⌉+1 = c₂`
  and is killed by the second, so only `a = c₁−1` survives. Label: PROVED-PAPER for the sum. NOT checked: the pushforward law for the
  strict-transform exceptions `D_i` in `:43` (geometry; DOT's).
* Scope (DOT's own words, `:41`): "This covers ALL existing genuine p-prime classes … It is a source-range theorem … does not select
  target-bearing Z for arbitrary α." The factor only converts a SUPPLIED `Z` with `q([Z]) ≠ 0` into a nonzero reading.

**III. The sign law.**
* `(−1)^{p−1} = (−1)^{p+1}` for all `p ≥ 1`. Range `p = 1..6` (and `1..9`). Method A (`(-1)**k`), method B (`(k & 1)`): 0 mismatches.
  PROOF: `(−1)^{p+1} = (−1)^{p−1}·(−1)^2`. Label: PROVED-PAPER. Table `p=1..6`, `(−1)^{p−1}`: `+ − + − + −`; `(−1)^{p+1}`: same.
* What DOT's paragraphs use (census, both minus encodings): the PUSHED READING carries `(−1)^{p−1}` — 0953 `:24-26` (quoted above),
  `:64`; 0923 `:23` "π_*E^p=(-1)^{p−1}i_*s_{p−c}(N)", `:37-38`, `:44`, `:54`; 1023 `:43` "push E^p=(-1)^{p−1}[Z]". The DETECTOR PHASE
  carries `(−1)^p` — 0953 `:19` "Q(I)=(-1)^p q(π_*E_I^p)"; 0923 `:20` "Q(I)=(-1)^p q(π_* E^p)", `:29` "Q(∏_{i∈S}I_i)=(-1)^p q(ρ_*(ΣE_i)^p)".
  DOT never writes `(−1)^{p+1}`: 0 occurrences in 0953, 0923, 1023 (counts of `(−1)^{p−1}`: 4, 13, 1).
* Consistency: CONFIRMED. Composing the two conventions gives `(−1)^p (−1)^{p−1} = −1`, which is exactly the bare minus in 0923 `:23`
  "Q(I)=−m^p q(i_*s_{p−c}(N))", `:40`, `:46` and 0953 `:28`. Same answer as W06's `sign_shift`; nothing to refute.
* Caveat carried over (W12 step 3, not re-derived here): `(−1)^{p−1}` presumes `E` is the TOTAL transform (`E_J = σ*E_I + F`, W12).
  Read as the strict transform, the same example gives `+1[W]` instead of `+4[W]`. 0923 `:43` says "E_i=E0(total)+D_i" explicitly.

## Lean file
None (per assignment). W06's `GLMProposed/GLMS37W06.lean` already states `w_succ` (the correct fixed-`n` law), `w_top`, `sign_shift`.

## Places that supply the wanted cycle under another name
None in the three S10 modules. In DOT's text the cycle `Z` is always supplied ("Let Z ANY actual integral codim-p prime", 0923 `:37`);
the identities above only compute its reading.

## Slice audit (S10, 1977 lines; the identifiers `cycleClass`, `codimensionCycles`, `AlgebraicCycle`, `HodgeBigradedBettiData`,
## `rationalHodgeSubspace`, `RationalSingularCohomology`, `ChartHodgeStatement`, `GSTHypothesis`, `NativeGSTSingleFoldOrbitLaw`,
## `RealizedCorrespondenceKrylovCertificate` occur 0 times in each module; no `sorry`, `admit`, `native_decide`; no `axiom` declaration)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---|---|---|---|
| MonolithBoundary | 86 | Erdős ternary-2 number theory: `erdos_even_conjecture_iff_tailF`, `erdos_ternary_2_universal_of_tailF`, `infinite_controller_ternary_two_chokehold`, `erdos_ternary_2_conjecture_odd` (Prop-valued `def`s, "boundary objects"), one theorem `erdos_even_conjecture_of_tailF_boundary` (`:75`) | No | the theorem takes the conjectures as explicit inputs `hB : erdos_even_conjecture_iff_tailF`, `hTailF : four_power_omega_shadow_wave_tailF` (`:76-77`); unrelated to cycles |
| waves/GSTWaveCohomology | 478 | combinatorial "Hodge wave": `WaveCoef := WaveCell → ℤ` (`:108`, 12 cells), `wave_cell_decomposition`, `rectangle_gauss_law`, `wave_class_transport*`, `HodgeWave R : ∀ win, ∃ k : ℤ, windowClass R win = k` (`:350-351`), `every_graph_is_hodge_wave` (`:360-362`) | No | NAMING flag: "Hodge" is integrality of an integer-valued window class on the HC model (proved by `⟨windowClass R win, rfl⟩`); no cohomology, no cycle class; side hypotheses `hC : C < 4`, `hd : d < 3` (model truncation); `set_option maxHeartbeats 10000000`, `maxRecDepth 1000000` (`:68-69`) |
| GSTLefschetzCrown | 1413 | combinatorial Lefschetz operator `lefschetzOp g = cupDigit g + cupCarry g` ("cup with H+V", `:245-256`) on `WaveCoef`; `lefschetz_injective_below_middle`, `lefschetz_surjective_{3,4,5}`, `pairing_nondegenerate_{left,right}`, `poincare_monomial_kronecker`, `kunneth_sector_rigidity_crown` | No | NAMING flag: "Lefschetz", "Poincaré", "Künneth", "Hodge–Riemann" name statements about the 12-cell integer model (dictionary `:36-40`), not about `RationalSingularCohomology`; hypotheses `hC : C < 4`, `hd : d < 3` on essentially every theorem; `set_option maxHeartbeats 10000000`, `maxRecDepth 1000000` (`:74-75`) |

Verdict: no theorem of S10 concludes `∃ Z, H.cycleClass p Z = α` or `q (H.cycleClass p Z) ≠ 0`, from free data or otherwise.

## Repair notes
None assigned. Suggested corrections for the coordinator: (1) replace the recurrence `w(p,c,l+1) = w(p,c,l) + C(p−c+l, l)` by the
doubling law (I-b), or state it for the fixed-`n` function; (2) replace `2^p − Σ_{j<p−c}` by `2^p − Σ_{i≤p−c}` in (I-d).

## What remains
1. The geometric inputs of II are DOT's and were not checked: `ρ_*(E_1^a E_2^{p−a}) = (−1)^{p−1}[Z]` for mixed exponents (0923 `:38`),
   the strict-transform pushforward for `D_i` (`:43`), and the blindness of the pure terms (`:37`).
2. HODGE-STRENGTH, OPEN (unchanged, W12 item 2): for every smooth projective `X`, every `p`, and every detector `q` with `q(α) ≠ 0`
   for some rational Hodge class `α` at `(X,p)`, exhibit a codimension-`p` prime `Z ⊂ X` with `q([Z]) ≠ 0`. The identities I–III
   only turn such a `Z` into a reading `(2^p−2)·q([Z]) ≠ 0`; they add no strength and remove none (BRIEF F1).
3. Paper proofs above are not formalised; the Lean statements of I–III remain W06's uncompiled `GLMS37W06.lean` (ABSTRACT-LEAN-UNCHECKED).
