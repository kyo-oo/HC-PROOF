# W13 — Handle excess and singular contacts (B.13)  (GLM session 037)
## Assignment
Task B.13: separate the arithmetic of DOT's excess identity `Q(J1J2) = −(2^p − 2) q[Z]` from the geometry
(derivative-relation incidence, rank strata); files `gst-auto-runs/2027-01-01-0953-ist.md` §5, `-0923-ist.md` §2,
`-1023-ist.md`; slice audit S21.
## Answer in one sentence
The excess at a SUPPLIED common component `Z` only multiplies the reading of `[Z]` by `2^p − 2`
(positive for `p ≥ 2`), so the product phase is nonzero exactly when `q([Z]) ≠ 0` — it neither creates a
component nor changes which classes are visible, and the singular-contact (derivative rank) conditions are
necessary conditions on a supplied component, not a source.  Label: `REDUCED` (arithmetic core:
`ABSTRACT-LEAN-UNCHECKED`, `GLMProposed/GLMS37W13.lean`; geometry: paper-level, `OPEN` as a source).

## Exact statements relied on (file:line, quoted)
- `2027-01-01-0923-ist.md:37-38`: "take two groups of p general sections of I_Z(dH), defining J_1,J_2 each regular
  complete cut codim p ... Individual E_i^p pushes (−1)^(p−1)[Y_i]=(−1)^(p−1)d^pH^p, so blind. Common support
  outside Z ≤0-dimensional ... At generic smooth Z, each normal derivative is full p rank, hence J_i=m_{η_Z} by
  Nakayama. Thus EVERY mixed exponent 1≤a≤p−1 on common graph pushes ρ_*(E_1^a E_2^(p−a))=(−1)^(p−1)[Z]."
- `0923-ist.md:39-41`: "Actual composite **single product phase** / Q(J_1J_2)=−(2^p−2) q([Z]). / This covers ALL
  existing genuine p-prime classes, including singular Z, from individually primitive-blind complete cuts. It is
  a source-range theorem ...; does not select target-bearing Z for arbitrary α. Need actual two-cut family whose
  shared support detects q."
- `0923-ist.md:75`: "At common reduced factors test actual local conormal rank p of BOTH cut banks (Nakayama
  J_i=m), exact product phase −(2^p−2)q(sum closures). Nonreduced use §2 actual local mixed weights ... This is a
  finite executable test per degree, no class inference from finite matrix rank."
- `0953-ist.md:50` (§3 "Bounded real prime presentation gives exact row-degree bridge"; NB the brief's pointer
  "`1023-ist.md` §3" is off — the passage is in 0953 §3, and the 1023 occurrence is at `:27`, §2):
  "Two general p-row degree-D banks regular, joint residual outside Z dim≤0, η_Z ideals maximal, Q(J1J2)=−(2^p−2)q[Z]."
- `1023-ist.md:27`: "Both row banks generic conormal rank p on selected reduced shared primes ⇒ 0923
  Q(product)=−(2^p−2)Σ q[W]; if not use authentic mixed Hilbert–Samuel weights stratified ... Does NOT prove some
  degree succeeds for arbitrary α".
- `0953-ist.md:76` (§5, paragraph 1): "For common W with q≠0, any nonzero subspace V' of actual equal-degree row
  space ... MUST have derivative-relation incidence on W dominating P(V'): otherwise a genuine containing
  hypersurface smooth along W, compact-support ambient comparison kills q. Rank strata S_r of actual V' derivative
  rank r; incidence fibers P^(m−r−1), so some r<m must have dim S_r≥r. Holds every sub-bank, singular W using
  derivative ranks. Smooth W, globally generated normal Q=N*⊗L rank p, relation map W→Grassmann(C−p,C) image
  dimension MUST p (otherwise top c_p zero). Generic section has N=∫_W c_p(Q)>0 actual simple zeros ... Necessary
  exact joint destruction geometry on existing W, not source selection."
- `0953-ist.md:78`: "Component-preserving smooth moves cannot create target. All these are honest conditional
  acquisition gates."

## Result
**1. Where the coefficient comes from (paper-level reading of 0923:38).** On the common graph the product phase is
`(E₁ + E₂)^p = ∑_{a=0}^{p} C(p,a) E₁^a E₂^(p−a)`. The two pure terms (`a = 0`, `a = p`) push to multiples of
`d^p H^p`, blind for every detector `q` with `q(H^p) = 0`. Each of the `p − 1` mixed terms pushes to `(−1)^(p−1)[Z]`.
Hence the reading of the product is `(−1)^(p−1) · (∑_{a=1}^{p−1} C(p,a)) · q([Z])`, and
`∑_{a=1}^{p−1} C(p,a) = 2^p − 2` because the full binomial sum is `2^p` and the pure terms contribute `1 + 1`.
So the "excess coefficient" is `2^p − 2`. Remark: with the orientation of 0923:38 the sign is `(−1)^(p−1)`; DOT's
displayed `−` agrees with it for even `p` and differs by a sign for odd `p`. This is a convention of the pairing `Q`
and is immaterial: everything below uses only that the coefficient is a NONZERO integer.

**2. What is arithmetic (now Lean, unchecked).** Over ℕ, for `1 ≤ p`:
`2^p = 2 + ∑_{j ∈ Ico 1 p} C(p,j)` (`two_pow_sub_two`), equivalently `2^p − 2 = ∑_{j ∈ Ico 1 p} C(p,j)`
(`excess_sum`); over ℤ: `(2:ℤ)^p − 2 = ∑_{j ∈ Ico 1 p} (C(p,j) : ℤ)` (`excess_coeff`);
for `2 ≤ p`: `0 < 2^p − 2` (`excess_coeff_pos`, via the term `j = 1`, which is `p`).
Proof of the binomial sum: induction on `p` with Pascal's rule `C(p+1, i+1) = C(p,i) + C(p,i+1)`; the two
"halves" `∑_{i<p} C(p,i)` and `∑_{i<p} C(p,i+1)` each equal `2^p − 1` by the induction hypothesis.

**3. Reading of the excess (Lean, unchecked).** For a ℚ-vector space `F`, a detector `q : F →ₗ[ℚ] ℚ`, a class
`v : F` and `p ≥ 2`:
- `q((2^p − 2) • v) = (2^p − 2) * q v`  (`reading_of_excess`);
- `q v ≠ 0 → q((2^p − 2) • v) ≠ 0`  (`reading_of_excess_ne_zero`);
- `q((2^p − 2) • v) ≠ 0 ↔ q v ≠ 0`  (`reading_visibility_iff`) — visibility is EXACTLY preserved;
- with DOT's sign: `q v ≠ 0 → q((−(2^p − 2)) • v) ≠ 0`  (`reading_of_neg_excess_ne_zero`).

**4. What is geometry (not formalised; paper-level, DOT's conditional statements).**
(a) The pushforward identities for `ρ_*(E₁^a E₂^(p−a))` need: an integral codimension-`p` prime `Z` (possibly
singular), `d ≫ 0` with `I_Z(dH)` generated, two banks of `p` general sections, common support `Z ∪` (finite set),
and at the generic smooth point of `Z` full rank `p` of each bank's normal derivative (Nakayama ⇒ `J_i = m_{η_Z}`).
(b) §5 derivative-relation incidence, rank strata `S_r` with `dim S_r ≥ r`, the relation map to the Grassmannian
having `p`-dimensional image, `N = ∫_W c_p(Q) > 0`, joint rank-loss counts — all are NECESSARY conditions on an
ALREADY SUPPLIED q-visible `W`. DOT's own summary: "Necessary exact joint destruction geometry on existing W, not
source selection", "honest conditional acquisition gates".

**5. Status of B.13: `REDUCED`.** To the statement: *for a supplied `Z` and detector `q`, the two-bank product
phase reads `±(2^p − 2) · q([Z])` with `2^p − 2 > 0`; hence it is nonzero iff `q([Z]) ≠ 0`.* Its arithmetic part is
items 2–3 (`ABSTRACT-LEAN-UNCHECKED`); its geometric part (item 4a) is not in Lean. Consequences, each quoted from
DOT or immediate: the excess does not create `Z` ("does not select target-bearing Z for arbitrary α"); it does not
make a blind `Z` visible (1023:71: "if all blind, all signed W blind regardless coefficients"); it changes no
visibility class (item 3). Singular contacts are a test one runs on a component one already has (0923:75: "a finite
executable test per degree, no class inference from finite matrix rank").

## Lean file
`GLMProposed/GLMS37W13.lean` (142 lines, `import Mathlib`, no repo imports) — label `ABSTRACT-LEAN-UNCHECKED`
(never compiled: no toolchain in the sandbox). Theorems: `binomial_sum_two_pow`, `range_eq_insert_Ico`,
`two_pow_sub_two`, `excess_sum`, `excess_coeff`, `excess_coeff_pos`, `reading_of_excess`,
`reading_of_excess_ne_zero`, `reading_visibility_iff`, `reading_of_neg_excess_ne_zero`; `#print axioms` for each
(expected: `[propext, Classical.choice, Quot.sound]` or a subset; `norm_num`/`omega` add no axioms).
Identifier verification: grep-verified in owner `.lean` files: `Finset.sum_range_succ`, `Finset.sum_range_succ'`,
`Finset.sum_congr`, `Finset.sum_add_distrib`, `Finset.insert`, `Finset.sum_insert`, `Finset.ext`, `Finset.mem_range`,
`Finset.mem_insert`, `Finset.single_le_sum`, `Nat.choose_succ_succ`, `Nat.choose_one_right`, `Nat.choose_zero_right`,
`Nat.pow_succ`, `Nat.zero_le`, `Nat.cast_pow`, `Nat.cast_sub`, `Nat.cast_sum`, `Nat.cast_ne_zero`, `neg_ne_zero`,
`mul_ne_zero`, `map_nsmul`, `map_zsmul`, `nsmul_eq_mul`, `zsmul_eq_mul`. Docs-verified (mathlib4_docs,
`Mathlib/Data/Nat/Choose/Basic.html`): `Nat.choose_self` (`@[simp]`, `n.choose n = 1`).
NOT verified (docs page truncated, absent from owner files; standard Mathlib): `Finset.mem_Ico`
(`a ∈ Ico m n ↔ m ≤ a ∧ a < n`) — used in `range_eq_insert_Ico`, `two_pow_sub_two`, `excess_coeff_pos`.
Likely fix points if CI is red: the exact shape of `Finset.sum_range_succ'` (owner usage `GSTNativeResidueSection.lean:84`
supports the form `f 0 + ∑_{i<n} f (i+1)`); the order of factors after `nsmul_eq_mul` / `zsmul_eq_mul` (handled by
`mul_comm` / `first`); the `rfl` step of `excess_coeff` (defeq `(2:ℤ) = ((2:ℕ):ℤ)` by instance unfolding).

## Places that supply the wanted cycle under another name
- `0923-ist.md:41` — supplies a RANGE theorem: every existing genuine `p`-prime class (singular included) is read by
  some two-cut product phase. It presupposes `Z`; "Need actual two-cut family whose shared support detects q" is left.
- `0953-ist.md:76-78` — necessary rank/incidence conditions on an existing `W`; "not source selection".
- `1023-ist.md:27` — a per-degree constructible non-emptiness TEST for a q-visible shared bank; "Does NOT prove some
  degree succeeds for arbitrary α".
- none found that returns, for arbitrary smooth projective `X`, a genuine codimension-`p` cycle `Z` with `q([Z]) ≠ 0`.

## Slice audit (S21: 7 modules, 2272 lines)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---:|---|---|---|
| GSTHodgeAssault | 499 | Finite GST wave lattice (`WaveCoef := WaveCell → ℤ`, 12 cells): `isHodgeClass p f` = support on the `(p,p)` cell; `hodge_conjecture` (p < 3): diagonal coefficients are `z • cycleClass p` | No | The names `hodge_conjecture`, `the_hodge_assault` are about a finite lattice, not `codimensionCycles V.X p` or `HodgeBigradedBettiData`; bound `p < 3`; "cycle class" is the lattice monomial `H^p ⌣ V^p` |
| GSTClassicalHodgeProjectiveSeparatorKrull | 131 | Krull principal ideal theorem in Mathlib: in `pointQuotient n x` the separator class is a unit or spans a height-one ideal; minimal primes over it have height 1 | No | Genuine Mathlib content; but "local algebraic bridge" only — no Hodge data, no cycle class; relies on `noncomputable def` domain/Noetherian instances |
| GSTClayOfficial | 287 | ℚ-rationalisation of the lattice statement (`RatCoef`, `ratCycleClass`), `clay_hodge_conjecture` (p < 3) | No | Same finite-lattice caveat; "official Clay statement" heading overstates scope |
| GSTHodgeAssaultV2 | 199 | All-weight lattice classification: `cycleClass_zero_of_three_le`, `hodge_class_zero_of_three_le`, pure-Hodge expansion | No | Header itself says "No claim about arbitrary external varieties is made here" |
| GSTClassicalHodgePointClosurePrincipalCut | 185 | Constructs the closure of a point of `projectiveSpace n` as a closed subscheme and a principal cut inside it; Noetherian instances; `point_closure_principal_cut_crown` | No | Header: "No Hodge data or cycle-class map is used"; `noncomputable def` instances |
| GSTClayOfficialV2 | 255 | ℚ-rationalised all-weight lattice classification (`rational_hodge_class_all_rational_weights`) | No | Same finite-lattice caveat |
| GSTTransferBridge | 716 | Ring-level "export" of the lattice cohomology to `ClRing` (functions on `Fin 12`), cup-product identities, `transfer_hodge_iff`, `the_transfer_bridge` | No | "Transfer" is a bijection of finite rings, not a transfer of cycles between varieties; the only `sorry` text (line 85) is a comment ("the sorryAx audit passes") |
Grep: none of the 7 modules mentions `codimensionCycles`, `HodgeBigradedBettiData`, `ChartHodgeStatement`, `GSTHypothesis`,
`NativeGSTSingleFoldOrbitLaw`, `RealizedCorrespondenceKrylovCertificate`, `rationalHodgeSubspace`, `ClassicalG0Inputs`.
Importers: `HCProof.lean` (assault, Clay, transfer, V2 modules); `GSTClassicalHodgeSingleSheetCrown` (AssaultV2);
`GSTClassicalHodgeProjectiveSeparatorHeightOne` (SeparatorKrull); five `GSTClassicalHodge*` modules (PointClosurePrincipalCut).

## What remains
The surviving statement, with every quantifier (unchanged by B.13; `OPEN`, and `HODGE-STRENGTH` by fact F1):
for every smooth projective complex scheme `X` (given as some `V.X`), every `p ≥ 1`, every rational Hodge class
`α ∈ H^{2p}(X, ℚ) ∩ H^{p,p}(X)` and every detector `q : H^{2p}(X, ℚ) →ₗ[ℚ] ℚ` with `q α ≠ 0`, there exist an
integral codimension-`p` prime `Z ⊂ X` (possibly singular) and two banks of `p` sections of `I_Z(dH)` whose product
phase satisfies `Q(J₁J₂) ≠ 0`. The excess identity reduces this to: `∃ Z` integral of codimension `p` on `X` with
`q([Z]) ≠ 0`. Neither the excess nor the singular-contact conditions produce such a `Z` on arbitrary `X`; DOT's
`0953` §4 shows no degree cutoff supplies it from Hilbert/rank data alone.
