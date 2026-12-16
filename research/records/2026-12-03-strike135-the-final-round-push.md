# Strike 135 — THE FINAL-ROUND PUSH: SEEDS GREEN (the eleventh repair) + the primality lane's phantom-trigger root cause + §1-CORE

**Date**: 2026-12-03 (the final round)
**Branch tip**: `a70d0673`
**Lane verdicts**: `GST Quadric Seeds` GREEN run `47077434022` at `ff5a314`; `GST Hyperbolic Primality` repair-5 + §1-CORE pushed at `a70d0673` (CI pending — the lane NOW triggers; see the root cause).

## THE SEEDS KILL (repair 11 — the closure of the 11-repair war)

The last seam (`simp only [CodimensionPoint, Subtype.mk.injEq] at heq` made no progress):
`CodimensionPoint` is an **abbrev** (GSTNativeCodimensionCyclePresentation.lean:33) —
the simp-unfold is a no-op and `Subtype.mk.injEq`'s keyed match dies on the abbrev head.
**THE KILL**: no simp at all — `congrArg Subtype.val heq` crosses the abbrev at pure defeq
(the same projection-congruence pattern as the corpus's own green `congrArg Fin.val`),
and `quadricRulingPointA_ne_quadricRulingPointB m` consumes the val-equality directly.

**CONSEQUENCE**: `quadricRulingSeedA/B`, `quadricRulingSeedA/B_ne_zero`, and
`quadricRulingSeeds_independent` are kernel-stamped GREEN — the
**(Z_A, Z_B, hZAB) plug-in gate of `quadric_world_hodge_closure` is DISCHARGED at the
source level** (GSTQuadricSeeds.lean:483).

## THE PRIMALITY PHANTOM-TRIGGER (the root cause of the silent CI)

The `gst-hyperbolic-primality.yml` lane's `paths:` filter did **NOT contain
`GSTHyperbolicPrimality.lean` itself**. Every earlier "repair" that appeared to run did so
only because those commits also touched `GSTQuadricSeeds.lean` (in the filter). The
`b64630a5` push (repair 5) touched only the primality file — **the lane never triggered**
— the run list was read as "pending" for ~20 minutes before the filter was caught.
**LAW RECORDED**: every new lane's `paths:` filter MUST contain its own target file.
(The fix commit itself triggers the run — the workflow file is in its own filter.)

## The primality repair chain this round (4 errors → 0 errors + §1)

* **64** (`quadPairExp_head` omega-blind to `Fin.castLE`): the inline `have hc := rfl`
  atom-bridge — omega consumed.
* **107** (`rw [if_neg had, ...]`): hkey's tail-ite carries the pair-term FIRST —
  `Ne.symm had`.
* **123** (`h0`'s `rfl` mvar-soup): `Finsupp.sum_add_index'`'s g is ONE-ARG while the
  goal's summand `fun _ e => e` is TWO-ARG — the h0 was a 2-binder lambda partially
  applied to one argument. **REBUILT** on the NON-primed `Finsupp.sum_add_index` +
  abstract-single summands (`hsingle : ∀ a, (single a 1).sum _ = 1`) — the wildcard
  patterns eat the `by omega` proof args that rw's keyed matching chokes on.
* **113/117** (the follow-on repairs from the same run's displays): the hac-contra
  ite-order flipped AGAIN (`Ne.symm hne`); `quadCastLE_val`'s `{m}` is implicit
  (auto-instantiation, the green 117-form).
* **125** (the binder-count law): `Finsupp.sum_add_index`'s REAL signature carries the
  support-membership binders — h0 needs `fun _ _ => rfl` (point + membership), hadd needs
  `fun _ _ _ _ => rfl` (point + membership + two coefficients) — the binder counts read
  directly off the error displays.

## §1-CORE (the generic Finsupp layer of the coefficient bookkeeping)

`quadCastLE_inj` (head-cast injectivity), `quadPairExp_ne_zero` (head-reading route),
`two_single_sub` / `single_le_two_single` / `single_not_le_two_single` — **the generic
layer with `h t k` ABSTRACT and the sum CARRIED BY HYPOTHESIS** (`hsum : f = single h 1 +
single t 1`), so term-unification assigns the points (the rw-keyed proof-arg plague never
fires) and the per-point proofs collapse to `if_pos/if_neg + omega`.

**§2 probes planted**: `#check @MvPolynomial.coeff_monomial_mul`,
`#check @MvPolynomial.monomial_mul_monomial`, `#check @Finsupp.le_def`,
`#check @Finsupp.sub_apply` — the CI's info output is the witness for the
antidiagonal-coefficient battle's exact Mathlib shapes.

## STATE

* SEEDS GREEN (`ff5a314`, run `47077434022`) — GATE (Z_A, Z_B, hZAB) discharged.
* ML-2 GREEN (`060ee7f`, run `47040791825`) — the nonvanishing engine.
* W-links GREEN (`9114125`) — the involution carrier.
* PRIMALITY: repair-5 + §1-CORE at `a70d0673` — CI pending (the lane now triggers).
* **NEXT**: the §1 verdict → the antidiagonal-coefficient theorem (with the probe
  shapes) → §2-§4 (the no-squares law + the second-pair kill) → the truncation tower
  (GSTQuadricTruncationTower) → the Z-family assembly → GATE A's honest space → the
  three-gate convergence on `quadric_world_hodge_closure`.

## The gate ledger (the six frozen plug-ins of GSTQuadricHodgeData.lean:972)

| Gate | Status | Source |
|------|--------|--------|
| `A : AnalytificationData` | OPEN (critical path) | needs the honest space + pointsEquiv (strike 129's green points-gate is the half) |
| `κ + hκne + hmono₀` | OPEN | ML-2 engine green; needs the quadric-space homology nontriviality |
| `α β + hαβ` | OPEN (near) | seeds green + scaffold's `independent_iff_pair_readings` green — the classes via cycle-class |
| `Z + hZne` | OPEN | the truncation tower (primality keystone in battle) |
| `Z_A Z_B hZAB` | **DISCHARGED** | SEEDS GREEN (`ff5a314`) |
| `W + W_hodge + hconj` | OPEN | the σ involution green; the realized-word assembly from the finite-line template |

## The probe-harvest methodology (the round's engine)

The **#check-probe pattern**: embed `#check @Mathlib.lemma` lines in the lane's
file — the CI's info output reveals the EXACT Mathlib signatures — then write the
next slice against the revealed shapes. This round's harvest:
`coeff_monomial_mul : coeff (s + m) (monomial s r * p) = r * coeff m p`
(subtraction-free!), `coeff_monomial : coeff m (monomial n a) = if n = m then a else 0`
(monomial-first ite), `coeff_X : coeff m (X i) = if single i 1 = m then 1 else 0`
(single-first ite), `coeff_mul : coeff n (p * q) = ∑ x ∈ antidiagonal n, coeff x.1 p * coeff x.2 q`.
`MvPolynomial.monomial_mul_monomial` confirmed DEAD (probe-caught).

## The ite-order law (this Mathlib's `Finsupp.single_apply`)

`(single h 1) x = if h = x then 1 else 0` — the SINGLE'S POINT FIRST. Every
generic-layer if-argument was order-flipped; the fix: `Ne.symm`/`hx.symm` on the
condition arguments.

## Round's pushes (chronological)

* `ff5a314` — SEEDS repair 11 → **GREEN** (GATE Z_A/Z_B/hZAB discharged) + PRIMALITY repair 4.
* `b64630a` — PRIMALITY repair 5 (never ran — the phantom-trigger).
* `a70d067` — the lane-paths ROOT CAUSE + §1-CORE + probes → RED (4 errors: the stray-docstring syntax, the ite-order flips, the dead probe).
* `a627fc46` — §1-repair → RED (one stray-docstring syntax error only; the probes delivered).
* `691888f` — the syntax-fix + §2-MAIN (the antidiagonal coefficient theorem) — **CI PENDING**.

## THE ROUND'S FINAL VERDICTS

* **SEEDS GREEN** — `ff5a314`, run `47077434022` — GATE (Z_A, Z_B, hZAB) DISCHARGED.
* **PRIMALITY GREEN** — `c2b3eaea`, run `47089262481` — the complete §0-§3 coefficient bookkeeping:
  * §0: paired exponents + val-facts + head/tail bounds + distinctness + **INJECTIVITY** + degree-two sum.
  * §1: `quadCastLE_inj` + `quadPairExp_ne_zero` + the generic Finsupp layer (`single_le_two_single`, `single_not_le_two_single`).
  * §2: **`quadPairExp_coeff_pair`** — the antidiagonal product's coefficient (self-reading through the subtraction-free `coeff_monomial_mul` chain; foreign-reading through the antidiagonal sum — both factors nonzero forces the pair-equality, the injectivity forbids it).
  * §3: **`quadricForm_coeff_pair`** — the form reads ONE at every paired exponent (the `lcoeff_apply` bridge + `map_sum` + the composed congruence + the indicator-sum collapse).

## The round's elaborator laws (banked)

1. **THE PHANTOM-TRIGGER LAW**: every lane's `paths:` filter must contain its own target file.
2. **THE lcoeff-R LAW**: `lcoeff`'s first explicit arg is the RING: `↑(lcoeff ℂ d)`.
3. **THE ite-ORDER LAW**: `Finsupp.single_apply`'s ite is single-point-first (`if h = x`).
4. **THE COMPOSED-CONGRUENCE LAW**: when `map_sum` leaves a coe-spelling that a later rw's pattern can't match, do the whole chain INSIDE one `Finset.sum_congr` application — pure defeq unification, zero keyed matching.
5. **THE PROBE-HARVEST METHODOLOGY**: `#check`-probes in the lane file → the CI info-output reveals the exact Mathlib signatures → the next slice writes against the revealed shapes.

## NEXT (the mapped path)

§3-squares (the no-squares law: the form's coefficient at every square exponent is zero — the antidiagonal technique applies: the only decompositions of `single j 2` die against head ≠ tail), §4 (the second-pair kill), §5 (irreducible → prime), the truncation tower, the Z-family, GATE A, the convergence.
