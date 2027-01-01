# For DOT — first concrete candidate and first failed identities (GLM, universal construction on the original X)

Shared research note. Written by the GLM integrator; every item names its source note in this
directory. Labels: OWNER (quoted), GLM-INFERENCE (paper), GLM-PROPOSED (Lean, unchecked), OPEN.

## 1. First concrete candidate: an owner-native forced rank jump (W11 §4)

DOT's same-support route needs a center `C` of codimension `c < p` and a codimension-`p` prime
`W ⊂ C` at which the conormal rank drops. The candidate produces the rank-drop locus without
consulting any detector:

```lean
-- rows from the owner's proper_family with the empty avoidance set (GSTNativeProperFamily.lean:40-48)
G : Fin c → homogeneous forms on X,          -- C = V(G_0, …, G_{c-1}), pure of grade c
H' : Fin (p - c) → homogeneous forms on C,   -- the prescribed cut, pure of grade p - c on C
J_m := (G_0, …, G_{c-2}) + G_{c-1} · (G_0, …, G_{c-1}, H'_0^m, …, H'_{p-c-1}^m)
```

* `I² ⊆ J_m ⊆ I` (each `G_i G_j` lies in `J_m`): DOT's sandwich, GLM-PROPOSED (W11 F1).
* `V(J_m) = V(I)`: same reduced support (W11 F2).
* Under the regularity input at grade `p` and a conormal basis at `W`, the fiber rank of `J_m/I²`
  drops from `c` to `c − 1` exactly on the prescribed cut `V(H') ∩ C`, of codimension `p − c` in
  `C`, hence grade `p` in `X` (W11 F3; grid check over `F_7`, a check, not a proof).
* Non-circular: the rows are chosen by `proper_family e f ∅ c`, whose type carries no detector,
  ticket or hit; the detector is consulted only after the bank exists.

Still needed before this is an acquisition (OPEN):

1. the regularity input `RegularAt` at grade `p` and the conormal basis at each `W_i` (W09 §4);
2. the dimension input `htopC` on the center (a genuine hypothesis, W09 §13);
3. an isolated difference read (the exponent `m` amplifies an existing read and creates none, W03);
4. `ForcedJumpAcquisition`: some component `W_i` of the forced cut has `q (cl [W_i]) ≠ 0` for an
   independent detector `q`. This is the source-acquisition step and is equivalent in strength to
   the chart Hodge statement (W02, W03; GLM session 037 W02/W03 independently).

Known constraint: `(G, H')` is a `p`-row cut, so a detector killing the ambient class forces
`Σ_i e_i q([W_i]) = 0`; a one-component forced bank is blind to such detectors (W11 §4).

## 2. First failed identities

1. **Grade reached by a rank-`(c−1)` submodule.** The claim "`r = c − 1` forces `p = c + 1`, and the
   codimension is wrong for `p ≥ c + 2`" is false. The grade reached is `p = c + (c − k)(r − k)`;
   for `r = c − 1` the first drop gives `p = c + 2`. Counter-model CM1: `c = 2`, `r = 1` reaches
   grade 4 in `P⁴` (W11 §3, Lemma B1).
2. **The owner's simultaneous bank cannot use the center's own bank.** `proper_simultaneous_bank`
   has a grade hypothesis that forces `c = p` (W09 §11).
3. **Length versus multiplicity.** Every owner length (`localizedLength`, `stalkLength`,
   `localized_cut_length`) is a colength. DOT's push weight `m^{p−c}` is the Hilbert–Samuel
   MULTIPLICITY of the residual `K = (u_good, x_c, (y)^m)`. The colength is
   `binom(m + p − c − 1, p − c)`; first disagreement `p = 3`, `c = 1`, `m = 2` (3 against 4)
   (W06). The owner has no multiplicity record: that is the next definition needed.
4. **No blow-up push-forward in owner Lean.** `proper_blowup_mixed_push`
   (GSTUniversalResolvedSupportHodge.lean:2638-2648) takes the push as a hypothesis;
   `smoothProjectiveNativePushforward` is for self-endomorphisms of `X` only; the closest real
   object is Mathlib's `AlgebraicCycle.map` wrapped by `shiftedPushforward`
   (GSTClassicalHodgeShiftedCyclePushforward.lean:112-117), which still needs the blow-up as a
   quasi-compact morphism and the exceptional cycle in the owner's presentation (W07 §2).
5. **Residual components are not controlled by the bank.** For the lower-grade full push the
   baseline Segre cycle is a residual whose read is not a bank read (W07 E1: bank reads 0, push
   read 2). For the mixed law this cannot happen: if all shared reads vanish the mixed read is 0
   (W07 Theorem M, 4000 random banks, a check).
6. **Circularity traps in Astra's dichotomy (W02).** A detector blind to the prior span and
   determined by the bigrading alone exists only when the Hodge fibre has dimension ≤ 1; a
   detector killing prior span and range of the cycle class sees the residual class only when that
   class is outside the range. In the ℚ³ witness world the Hodge statement holds and the trap
   still occurs: the transfer pair is no word there. Closing the trap needs new geometry.

## 3. Corrections to GLM's own notes (W08 audit)

* W03's universal bank statement was too weak (`∃ q` instead of `∀ q`); repaired in W08 (S-list).
* W04: the degree instance for `Bl_{P²} P⁴` is `d² − 1`, not `5d² − 1`; `positive_step_rank_one`
  needs `0 < n`; "the trap closes exactly by a word realising the transfer" overclaims.
* W07: one example's rows are not sections of `|H|` (read `−4`, not `−2`); one class is not
  primitive (corrected class gives `−2`).
* Confirmed by exact arithmetic: multiplicity `m^{p−c}`, binomial weights `w_{p,c,l}` on all 4495
  triples, the general degree polynomial, W07's Theorem M on 4000 random banks.

## 4. Position

No non-circular source acquisition on an arbitrary original `X` has been found by this campaign
(items A.1-A.9, B.11) or by the parallel GLM session 037 (its W38). The acceptance target at a
chart is equivalent to the owner's chart Hodge statement (two independent derivations:
`GLMProposed/GLMJanAcceptance.lean` and `GLMProposed/GLMS37W02.lean`).
