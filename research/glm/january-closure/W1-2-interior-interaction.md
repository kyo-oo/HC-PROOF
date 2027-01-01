# W1-2 — The interacting interior of the centered patch: exact algebra, ideal coherence, local multiplicities

GLM-PROPOSED (January closure, Wave 1, worker 2). Companion Lean: `GLMProposed/GLMJanW12.lean`
(Mathlib-only, unchecked; its header says so). Base: HEAD 4b21d8a4 (merges cf52e068). Astra PR5 read at
b846cf3a via `git show` (not merged: `git merge-base --is-ancestor` says no). Mathlib names checked against
the v4.33.0-rc2 tarball. Exact recomputation: standalone `python3 -I` with sympy, 131 checks, 0 failures
(recipe in (b); scratch script not in the repo). No Lean was run.

## 0. Answer to (e), first

* In the pinned Lean there is no support element "C". The interior is the ring element `a*b*f*g : R`
  (`GSTNativeCenteredPatchBirth.lean:16`, `centered_eq`), the product of the two incoming jet functions
  `f g : R`. "C" is the third prescribed evaluation `ev 2 : R →+* K` (line 56), equivalently the ideal
  `RingHom.ker (ev 2) : Ideal R`. The carrier is the abstract `R` with `[CommRing R]` (line 9). No scheme,
  ideal sheaf, `globalCut`, `cutIdeal` or `Masks` occurs in the file; nothing imports it (checked:
  `git grep -l GSTNativeCenteredPatchBirth HEAD -- '*.lean'` returns only the file itself).
* `RingHom.ker (ev 2)` is a MAXIMAL ideal with residue field `K` (GLMJanW12 `mark_isMaximal`, from
  `RingHom.ker_isMaximal_of_surjective`): the marks are closed `K`-points of `Spec R`, in every
  characteristic and for every `m`. This is forced by `hc : ∀ i x, ev i (c x) = x`.
* So the interior is an algebraic combination of the two incoming patches on a chart ring. Its
  nonvanishing set restricted to the three marks is exactly the overlap `{C} = supp(f) ∩ supp(g)`
  (checked in the product ring). It is a genuinely NEW selected subset (`{C}` is not a union of
  `{L}` and `{R}`), but not a new point of anything.
* Whether it is a mask of a cut ideal `J` on the same ring is NOT decided by the jets. It is false in
  general (counter-instance in §F with all arithmetic shown) and true under two explicit hypotheses
  (H1)+(H2) (GLMJanW12 `cut_eq_inf_marks`, `interior_is_cut_mask`, `jet_masks`).

## (a) Exact Lean, with every hypothesis

`GSTNativeCenteredPatchBirth.lean:9` `variable {R K : Type*} [CommRing R] [Field K]`; `:11`
```lean
def sectionAt (H f g a b : R) : R := H+a*f+b*g+a*b*f*g
```
`:16-18`
```lean
theorem centered_eq (H f g a b : R) : centered H f g a b = a*b*f*g := by
  unfold centered sectionAt
  ring
```
`:56-70` (hypotheses: three evaluations to one field; one common ring section `c`; pairwise separation; any `m`):
```lean
theorem exact_interaction (ev : Fin 3 → R →+* K) (c : K →+* R)
    (hc : ∀ i x, ev i (c x)=x)
    (hsep : ∀ i j, i≠j → ∃ v:R, ev i v≠ev j v)
    (m : Nat) :
    ∃ f g:R, ∀ H a b:R,
      sectionAt H f g a b-(H+a) ∈ (RingHom.ker (ev 0))^m ∧
      sectionAt H f g a b-(H+b) ∈ (RingHom.ker (ev 1))^m ∧
      sectionAt H f g a b-(H+a+b+a*b) ∈ (RingHom.ker (ev 2))^m := by
  classical
  obtain ⟨f,hf⟩:=exact_evaluated_jets ev c hc hsep m (fun i=>if i=1 then 0 else 1)
  obtain ⟨g,hg⟩:=exact_evaluated_jets ev c hc hsep m (fun i=>if i=0 then 0 else 1)
  refine ⟨f,g,fun H a b=>⟨?_,?_,?_⟩]
  · exact incoming_left _ m H f g a b (by simpa using hf 0) (by simpa using hg 0)
  · exact incoming_right _ m H f g a b (by simpa using hf 1) (by simpa using hg 1)
  · exact interior _ m H f g a b (by simpa using hf 2) (by simpa using hg 2)
```
`:73-79` and `:81-103` (same four hypotheses; note the conclusion for `ev 2` is `sevenReturn - 14 ∈ ker^m`,
i.e. a VALUE, not membership):
```lean
def sevenReturn (H f g : R) : R :=
  4*centered H f g 2 1 + 3*centered H f g 1 2
theorem sevenReturn_eq (H f g : R) : sevenReturn H f g = 14*f*g := by
  unfold sevenReturn
  rw [centered_eq,centered_eq]
  ring
theorem sevenReturn_jets (ev : Fin 3 → R →+* K) (c : K →+* R)
    (hc : ∀ i x,ev i (c x)=x)
    (hsep : ∀ i j,i≠j→∃ v:R,ev i v≠ev j v)
    (m : Nat) :
    ∃ f g:R, ∀ H:R,
      sevenReturn H f g ∈ (RingHom.ker (ev 0))^m ∧
      sevenReturn H f g ∈ (RingHom.ker (ev 1))^m ∧
      sevenReturn H f g - 14 ∈ (RingHom.ker (ev 2))^m := by
```
The jet supplier is `GSTNativeMarkedFiniteJet.lean:49-59` `exact_evaluated_jets` (same `ev c hc hsep`, any
`m`, any prescribed `f : I → R`), built from `wave m u = 1-(1-u^m)^m` (`:9`), `wave_zero` (`:11`), `wave_one`
(`:16`), and `GSTNativeMarkedFirstJet.lean:53-76` `normalized_separators` (the only place `hsep` is used:
`w i j := (v - c (ev j v))*c ((ev i v-ev j v)⁻¹)` for `i ≠ j`, `u i := ∏ j, w i j`).

Observations (GLM-PROPOSED, proved in GLMJanW12 §D):
* `hsep` ⟺ `∀ i ≠ j, ker (ev i) ≠ ker (ev j)` (`separation_iff_distinct`). So `hsep` is exactly the `sep`
  clause of PR5's `exact_masks` (PR5 `GSTAstraProjection.lean:207`), because the mark ideals are maximal.
* `m = 0` is allowed and vacuous (`P^0 = ⊤`). Everything below needs `1 ≤ m` for a VALUE statement.
* `sevenReturn_jets` is true in every characteristic, but "reads 14 at C" needs `(14 : K) ≠ 0`
  (`fourteen_live`). In char 2 or 7, `14 = 0` and the scaled section is not live at C (checked over 𝔽₇).
  PR5 assumes `[CharZero L]`, so this only matters if the owner regenerates the construction elsewhere.

## (b) Exact recomputation, compared with Lean

Recipe (mirrors the Lean line by line): marks `(L,R,C) = (0,1,2)` in `ℚ[x]`, `v = x`,
`u i = ∏_{j≠i} (x-j)/(i-j)` (`normalized_separators`), `wave m u = 1-(1-u^m)^m`,
`f = wave m (u 0) + wave m (u 2)`, `g = wave m (u 1) + wave m (u 2)` (`exact_jets` with `f = (1,0,1)`,
`g = (0,1,1)`), `sectionAt`, `centered`, `sevenReturn` as in the Lean; orders by exact division by `(x-c)`.

Smallest instance `R = ℚ³`, `ev i` = projection, `c x = (x,x,x)`, `H = (7,-3,5)`, `a = 2`, `b = 3`:
`f = (1,0,1)`, `g = (0,1,1)`, `fg = (0,0,1)`; reads `L = 9 = H+a`, `R = 0 = H+b`, `C = 16 = H+a+b+ab`;
`H_ab − H_a0 − H_0b + H_00 = (0,0,6) = ab·fg`; `sevenReturn = (0,0,14)`. Matches `centered_eq`,
`sevenReturn_eq`, `exact_interaction` exactly (not just modulo a power).

Polynomial instance (the actual Lean-constructed jets), `m = 1, 2, 3`:
| m | `f−1` at L, C | `f` at R | `g` at L | `g−1` at R, C | `14fg` at L, R | `14fg−14` at C | Lean |
|---|---|---|---|---|---|---|---|
| 1 | 1, 1 | 2 | 1 | 1, 1 | 1, 2 | 1 | all `≥ m` ✓ |
| 2 | 2, 2 | 2 | 2 | 2, 2 | 2, 2 | 2 | all `≥ m` ✓ |
| 3 | 3, 3 | 4 | 3 | 3, 3 | 3, 4 | 3 | all `≥ m` ✓ |
For six pairs `(a,b)` including `(2,1)`, `(1,2)`, `(0,0)`: all three memberships of `exact_interaction`
hold; `centered = a*b*f*g` holds as an identity of polynomials; `sevenReturn − 14 f g = 0` identically
(`sevenReturn_eq`). The orders are SHARP against the incoming jets: `ord_L(14fg) = ord_L(g)`,
`ord_R(14fg) = ord_R(f)` (GLMJanW12 `mul_mem_pow_iff_of_one`). For `m = 2`:
`f = −(x−1)²·S/8`, `g = −x²·T/16`, `S = x⁶−6x⁵+21x⁴−44x³+44x²−16x−8`,
`T = 17x⁶−132x⁵+390x⁴−516x³+217x²+144x−136`. The jets carry 12 off-mark zeros (`deg S = deg T = 6`);
the construction controls nothing away from the marks (used in §F).

The coefficient: `4·(2·1) + 3·(1·2) = 8 + 6 = 14 = 2·7` (`fourteen_coefficient`). The uncentered six-term
contrast has coefficient sum `4·(−1) + 3·(−1) = −7`, which is the `+7 P₀` baseline of the 23:53 note.
Wave-II table recomputed from `waves/GSTNCohomology.lean:104` (`W_i(R) = digit3(R,2i) − digit3(R,2i+1)`):
`mixed 1 2 2 = (0,−4,0)`, `mixed 2 1 2 = (0,3,1)`, `exterior 2 = (0,0,4)`, zero at `t = 0,1`; identical to
`GSTNativeWaveIIExteriorBirth.lean:9,10,13`. The ring identity `4·Δ₂₁+3·Δ₁₂ = 14 fg` and the wave identity
`4·mixed₂₁+3·mixed₁₂ = (0,0,4)` share the weights 4, 3 and the amplitudes (2,1),(1,2) BY CONSTRUCTION; they
are different objects (a section on `R` vs. an integer amplitude) and no separation of anything follows
from the coincidence.

Center: `sectionAt − (H + a + b + a*b) = a(f−1) + b(g−1) + ab(fg−1)` (`center_read`), so the additive model
`H + a + b` fails at C exactly when `a*b ∉ P_C^m` (`center_additive_iff`); checked for all six pairs.

## (c) Ideal-coherence receipt: what is proved and what is prose

PROVED in HEAD (`GSTNativeCenteredPatchBirth.lean`, direct Lean, axioms printed at `:105-107`):
* Same ring, same `f g`, same `m`, all three marks: `exact_interaction :56-70`, `sevenReturn_jets :81-103`.
  This is the "same ideal powers" receipt: three memberships in `(ker (ev i))^m` for ONE `m`.
* The interior is in the SAME powers as the incoming patches, sharply: `fg ∈ P^m ↔ g ∈ P^m` at a mark
  where `f` reads 1 (GLMJanW12 `mul_mem_pow_iff_of_one`; abstract, GLM-PROPOSED).
PROVED outside HEAD (PR5 b846cf3a, not merged), about the cut family and NOT about the interior:
`Masks J P` (`GSTAstraProjection.lean:199-203`), `exact_masks` (`:205-241`), `homogeneous_masks`
(`:255-319`), `finite_branch_bank` (`:334-413`). Their masks `u b` come from `clear_prime` (`:157-195`)
and satisfy `u b ∉ P b`, `u b * v ∈ J` for `v ∈ P b` (first order only).
PROSE ONLY (no Lean statement anywhere): every sentence identifying the interior `f g` with a mask of a
cut. The 23:53 note says "select L when a>0, R when b>0, C only when both are positive ... the centered
seven-return difference of resulting reduced cycles is 7[C]". That is a combinatorial fact about the
subset selection `T(a,b) = {L | a>0} ∪ {R | b>0} ∪ {C | a>0 ∧ b>0}`, which is the PR5 mask selection
with a nonlinear choice of `T`; it does not involve `exact_interaction` at all. No Lean file relates the
two constructions (no file imports `GSTNativeCenteredPatchBirth`; no file mentions `exact_interaction`).

GLM-PROPOSED receipts that make the prose precise (GLMJanW12 §D, §E, §F):
* Jet-level mask family `maskOf f g = (1−g, 1−f, f*g)`: `ev i (maskOf f g j) = δ_ij` (`maskOf_val`),
  `ev i (∑_{j∈T} maskOf j) = [i ∈ T]` (`mask_sum_val`), hence the `live` clause of PR5 `Masks:201`:
  `(∑_{j∈T} maskOf j) ∉ ker (ev i) ↔ i ∈ T` (`mask_sum_live`). Only first-order values are used, so it
  follows from the order-`m` receipts for `1 ≤ m` (`values_of_jets`).
* Cut-level coherence `cut_eq_inf_marks` (§E): for an ideal `J` of the SAME ring and maximal mark ideals
  `P b` with `J ≤ P b`, under
  (H1) `∀ Q ∈ J.minimalPrimes, ∃ b, Q = P b` and
  (H2) `∀ b, J.map (algebraMap R (Localization.AtPrime (P b))) = maximalIdeal (Localization.AtPrime (P b))`
  (the hypothesis of the owner's `GSTNativeLocalCutGeneration.localized_cut_length`, `:81-87`),
  one has `x ∈ J ↔ ∀ b, x ∈ P b`. Consequently `f*g*v ∈ J` for every `v ∈ ker (ev 2)` whenever
  `f ∈ ker (ev 1)` and `g ∈ ker (ev 0)` (`interior_is_cut_mask`), `fg ∉ ker (ev 2)` (`interior_not_in_center`),
  and the full `push` clause of `Masks:202` for the jet-derived family (`jet_masks`). First-order
  vanishing at the other marks suffices; the order-`m` receipts are not needed for the cut property.

## (d) Local multiplicity receipts

Owner lemmas (quoted, HEAD):
* `GSTNativeLocalCutGeneration.lean:81-87`
  `theorem localized_cut_length (J : Ideal A) (hJ : J.map (algebraMap A (R P)) = m P) : Module.length (R P) ((R P) ⧸ J.map (algebraMap A (R P))) = 1`
* `GSTNativeHomogeneousCutGeneration.lean:52-69` `actual_homogeneous_local_cut`: produces `F` with
  `P ∈ J.minimalPrimes ∧ J.map (algebraMap _ (Localization.AtPrime P)) = maximalIdeal (Localization.AtPrime P) ∧ Module.length (Localization.AtPrime P) ((Localization.AtPrime P) ⧸ J.map (algebraMap _ (Localization.AtPrime P))) = 1`;
  `actual_projective_sharp_cut` (`:114-136`) gives the same at a coheight-`p` point for smooth `X ⟶ Spec K`, `[CharZero K]`.
* PR5 `GSTAstraProjection.lean:369` `Module.length (Localization.AtPrime (Q b)) ((Localization.AtPrime (Q b)) ⧸ I) = 1`.

Recomputed (smallest instances):
* `localized_cut_length`: `A = k[x,y]`, `P = J = (x,y)`: `J.map = maximalIdeal`, quotient `k`, length 1. ✓
* Colength of the IDEAL POWERS that carry the interior: `k[x]_(x−c) / (x−c)^m` has length `m` for
  `m = 1,2,3,5` (chain `(x−c)^m < … < (x−c) < R`, `m` factors, each `≅ k`); `k[x,y]_(x,y)/(x,y)^m` has
  length `m(m+1)/2` (`m = 1,2,3` give `1,3,6`). So "interior ∈ P^m" is a receipt of local length `m`
  at a smooth curve point and `m(m+1)/2` at a smooth surface point, against the cut's length 1.
* `m = 2` jets: `colength (fg) in ℚ[x] = deg(fg) = 16 = 4` (on the marks: `2+2+0`) `+ 12` (off-mark).
  At `L`: `ord(a f) = 0`, `ord(b g) = 2`, `ord(ab fg) = 2`: the interior inherits the incoming order and
  adds none. At `C`: `ord(14fg − 14) = 2`: the interior section is a unit at `C` with 2-jet equal to 14.

## (e) Precise type of C and of its carrier

| object | type | where |
|---|---|---|
| carrier | `R : Type*`, `[CommRing R]`; coefficients `K : Type*`, `[Field K]` | `GSTNativeCenteredPatchBirth.lean:9` |
| evaluations, section | `ev : Fin 3 → R →+* K`, `c : K →+* R`, `hc : ∀ i x, ev i (c x) = x` | `:56-57` |
| marks L, R, C | `ev 0, ev 1, ev 2 : R →+* K`; ideals `RingHom.ker (ev i) : Ideal R`, maximal | `:61-63` |
| incoming jets | `f g : R` | `:60` |
| interior | `a*b : R` (center read), `a*b*f*g : R` (section), `14*f*g : R` (seven-return) | `:16`, `:76` |
| cut (PR5, not in HEAD) | `globalCut m G : Set Y`; `cutIdeal m a ha N G hG : Ideal (embeddedA Y m a)`; `Masks J Q` with `Q b = chartPrime hU ⟨x b, _⟩`, `Order.coheight (x b) = p` | PR5 `:255-266`, `:334-360`; HEAD `GSTNativeHomogeneousCutGeneration.lean:44-47,138-139` |

Answer. C is not a new support element of a cut family in the pinned Lean; it is the third mark, and the
interior is the product of the two incoming jets on the chart ring. Two typing facts matter for Wave 1:
1. The marks of `exact_interaction` are closed points (maximal ideals, residue field `K`). PR5's bank
   points are chart primes of coheight `p` (`hgrade`), maximal only when `p = dim`. For `p < dim` no
   `ev i : R →+* K` with a common section can have `ker (ev i) = chartPrime` of a coheight-`p` point, so
   `exact_interaction` does not instantiate on PR5's bank for such `p`. This is a statement about types,
   not a geometric separation.
2. `same_grade_no_new_branch` (HEAD `GSTNativeIncidenceBranchBank.lean:62-71`): same-grade support
   manipulation cannot create a new point label. The interior respects this: `{C}` is a new SELECTED
   subset, and `C = x 2` is one of the three bank points given in advance.

## F. Precise failed mechanism, and what repairs it

Claim that fails: "the order-`m` jet receipts of `exact_interaction`/`sevenReturn_jets` imply that the
interior `f*g` is a mask of the cut ideal `J` (`f*g*v ∈ J` for `v ∈ P_C`)". Counter-instance (all exact):
`R = ℚ[x]`, marks `0,1,2`, `m = 2`, `f, g` the Lean-constructed jets above, cut ideal
`J' = (x(x−1)(x−2)(x−3))` (bank `{0,1,2}` plus one extra component `D = 3` outside the bank). The length-one receipt holds at all four minimal primes (the
quotient is reduced). `fg(3) = 7812 ≠ 0` (`S(3) = 124`, `T(3) = 224`), so `fg*(x−2) ∉ (x−3)`, hence
`fg*(x−2) ∉ J'`: not a mask. The PR5-style mask `u_C = x(x−1)(x−3)` vanishes on every other component and
satisfies `u_C*(x−2) ∈ J'`, `u_C(2) ≠ 0`. The jets control the three marks and nothing else, while the mask
property is a statement about every minimal prime of `J`. With `J = x(x−1)(x−2)` (minimal primes = the
marks, i.e. (H1)), `fg*v ∈ J` for all tested `v ∈ (x−2)` ✓.

Repair (GLM-PROPOSED, proved abstractly): assume (H1) on the cut. In the PR5 setting (H1) says the cut has
no component in the chart other than the bank; `finite_branch_bank` does not provide it (`Q b ∈
J.minimalPrimes` and `∀ y ∈ mixedBank (supportIdeal m G), coheight y = p` do not bound the size of the
mixed bank). So the usable receipt is: interior = cut mask ⟺ (H1) ∧ (H2) at the marks, and (H1) is the
unpaid hypothesis. Nothing here is a Hodge statement; the ticket comparison (worker 3) is untouched.

## GLM-PROPOSED declarations (`GLMProposed/GLMJanW12.lean`, unchecked)

A: `sectionAt`, `centered`, `sevenReturn` (verbatim copies), `centered_eq`, `nonadditivity_incoming`,
`center_read`. B: `weighted_centered`, `sevenReturn_eq`, `fourteen_coefficient`, `fourteen_eq_two_seven`,
`sevenReturn_independent_of_H`. C: `left_jet_depends_only_on_a`, `right_jet_depends_only_on_b`,
`incoming_left_mem`, `incoming_right_mem`, `mul_mem_pow_iff_of_one`, `mul_sub_one_mem_pow`,
`one_sub_mul_mem_pow_of_left`, `interior_mem`, `center_additive_iff`. D: `mark_isPrime`, `ev_surjective`,
`mark_isMaximal`, `separation_iff_distinct`, `val_of_pow_mem`, `values_of_jets`, `maskOf`, `maskOf_val`,
`mask_sum_val`, `mask_sum_live`, `fourteen_val`, `fourteen_live`, `interior_val`, `interior_live`.
E: `cut_eq_inf_marks`. F: `interior_is_cut_mask`, `interior_not_in_center`, `jet_masks`. Each has a
`#print axioms`. The `#print axioms` lines are in the file for the owner's run; this worker could not
execute them, so no axiom list is asserted here. Mathlib names used were checked in the tarball: `RingHom.ker_isPrime`,
`RingHom.ker_isMaximal_of_surjective`, `Ideal.pow_le_self`, `Ideal.mem_primeCompl_iff`,
`IsLocalization.AtPrime.to_map_mem_maximal_iff`, `IsLocalization.algebraMap_mem_map_algebraMap_iff`,
`Ideal.exists_le_maximal`, `Ideal.exists_minimalPrimes_le`, `Ideal.IsMaximal.eq_of_le`,
`Ideal.IsPrime.prod_mem_iff`, `Submodule.add_eq_sup`, `Submodule.mem_sup`, `Submodule.mem_sup_right`,
`Ideal.mem_span_singleton`, `dvd_iff_exists_eq_mul_left`, `Finset.mul_prod_erase`, `Finset.sum_ite_eq`.
