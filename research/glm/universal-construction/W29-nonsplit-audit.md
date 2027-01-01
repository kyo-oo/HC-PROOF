# W29 cross-audit — nonsplit incidence versus the ambient split-form cancellation (worker 29, 2027-01-01)

Independent audit of `research/glm/session-037/W29-nonsplit-incidence.md` and `GLMProposed/GLMS37W29.lean`.
No file modified except this one. No lake/lean run. Arithmetic checked with standalone `python3 -I` (checks, not proofs).
Mathlib reference: `/tmp/mathlib-src/mathlib4-4.33.0-rc2`. `lean-toolchain` and `lake-manifest.json` both pin `v4.33.0-rc2`.

## 0. Verdict (e): PARTIAL

* AGREED. The file has no forbidden tokens. Its "nonsplit law" is a correct reading of DOT 1023:67 (node quadric).
  The conclusion "the nonsplit route gives no q-visible prime" is right for the node reading.
  It is also right for the double-cover reading of the item, but for another reason (deck-stability, section 3.3).
  "No guarantee on a general X" agrees with DOT 0823:119, 0823:121 and 0953:108.
* DISAGREED (source). The item's DOT sentence is about double-cover sheets (0823:121), not node rulings (1023:67).
  The note never cites 0823:121, and no theorem in the Lean file models it.
* DISAGREED (dichotomy). "Split => cancels in the ambient class" is valid for node contacts only.
  For double covers it is false: DOT's own template (0823:113-119) has split sheets with `Δ² ≠ 0`, and its `p = 1`
  base case gives `Δ² = −2` (section 3.5). Cancellation is the special case of equal sheet classes.
* DEFECT (fidelity). `nonsplit_rulings_equal` models the Galois swap by an additive `σ : ℤ → ℤ`, which cannot
  represent a coordinate swap on `ℤ²` except in degenerate cases (section 5).
* Note. `sub_add_cancel` resolves in the pinned Mathlib as a `to_additive` image of `div_mul_cancel` (section 9).

## 1. (a) What DOT means, with file:line

**Source correction.** The task pointed at `2027-01-01-0953-ist.md` §6 and §1. Neither holds the quoted sentence:
grep for `half-root`, `deck-stable`, `dominating prime`, `norm hypersurface`, `ambient split` over all
`gst-auto-runs/2027-01-01-*.md` finds it only in one line of another file.

* OWNER `research/proof-assembly/gst-auto-runs/2027-01-01-0823-ist.md:121`:
  "Any q-visible p-prime must be over actual split p-prime W, branch section square in K(W), not merely local even
  orders; on normal W^ν needs div(branch)=2R AND actual O(R)≅pullback half-branch line (torsion not enough).
  **Nonsplit single dominating prime deck-stable blind.** If root extends ambient and W genuine complete cut by norm
  hypersurface b−s² and other p−1 rows, **Z± actual equal ambient complete cuts blind despite split.** Need nonambient
  norm component or genuinely nonextendable half-root with independent q. Generic branch meets finite conic product
  banks transversally with odd valuation ⇒ all those inverse primes blind. This actual norm-gate plus explicit
  extra-node residue gives constructive direction on existing finite covers if compatible; **no general X guarantee.**"
* OWNER `0823:119`: "This is a genuinely coupled nonambient extra-node bank with **explicit actual global detector** and
  nonerasable support, not hypothesized residue. Extends arbitrary smooth projective BASE Y, but **constructed
  double-cover X is not prescribed arbitrary original X; detects distinguished Δ only, cannot claim universal.**"
* OWNER `0823:113-115` (template): "take X: z²=a²+Σ_(i=1)^p f_i g_i [...] Actual W={f_i=0} smooth p-fold,
  Z_±={f_i=0,z=±a} genuine smooth graph cycles in this X. Δ=[Z+]−[Z−] is primitive [...] And
  Δ²=2(−1)^p deg_H(Y) ∏_i d_i(2b−d_i) ≠0."
* OWNER `0953:108`: "Actual Galois finite map from Bir(X)=1 cannot have nontrivial deck group, so not universal."
* OWNER `0953:36`: "genuine q hit needs singular-contact or nonample/nonsplit carrier geometry."

**Two notions share the words "split" and "nonsplit".**
1. Node reading (DOT 1023:67; the parallel note's subject). The exceptional quadric of a node is split or nonsplit over
   the residue field. The class group injects into ℤ by the ruling contact `a − b`. "Cancellation" means the contacts of
   the two base-defined rulings sum to zero. This is local class-group arithmetic.
2. Double-cover reading (DOT 0823:121; the item's sentence). `Φ : X → Y` is a double cover with deck involution `τ`.
   `W` is **split** if `Φ⁻¹(W) = Z₊ ∪ Z₋` with `τ Z₊ = Z₋`, and **nonsplit** if `Φ⁻¹(W) = Z` is one prime
   (`τ Z = Z`, "deck-stable"). The **ambient split-form cancellation** is the case where both sheets are transverse
   complete cuts of one multidegree, so `[Z₊] = [Z₋]` and `Δ = [Z₊] − [Z₋] = 0`. An anti-invariant detector sees nothing.
   This is global cycle-class arithmetic.

The sibling audit `research/glm/universal-construction/W26-anti-restriction-audit.md:143` uses reading 2 ("two disjoint
copies mapping identically ... `ρ(D) = [D] − [D] = 0` identically: the ambient split-form cancellation (D.29)").
The parallel note uses reading 1. This audit treats reading 2 as primary, because that is the quoted sentence.

**The parallel note's main theorem** (`session-037/W29-nonsplit-incidence.md:44-48`): "Lemma (b), the nonsplit law.
[...] A κ-defined line has Galois-fixed class, so `σ(c) = c`. Hence `c = −c`, i.e. `c = 0` and `a = b`." Stated
consequence (:65-71): "nonsplit ⇒ contact `= 0`. Neither orientation yields a base-defined, nonzero, uncancelled
contact. [...] split cancels it *in* the ambient class (d)."

**Owner names in the working tree.** `GLMProposed/GLMS37W29.lean` exists with 103 lines, as the note says. All ten
theorem names the note lists are present (`fixed_and_negated_eq_zero`, `nonsplit_contact_zero`, `sub_action_of_add`,
`contact_negated_of_swap`, `nonsplit_rulings_equal`, `split_form`, `split_form_has_rational_points`,
`nonsplit_form_no_root`, `nonsplit_form_no_linear_factor`, `split_cancellation`) with ten `#print axioms`. Its DOT
citations 1023:67, :69, :71, :73 and 0953:80, :126, :128, :130 match the working tree. Its source list omits 0823:121.

## 2. Target statement

GLM-INFERENCE (paper), reading 2. Let `Φ : X → Y` be a finite flat double cover of smooth projective varieties with
deck involution `τ`, and let `q` be a ℚ-linear functional on `H^{2p}(X,ℚ)` with `q ∘ τ* = −q`.
1. (Deck-stable blindness) If `Z` is a p-dimensional prime with `τ Z = Z`, then `[Z] = Φ*[Φ(Z)]` and `q([Z]) = 0`.
2. (Sheet difference) If `Φ⁻¹(W) = Z₊ + Z₋` with `τ Z₊ = Z₋`, then `[Z₊] + [Z₋] = Φ*[W]`, `[Z₊] − [Z₋]` is
   anti-invariant, and it is zero if and only if `[Z₊]` is `τ`-fixed.
3. (Split criterion) `Φ⁻¹(W)` is irreducible if `W` is irreducible and its branch contact divisor has odd order
   somewhere. Even order everywhere is necessary for splitting but not sufficient.

## 3. (b) Paper re-derivation

### 3.1 Identities (GLM-INFERENCE)
For a Galois double cover, `Φ*Φ* = id + τ*` on cycle classes and on `H*(X,ℚ)` (projection formula over the two sheets).
So the `τ`-invariant classes are exactly `Φ*H*(Y,ℚ)`, and the anti-invariant part is its orthogonal complement.
For an anti-invariant class `α` the functional `q_α(x) = ⟨x, α⟩` is anti-invariant. For any such `q`:
* `τ Z = Z` ⇒ `Φ*[Φ(Z)] = [Z] + τ*[Z] = 2[Z]` ⇒ `[Z] = Φ*[W]` ⇒ `q[Z] = q τ*[Z] = −q[Z]` ⇒ `q[Z] = 0`.
  This is DOT's "deck-stable blind".
* Split ⇒ `Δ = [Z₊] − τ*[Z₊]`, so `τ*Δ = −Δ`. An anti-invariant detector can see `Δ`.
  `Δ = 0` ⇔ `τ*[Z₊] = [Z₊]` ⇔ `[Z₊] ∈ Φ*H(Y,ℚ)`.

### 3.2 Correction to the numbers suggested in the task
The task proposed a sextic double cover with "ρ ≥ 2, `R² = −2`, `π*H·R = 0`". Those numbers do not occur.
For a cover branched on `B ∈ |2L|` one has `R = π*L`, hence `π*H·R = 2·H·L > 0` whenever `H·L > 0`.
* `π : S → P¹×P¹`, `B ∈ |4,4|`, `L = O(2,2)`: with `h_i := π*H_i`, `h_1² = h_2² = 0`, `h_1h_2 = 2`,
  `R = 2h_1 + 2h_2`, `R² = 16`, `R·h_i = 4`, `K_S = π*(K_Y + L) = 0`. The lattice `<h_1, h_2>` has Gram
  `[[0,2],[2,0]]`, determinant `−4`, rank 2, so `ρ(S) ≥ 2`.
* `π : S → P²`, `B` a smooth sextic: `h² = 2`, `R = 3h`, `R² = 18`, `h·R = 6`. `R` lies in the span of `h`, so
  `<h, R>` has rank 1 and a general sextic gives `ρ(S) = 1`.
* A curve of square `−2` orthogonal to `π*H` is a smooth rational curve, not the ramification.
`python3 -I` reproduces `R² = 16`, `R·h_i = 4`, `h² = 2`, `R² = 18`, `h·R = 6`.

### 3.3 Nonsplit pullback: its class, and why it is blind
At `y ∈ W ∩ B` with `W` smooth there, the induced cover of `W` is `s² = b|_W`. If `b|_W = u·t^{2k+1}` (odd contact
order), then `(s/t^k)² = u·t` is ramified over `y`. If the order is `2k`, then `(s/t^k)² = u` is unramified.
So the cover `Z → W^ν` is branched exactly at the odd-contact points. With one such point it is a nontrivial connected
double cover, so `Z` is irreducible (`W` irreducible), `τ Z = Z`, and

  `[Z] = π*[W]`, with no ramification term.

The ramification enters the genus, not the class: `K_Z = ρ*(K_W ⊗ O_W(R_W))` with `2R_W + D_odd = div(b|_W)`.
Adjunction on the surface agrees with the genus of the branched cover of the normalization in each instance:
* (4,4) cover, `W` a ruling line `{pt}×P¹`. `W·B = 4` is even, but `b|_W` is a binary quartic with four simple zeros,
  not a square. `Z` is an elliptic curve, irreducible. `[Z] = h_2`, `Z² = 0`, `Z·R = 4`. This is DOT's "not merely
  local even orders".
* (4,4) cover, `W` a general (1,1)-curve: eight contacts of order 1. `Z` has genus 3, `[Z] = h_1 + h_2`, `Z² = 4`,
  `Z·R = 8`.
* Sextic cover, `W` a general line: six contacts of order 1. `Z` has genus 2, `[Z] = h`, `Z² = 2`, `Z·R = 6`.
In each case `[Z]` is a pullback, so every anti-invariant `q` kills it: no cancellation, and no signal.

### 3.4 Split with cancellation (the "ambient" case)
`Δ = 0` holds exactly when `[Z₊]` is `τ`-fixed, that is, when the two sheets have one class.
* Degenerate instance: `W = B`. Then `π*[B] = 2R` and `[R] − [R] = 0`; also `R = π*L` is a pullback, which is DOT's
  "root extends ambient".
* Reduced instance: `X = C×P¹ → Y = (C/ι)×P¹` for an involution `ι` of a curve `C`. A fibre `{q}×P¹` with `q` off the
  branch pulls back to two disjoint fibres of one class. (This `X` has no anti-invariant Hodge class, so the example
  is class bookkeeping only.)

### 3.5 Split WITHOUT cancellation: DOT's template at p = 1 (GLM-INFERENCE, checked by hand)
Let `X = {z² = a² + f·g} ⊂ P³` with `a, f, g` independent linear forms in `x_0, x_1, x_2`. The form is nondegenerate,
so `X ≅ P¹×P¹`. Projection from `[0:0:0:1]`, a point off `X`, is `Φ : X → P²`, a double cover branched on the smooth
conic `B = {a² + fg = 0}`.
* `W = {f = 0}` is a line tangent to `B` at `{f = a = 0}`. `b|_W = a²` is a square, so the half-root is the restriction
  of an ambient section ("root extends ambient"), and `W·B = 2`.
* `Φ⁻¹(W) = X ∩ {f = 0}` splits into the two lines `Z_± = {f = 0, z = ±a}`. Both contain `{f = a = z = 0}`. Two
  distinct lines of a smooth quadric that meet lie in different rulings.
* In `<e_1, e_2>` (`e_1² = e_2² = 0`, `e_1e_2 = 1`, hyperplane class `h = e_1 + e_2`): `[Z₊] = e_1`, `[Z₋] = e_2`,
  `[Z₊] + [Z₋] = h = Φ*[W]`, `Z_±² = 0`, `Z₊·Z₋ = 1`, `Δ = e_1 − e_2`, `Δ² = −2`, `Δ·h = 0`.
  DOT's formula `2(−1)^p deg_H(Y) ∏ d_i(2b − d_i)` at `p = 1, b = d_1 = 1` gives `−2`. It matches.
* The sheets are not transverse complete cuts: `{z = ±a}` meets `X` in excess along `Z_±`. Equal degrees therefore do
  not force equal classes.
* `q_Δ(x) = ⟨x, Δ⟩/Δ²` is anti-invariant and `q_Δ([Z₊]) = (0 − 1)/(−2) = 1/2 ≠ 0`. The prime `Z₊` is q-visible.
* Nonsplit on the same `X`: a general line meets `B` twice with order 1, and its pullback is an irreducible conic of
  class `h`, which `q_Δ` kills.

So "split" does not imply cancellation. Likewise on a (4,4) K3 with `B = {G² + H·K = 0}`, `G, H ∈ |2,2|`, `K ∈ |2,0|`:
along a ruling line of `{K = 0}` the branch is a square, the two sheets are `−2`-curves meeting twice, and their
difference has square `−8`. Two distinct irreducible curves of one class satisfy `D² = D·D' ≥ 0`, so a split into
curves of negative self-intersection never cancels, while a split into fibres (square 0) does.

### 3.6 Exact conditions
* Nonsplit (sufficient): `W` irreducible and some point of `W^ν` has odd contact order with `B`.
* Split (necessary): all contact orders even. Not sufficient (section 3.3, ruling line). Necessary and sufficient on
  `W^ν`: `div(b|_W) = 2R_W` and `O_{W^ν}(R_W)` is isomorphic to the pullback of an ambient line bundle (DOT 0823:121).
* Cancellation (equivalent): both sheets are transverse complete cuts of one multidegree; equivalently `[Z₊]` is
  `τ`-fixed.

## 4. (c) Does this give a q-visible prime on the prescribed X?

Not for an arbitrary smooth projective `X`. The mechanism is a statement about an `X` that is the source of a cover.
* Exact obstruction: `X` must carry a nontrivial involution `τ ∈ Aut(X)`, `τ ≠ id`, `τ² = id`; then `Y = X/τ`. A
  general `X` has `Aut(X) = {id}`. This is DOT 0953:108.
* Correction to the task's wording. A nontrivial 2-torsion line bundle on `X` gives a double cover `X' → X` with `X`
  as the base, which is the wrong direction. Sheets push down as `Φ*(Z'_+ + Z'_-) = 2[W]`, and the signed difference
  pushes down to `[W] − [W] = 0`. Nothing reaches `X`.
* Smallest class: smooth projective `X` with a nontrivial involution (fixed-point-free or ramified) AND `τ* ≠ id` on
  the relevant Hodge space, so that a nonzero anti-invariant `(p,p)` part exists. Without the second condition there
  is no anti-invariant class to detect (section 3.4, reduced instance).
* Inside that class the mechanism detects only the distinguished `Δ = [Z₊] − [Z₋]` it constructs (DOT 0823:119,
  "detects distinguished Δ only"). It does not show that every anti-invariant Hodge class is a combination of sheet
  classes. For surfaces every integral `(1,1)` class is a divisor (Lefschetz `(1,1)`), so the surface instances above
  are class bookkeeping, not the Hodge statement.

## 5. (d) Audit of `GLMProposed/GLMS37W29.lean`

* Forbidden tokens (`sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `maxHeartbeats`, `maxRecDepth`,
  `set_option`): none. `import Mathlib` only. 103 lines, ten theorems, ten `#print axioms`.
* Names in 4.33.0-rc2: `sq_nonneg` at `Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean:606`. `Polynomial.eval_C`
  (`Algebra/Polynomial/Eval/Defs.lean:283`), `eval_X` (:295), `eval_add` (:307), `eval_one` (:311), `eval_mul` (:612),
  `eval_pow` (:624). `sub_add_cancel` is the `to_additive` image of `div_mul_cancel`
  (`Algebra/Group/Defs.lean:1285`); owner files, including the compiled root `GSTIntegralLatticeIndex`, use it 64
  times. `linarith`, `ring`, `norm_num`, `rintro`, `simpa`, `congrArg` are tactics or core names used in owner files.
* Statement fidelity:
  1. `nonsplit_contact_zero` says "fixed and negated implies zero". Correct and non-vacuous, but node reading only.
  2. `nonsplit_rulings_equal` takes an additive `σ : ℤ → ℤ` with `σ a = b ∧ σ b = a`. An additive endomorphism of `ℤ`
     is `n ↦ cn`; the swap forces `c² a = a`, so the hypotheses hold only for `(a, b) = (t, t)` or `(t, −t)`. The real
     Galois action is the coordinate swap on `ℤ²`, which no such `σ` represents. The faithful statement lives on
     `ℤ × ℤ`: `(a, b) = (b, a) → a = b`.
  3. `split_form`, `nonsplit_form_no_root`, `nonsplit_form_no_linear_factor` concern `X² ∓ 1` over ℚ only.
  4. `split_cancellation (a b : ℤ) : (a − b) + (b − a) = 0` is an identity of two integers. It models no class group
     and no sheet class, and it is not the statement "Z± equal ambient complete cuts".
  5. No theorem states deck-stable blindness, the anti-invariance of the sheet difference, or the criterion for
     cancellation, which are the content of 0823:121.
* Uncompiled. The note itself names `nonsplit_form_no_linear_factor` (`rintro` on `Dvd`, then `simpa`) as the likeliest
  place needing repair. I found no second place by reading.

## 6. Paid / assumed / open

* OWNER (quoted in section 1): the criterion, blindness and escape condition at 0823:121; the template and `Δ² ≠ 0` at
  0823:113-115; "not prescribed arbitrary original X" at 0823:119; the deck-group obstruction at 0953:108.
* GLM-INFERENCE (paper, this audit): sections 2 and 3. The quadric numbers were checked by hand and with `python3 -I`.
* GLM-PROPOSED (unchecked Lean): section 8.
* OPEN: a q-visible prime for an arbitrary anti-invariant class on a double cover; anything on an `X` without an
  involution.

## 7. Counter-models and failed identities

* "Split pullback ⇒ equal sheet classes" fails on the quadric of section 3.5 (`Δ² = −2`).
* "Even `W·B` ⇒ split" fails for the ruling line on the (4,4) cover (irreducible elliptic pullback).
* The task's numbers `R² = −2`, `π*H·R = 0`, `ρ ≥ 2` for a sextic cover are wrong; section 3.2 gives the values.
* Smallest model of the blindness: a general line on the sextic cover. Its pullback is a genus-2 curve of class `h`.

## 8. Candidate Lean statement for the integrator (GLM-PROPOSED, uncompiled)

Abstract form of DOT 0823:121, in ℚ-vector spaces; detectors in the spine are `→ₗ[ℚ] ℚ`.

```lean
import Mathlib

-- "Nonsplit single dominating prime deck-stable blind": an anti-invariant detector kills every τ-fixed class.
theorem deck_stable_blind {V : Type*} [AddCommGroup V] [Module ℚ V]
    (τ : V →ₗ[ℚ] V) (q : V →ₗ[ℚ] ℚ) (hanti : ∀ x, q (τ x) = -q x)
    {z : V} (hfix : τ z = z) : q z = 0 := by
  have h := hanti z
  rw [hfix] at h
  linarith

-- The sheet difference is anti-invariant; the sheet sum is τ-fixed and is the pulled-back base class.
theorem sheet_diff_anti {V : Type*} [AddCommGroup V] [Module ℚ V]
    (τ : V →ₗ[ℚ] V) (hτ : ∀ x, τ (τ x) = x) (z : V) :
    τ (z - τ z) = -(z - τ z) := by rw [map_sub, hτ]; abel

theorem sheet_sum_fix {V : Type*} [AddCommGroup V] [Module ℚ V]
    (τ : V →ₗ[ℚ] V) (hτ : ∀ x, τ (τ x) = x) (z : V) : τ (z + τ z) = z + τ z := by
  rw [map_add, hτ, add_comm]

-- The ambient split-form cancellation is the case of a τ-fixed sheet class, and nothing else.
theorem split_cancels_iff_fix {V : Type*} [AddCommGroup V] [Module ℚ V]
    (τ : V →ₗ[ℚ] V) (z : V) : z - τ z = 0 ↔ τ z = z := by
  constructor
  · intro h; rw [sub_eq_zero] at h; exact h
  · intro h; rw [h, sub_self]
```

Numeric check of the quadric instance, `Z_±² = 0`, `Z_+·Z_- = 1`, and DOT's formula at `p = 1, b = d₁ = 1`:

```lean
example : 2 * (-1 : ℤ) ^ 1 * 1 * 1 * (2 - 1) = (0 : ℤ) + 0 - 2 * 1 := by norm_num
```

The geometric lemma "odd contact ⇒ irreducible pullback" (section 2, item 3) needs double covers and normalization and
is not Mathlib-only. If wanted, take "the induced double cover of `W^ν` has a ramification point" as an explicit
hypothesis. Names to verify before use: `map_sub` and `map_add` (`Module/LinearMap/Defs.lean:593`, `:322`, present),
`sub_eq_zero` (221 owner uses, a `to_additive` image), `abel` (`Tactic/Abel.lean`, present).

## 9. Addendum: name resolution

`to_additive` images are not source declarations, so a grep for `sub_add_cancel` or `sub_eq_zero` finds nothing
although the names resolve. Evidence: `div_mul_cancel (a b : G) : a / b * b = a` at `Algebra/Group/Defs.lean:1285`, and
owner usage (`sub_add_cancel` 64, `sub_eq_zero` 79 plus 117 `.mp` and 25 `.mpr`) against the same `v4.33.0-rc2` pin.
