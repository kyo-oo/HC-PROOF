# W9 — The strongest explicit probe: the P¹×P¹ computation, abstractly but exactly (GLM worker 9, session 038)

Labels: PROVED-CI · LEAN-UNCHECKED · PROVED-PAPER · REDUCED (to a named input) · OBSTRUCTED (witness) · OPEN.
Read: `BRIEF-038.md`, `W5-finite-left-fibres.md` §1, §4, `W6-realize-signed-word.md` §1, §4, `W8-conormal-rank-jump.md` §3–§4,
`GLMProposed/GLMS38W00.lean`. No Lean toolchain in the sandbox: the Lean below is LEAN-UNCHECKED. No sub-agents, no git writes.

## Assignment
Formalize the P¹×P¹ probe in Mathlib-only Lean: `E := Fin 2 → ℚ`, `h = ![1,0]`, `v = ![0,1]`, matrix units
`e_{ij} = smulRight (proj j) (e i)`; (1) the read on `B := v - h`; (2) the matrix units generate every operator; (3) each unit is a scalar word;
(4) the assembly instance; (5) optionally the W8 cancellation law. One file `GLMProposed/GLMS38W09.lean`, ≤ 180 lines.

## Answer in one sentence (LEAN-UNCHECKED for the linear algebra; the geometric instantiation stays REDUCED to W5/W6's inputs)
On the chart `E = ℚh ⊕ ℚv` the four carrier actions `x ↦ x j • e i` generate the whole operator algebra
(`matrix_units_generate`), so every rank-one word `r ⊗ w` — in particular W5's `⟨·,V⟩ ⊗ H`, which reads `B = V − H`
as `−1 ≠ 0` — is a ℚ-combination of realized graph letters; the only paper-only step is the identification of the four
graph carriers' point actions with these units on the owner's `V.X ≅ P¹×P¹` (W5 §4, W6 §4, inputs G8).

## Exact statements relied on (file:line, quoted)
- `W5-finite-left-fibres.md:52-66` (§1): "`r(y) := ⟨y ∪ V, [X]⟩`"; "`B := at η_{\{t\}×P¹} − at c₀`"; "`cl B = V − H`; `r(cl B) = (V−H)·V = 0 − 1 = −1 ≠ 0`"; "`cl c = H ≠ 0`".
- `W5-finite-left-fibres.md:87-97` (§4, table): graph (i) `⟨·∪V⟩ ⊗ H`; (ii) `⟨·∪H⟩ ⊗ V`; (iii) `⟨·∪V⟩ ⊗ (H+V)`; (iv) `⟨·∪H⟩ ⊗ (H+V)`; "all four matrix units `h*⊗h, h*⊗v, v*⊗h, v*⊗v` (W3's naming) are realized words".
- `W6-realize-signed-word.md:51` (§4): "`PointIdentityToWord` HOLDS for every `V` of this shape (with honest `cl`)"; "Blocker in the owner API: for the owner's FREE `cycleClass`, `cl (pt x) = [W_x]` and `cl (K.nativePointImage x) = Σ residueDegree • cl (pt)` are inputs (W2 G8)".
- `W6-realize-signed-word.md:24,43`: `point_adjust` and the `PointIdentityToWord V H p` statement (the realized word is supplied from a point identity; not repeated here).
- `W8-conormal-rank-jump.md:82-91` (§3): "`r (cl Z₁) = ⟨h₁h₄, h²⟩ = 2`, `r (cl Z₂) = ⟨h₁h₂+h₁h₃, h²⟩ = 4`, `r (cl Z) = 6`"; "`q := ⟨·, h₂h₃−h₂h₄⟩` gives `q (cl Z₁) = 1`, `q (cl Z₂) = −1`, `q (cl Z) = 0`"; "take `B := Z₁`".
- `GLMS38W00.lean:47-50`: `def scalarWord (r : E →ₗ[ℚ] ℚ) (w : E) : E →ₗ[ℚ] E := LinearMap.smulRight r w`; `scalarWord_apply … = LinearMap.smulRight_apply r w x`; `:78` `exact smul_ne_zero hr hw`.
- Mathlib names used, all present in the repo's compiling `.lean` files (counts): `LinearMap.smulRight_apply` (54), `LinearMap.sum_apply` (88), `LinearMap.smul_apply` (160), `LinearMap.proj_apply` (6), `LinearMap.ext` (243), `Fin.sum_univ_two` (32), `fin_cases` (262), `Finset.smul_sum` (82), `smul_ne_zero` (17), `norm_num` (1051). `Module.End.ext` does NOT occur in the repo — not used.

## Result
### Two corrections to the assignment's literal numbers (both verified by hand; the file states the TRUE forms)
1. **The read with value `−1` is `proj 0`, not `proj 1`.** In the model `h = ![1,0]`, `v = ![0,1]`, `v - h = ![-1, 1]`, so
   `LinearMap.proj 1 (v - h) = 1`, not `−1`. W5 §1's read `r = ⟨·, V⟩` reads the H-coefficient (`⟨aH + bV, V⟩ = a`), i.e. `proj 0`,
   and that is what gives `r (cl B) = −1`. The file proves `probe_read_B : proj 0 (v - h) = -1` (the W5 read) and records
   `probe_read_B_H : proj 1 (v - h) = 1` (the other coordinate read `⟨·, H⟩`, also nonzero on `B`). Both are "complementary reads".
2. **The W8 detector has `q(h₁h₂) = 0`, not `−1`.** With `q = ⟨·, h₂h₃ − h₂h₄⟩` and the pairing `⟨h_ih_j, h_kh_l⟩ = 1` iff `{i,j} ∩ {k,l} = ∅`:
   `q(h₁h₄) = ⟨h₁h₄,h₂h₃⟩ − ⟨h₁h₄,h₂h₄⟩ = 1 − 0 = 1`; `q(h₁h₂) = 0 − 0 = 0`; `q(h₁h₃) = 0 − 1 = −1`. Hence `q (cl Z₂) = 0 + (−1) = −1` and
   `q (cl Z) = 0`, as W8 §3 says. The assignment's values `(1, −1, −1)` would give `q(Z₁ + Z₂) = −1 ≠ 0` and would NOT kill the cut.
   The file uses W8's values `![1, 0, -1]`.

### Lean file (LEAN-UNCHECKED) — `GLMProposed/GLMS38W09.lean`, 180 lines, `import Mathlib` only, 31 theorems, 31 `#print axioms`, no banned token
Model: `abbrev E := Fin 2 → ℚ`, `h := ![1,0]`, `v := ![0,1]`, `e := ![h, v]` (so `e 0 = h`, `e 1 = v` by `rfl`), `unit i j := LinearMap.smulRight (LinearMap.proj j) (e i)`.
* Basis facts: `e_zero, e_one, h_zero, h_one, v_zero, v_one` (`rfl`); `decomp (x) : x 0 • e 0 + x 1 • e 1 = x`; `decomp' (x) : ∑ i, x i • e i = x`; `apply_decomp (T x) : T x = x 0 • T (e 0) + x 1 • T (e 1)`.
* (1) `probe_read_B : LinearMap.proj 0 (v - h) = -1`; `probe_read_B_H : LinearMap.proj 1 (v - h) = 1`; `h_ne_zero : h ≠ 0`; `B_ne_zero : v - h ≠ 0`.
* (3) `unit_apply (i j x) : unit i j x = LinearMap.proj j x • e i` (= `GLMS38W00.scalarWord_apply (proj j) (e i) x`, restated because the file must be Mathlib-only).
* (2) `sum_unit_apply`, `sum_unit_basis (a k) : (∑ i, ∑ j, a i j • unit i j) (e k) = ∑ i, a i k • e i`;
  **`matrix_units_generate (T : Module.End ℚ E) : ∃ a : Fin 2 → Fin 2 → ℚ, T = ∑ i, ∑ j, a i j • unit i j`** — the coefficient function is
  `a i j := T (e j) i` (the matrix of `T` in the basis `(h, v)`); proof: both sides agree on `e 0`, `e 1` (`sum_unit_basis` + `decomp'`), and every `x` is
  `x 0 • e 0 + x 1 • e 1` (`decomp`), so linearity gives equality (`LinearMap.ext`). Matrix-free, `fin_cases` only.
  `rank_one_is_combination (r w) : ∃ a, LinearMap.smulRight r w = ∑ i, ∑ j, a i j • unit i j`;
  `rank_one_formula (r w) : LinearMap.smulRight r w = ∑ i, ∑ j, (r (e j) * w i) • unit i j` (explicit coefficients).
* (4) `smulRight_h_B_ne_zero (r) (hr : r (v - h) ≠ 0) : LinearMap.smulRight r h (v - h) ≠ 0` (via `smul_ne_zero`);
  `probeWord_B : LinearMap.smulRight (LinearMap.proj 0) h (v - h) = -1 • h`; `probeWord_B_ne_zero`; `probeWord_H_ne_zero` (same with `proj 1`).
* (5) `coordRead c := ∑ i, c i • proj i` on `Fin 3 → ℚ` = the weight-2 chart with basis `(h₁h₄, h₁h₂, h₁h₃)`; `Z1 := ![1,0,0]`, `Z2 := ![0,1,1]`;
  `readR := coordRead ![2,2,2]` (`⟨·, h²⟩`), `readQ := coordRead ![1,0,-1]` (`⟨·, h₂h₃ − h₂h₄⟩`):
  `readR_Z1 : readR Z1 = 2`, `readR_Z2 : readR Z2 = 4`, `readQ_Z1 : readQ Z1 = 1`, `readQ_Z2 : readQ Z2 = -1`,
  `readQ_Z : readQ (Z1 + Z2) = 0` (the cancellation is BETWEEN components), `readQ_Z1_ne_zero`, `readR_Z1_ne_zero` (`B = Z₁` is seen by both reads).

### Paper statements covered, and what stays paper-only
| paper statement (W5/W6/W8) | Lean here | status |
|---|---|---|
| W5 §1 (4): `cl B = V − H`, `r = ⟨·,V⟩`, `r (cl B) = −1 ≠ 0`, `cl c = H ≠ 0` | `probe_read_B`, `B_ne_zero`, `h_ne_zero` | LEAN-UNCHECKED (exact, on the model chart) |
| W5 §4 / W6 §4: "every rank-one `r ⊗ cl c` on `E = ℚh ⊕ ℚv` is a combination of the four graph letters" | `matrix_units_generate`, `rank_one_is_combination`, `rank_one_formula` | LEAN-UNCHECKED (linear algebra); that the four letters' point actions ARE the four units is PROVED-PAPER (W5 §4, residue degrees) and an INPUT on the owner's free `cycleClass` (G8) |
| W5 §1 (3): word operator `T = r ⊗ cl c` evaluated on `cl B` is nonzero | `smulRight_h_B_ne_zero`, `probeWord_B`, `probeWord_B_ne_zero` | LEAN-UNCHECKED |
| W8 §3: `r (cl Z₁) = 2`, `r (cl Z₂) = 4`, `q (cl Z₁) = 1`, `q (cl Z₂) = −1`, `q (cl Z) = 0`, `B = Z₁` seen by both | `readR_*`, `readQ_*` | LEAN-UNCHECKED (coordinate form of the pairing; the pairing table itself and the identification `cl Z₁ = h₁h₄`, `cl Z₂ = h₁h₂ + h₁h₃` are PROVED-PAPER, W8 §2) |
| W6 §4: `PointIdentityToWord V H p` holds on this `X`, hence `Deliverable` for every `(B, c)` | not repeated (W6's `GLMS38W06.lean`) | REDUCED to G8 + the carrier instance |

## Lean file
`GLMProposed/GLMS38W09.lean` (new, Mathlib-only, 180 lines). Compile-risk points, in order of likelihood:
1. The six `rfl` basis facts `e_one`, `h_one`, `v_one` (index `1` of a `![·,·]` vector): should reduce definitionally (`Fin.cases` on a literal);
   fallback `by simp` (`Matrix.cons_val_one`, `Fin.cons_one` are simp lemmas). If they fail, `decomp` (via `fin_cases` + `simp`) still stands alone.
2. `sum_unit_basis`: `fin_cases k <;> simp [Fin.sum_univ_two, …]` — relies on simp normalising both sides to the same two-term sum and on
   `![a,b] 0 / 1` simp lemmas; `one_smul`, `zero_smul` are supplied explicitly.
3. `matrix_units_generate`: `rw [← decomp x]` must abstract exactly `T x` and `S x` (no `x j` subterm in that goal — true here by construction);
   `simp only [map_add, map_smul]`; `rw [k0, k1]` after a `show` that fixes the beta-reduced coefficient function.
4. `rank_one_formula`: `conv_lhs => rw [← decomp' x]` and `conv_lhs => rw [hw]` are needed because `x` and `w` occur under the sum on the right;
   then `map_sum, map_smul`, `Finset.sum_smul`, `Finset.smul_sum`, `Finset.sum_comm`, and an AC-normalising `simp only`.
5. `norm_num` is used for numeral goals only (`-1 ≠ 0`, `2 ≠ 0`, `1 + -1 = 0`, `coordRead` values); it is not a decision procedure on the theorem.
6. `abbrev E := Fin 2 → ℚ`: `Module.End ℚ E` and `LinearMap.ext` must see through the abbreviation (`LinearMap.ext` is used, not `Module.End.ext`).

## What remains (exact statement, every quantifier)
1. (REDUCED, G8 — not in this file) For the owner's `V` with `V.X ≅ P¹×P¹`, honest `H`, `p = 1`: for every actual codimension-1 point `x`,
   `H.cycleClass p (codimensionPointCycle V.X p x) = [W_x] ∈ ℚh ⊕ ℚv`, and for the four graphs `φ₁, φ₂, δ, δ'` of W5 §4 the carrier point actions
   satisfy `H.cycleClass p ((graphCorrespondence φ).nativePointImage p x) = (LinearMap.proj j ([W_x])) • e i` with the index pair of the table
   in W5 §4 — i.e. `K.RealizesAmbientOnPoints (unit i j)`. Given this, W6's `word_of_carrier` turns each unit into an exact word and
   `matrix_units_generate` turns any `r ⊗ cl c` (hence the probe word of (4)) into a `RealizedCorrespondenceWord`.
2. (REDUCED, instance) `φ(a,b) = (a,0)`, `(c,b)`, `(a,a)`, `(b,b)` as `ComplexSchemeEndomorphism V` on the owner's `V.X` (W5 §5 item 3) — not constructed here.
3. (PAPER, W8) The pairing table `⟨h_ih_j, h_kh_l⟩ = [ {i,j} ∩ {k,l} = ∅ ]` on `H⁴((P¹)⁴)` and `cl Z₁ = h₁h₄`, `cl Z₂ = h₁h₂ + h₁h₃`: the Lean file postulates nothing
   about them; it takes W8's values `2, 2, 2` and `1, 0, −1` as the DEFINITIONS of `readR`, `readQ` in coordinates.
4. (NOTE for the integrator) The assignment's two literal claims `LinearMap.proj 1 (v - h) = -1` and `q(h₁h₂) = -1` are false in the stated model;
   the file proves the corrected forms (`proj 0 … = -1`, `proj 1 … = 1`, `q(h₁h₂) = 0`) which match W5 §1 and W8 §3.
