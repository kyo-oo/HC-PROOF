# W32 — Blindness stress test of the session's constructions  (GLM session 037)

## Assignment
D.32: take the strongest construction of this session (W35 `cyclic_of_shift_supply`, W08 `fixed_bank_iff`,
W22 pair signal, W30 `target_sensitive`; W27 node bank, W16 trace detector as comparators), state its exact
inputs, run it by hand on every blindness example DOT recorded and on BRIEF F4, and decide whether any
construction survives on arbitrary `X`. Files: this report, `GLMProposed/GLMS37W32.lean` (new, Mathlib only).

## Answer in one sentence
No construction of this session survives every blindness example on arbitrary `X`: each one either is a law that
EXPLAINS the blindness (W08, W16, W22(c)) or needs a hypothesis the blind example does not supply (honest
rank-one letters + a nonzero-class seed for W35; the hit and `pureAtoms` for W22; (a)∧(b) for W30; a signed
read carrier for W27), and every such hypothesis is HODGE-STRENGTH; the universal witness that breaks ALL of
them is the degenerate record of F4 (`cl = 0`: no genuine cycle has a nonzero class, so even W35's seed fails);
on the non-degenerate examples (P¹×P¹, (P¹)^4) the shift-supply word, wherever its letters exist, outputs a cycle
read by `q`, and a q-blind cycle is a legal seed. Labels: `OBSTRUCTED` (universal construction; witnesses F4 and
E1 below) · `ABSTRACT-LEAN-UNCHECKED` (laws in Lean) · `HODGE-STRENGTH` (each missing hypothesis).

## Exact statements relied on (file:line, quoted)
* BRIEF §3 F1, F2, F4; SUCCESS-CONTRACT §3 ("a fixed or preselected bank", "any statement … obtained from an assumed … is circular"), §7.
* W35 `GLMS37W35.cyclic_of_shift_supply`: fibre `U`, basis `α : Fin (k+1) → U`, dual `e` on `F` (`e i (α j) = δ ij`),
  seed `z ∈ U`, `e 0 z ≠ 0` ⇒ `span ℚ (range fun n => (W^n) z) = ⊤` for `W = 1 + S`, `S v = ∑ e i v • α (i+1)`.
* W08 `fixed_bank_iff`, `fixed_bank_cannot_pay` (`α ∉ span ℚ (cl '' s) → ∃ q, q α ≠ 0 ∧ ∀ c ∈ s, q (cl c) = 0`).
* W22 (c) `blind_detector_never_hits`, (c+) `blind_never_sees_word`; owner `hit_iff_pair` `GSTQuantaFluxClosure.lean:273-279` (hypotheses `lic quiet z hz qz dz pureAtoms`).
* W30 `target_sensitive`, `no_solution_of_not_mem_range`; owner criterion `gst-intrinsic-residue-source-criterion.md:18-24` (a),(b).
* W27 `transfer_honest` (`hlink` + `hread` ⇒ read component); W16 §3 abstract witness (pairing hit ≠ acceptance).
* DOT blindness records: `2027-01-01-0253-ist.md:56` ("α=[horizontal]−[vertical] … Every Möbius graph Γ_g has class
  H+V and is q-blind"; `:58` "α is actually detected by the horizontal/vertical fibers"); `2027-01-01-0953-ist.md:36`
  ("smooth ample C gives all p-primes inside reg blind"), `:100` ("Push along output root h0 scalar H^p; any signed
  combination whole assignment blind"), `:128` (Eisenstein: "primitive α=h₁−h₂ … root trace cancels target even though
  original projector algebraic"); `2027-01-01-1023-ist.md:53` (Gysin support "H-multiple, q kills"), `:71` ("W full
  p-row complete cut, scalar H^p, q0 … entire signed p-sector on C q-blind"), `:87-91` (compact blind families);
  `2026-12-31-0823-ist.md:49` ("q annihilating all actual algebraic atoms implies every licensed word remains q-blind");
  `2026-12-31-0053-ist.md:64-66` ((P¹)^4: "transformed v periods zero … target-independent … cannot force fixed nonzero
  target read"); `2026-12-30-0953-ist.md:33` ("Every graph q=0 yet each has independent +1 and −1 transverse contacts").

## Result
**Blind examples, grouped by abstract kind** (`q (cl Z) = 0` on the whole supplied carrier; arithmetic below):
| id | DOT locus | world | target / detector | blind carrier | why blind |
|---|---|---|---|---|---|
| E1 | 0253:56, 1230-0953:33 | X=P¹×P¹, p=1 | α=H−V, q=⟨α,·⟩: q(H)=−1, q(V)=1 | all (1,1)-curves (Möbius/rotation graphs), class H+V: q=0 | class in ℚ(H+V), α outside |
| E5 | 0953:128 | same X, same α | trace/Eisenstein approximation bank | "root trace cancels target" | same span; kind II |
| E10 | 1231-0053:64 | X=(P¹)^4, p=1 | v(D)=d₁−d₂ (kills h) | σ(D−) of multidegree (1,1,0,2): v=0 although target-free data = that of D− (v=2) | target-independent choice |
| E2 | 0953:36, 1023:53 | arbitrary X, primitive α≠0 | q=⟨α,·⟩ | primes inside reg of a smooth ample carrier; Gysin support | class in H·H^{2p−2}, ⟨Hα,·⟩=0 |
| E3 | 1023:71 | arbitrary X | any q with q(H^p)=0 | determinant/nodal W (CI of p ample divisors) | class ∈ ℚ·H^p |
| E4 | 0953:100 | root-ordering cover | same | pushed p-cuts | class = scalar·H^p |
| E6 | 1023:87-91 | compact families | same | whole family | limit argument; kind I |
| E8 | 0823:49 | any | q killing all atoms | every licensed word | W22 (c+) |
| E7 | BRIEF F4 | zero record | any q with q α≠0 | every cycle | cl=0 |
Kinds: **I** supplied classes ⊆ S with `S.map q = ⊥` (E2–E4, E6); **II** fixed bank with α ∉ span (E1, E5, E10);
**III** universal (E7, E8).

**Exact inputs of the constructions.** K1 = W35: free data — fibre `U`, basis `α` of `U`, dual functionals `e` on `F`,
and the seed condition `e 0 z ≠ 0` (choosing `α 0 := cl Z` makes it `cl Z ≠ 0`); NOT free — (L) honest Hodge-compatible
letters `T_i` with operator `v ↦ e i v • α (i+1)` (`i < k`), (S) a genuine `Z` with `cl Z ≠ 0`. K3 = W22: NOT free — the
hit (`FinalPush`), `pureAtoms`. K4 = W30: NOT free — hypersurface `F`, residue `P`, decomposition with `P ∉ K`
(equivalently (a)∧(b)). K5 = W27: NOT free — `hread`. K2 (W08) and K6 (W16) are laws, not constructions.

**Tests** (hand arithmetic, python3 `fractions`/`numpy`, < 1 s, script not kept):
* T1 — K1 on E1. `α₀=H, α₁=V`, `S v = e₀(v)·V`, honest letter `T_S := V×V ⊂ X×X` (class `v'·v`; operator `H↦V, V↦0`).
  Seed `H`: orbit `(1,0),(1,1),(1,2),(1,3)`, reads `−1,0,1,2`, rank 2 = cyclic ⇒ **cycle read by q** (n=0).
  Seed = a graph (q-blind): orbit `(1,1),(1,2),(1,3),…`, reads `0,1,2,3`, rank 2 ⇒ **read** (n=1). Seed condition
  `e₀ z = 1` holds for the BLIND seed. Outcome: read cycle; but only because on P¹×P¹ the letter is a product of fibres.
* T2 — K1 on kind I (E2, E3, E4, E6). On (P¹)^4, p=2, α=(h₁−h₂)(h₃−h₄), ⟨α,α⟩=4, q=⟨α,·⟩: q(h²)=0, q(2h·h)=0,
  q(D₁D₂)=0 for complete intersections of multidegrees (2,0,1,1)×(1,1,1,1), (3,0,0,0)×(0,0,1,1), (1,0,0,0)×(0,1,0,0);
  the split surface {pt}×P¹×{pt}×P¹ (class h₁h₃) has q=1.
  The blind ample power `H^p` is a legal SEED (`cl ≠ 0`, Hodge), so (S) holds; (L) is supplied by none of E2–E6.
  Outcome: **needs a hypothesis the example does not satisfy** — the letters.
* T3 — K1 on E7: `cl Z = 0 ∀Z` ⇒ `e₀ (cl Z) = 0 ∀Z` ⇒ (S) fails; `no_read_at_zero_record`. Outcome: **fails**.
* T4 — K3 on E1: atoms (H,V), letter S: reading matrix `[[−1,1],[1,0]]`, det −1 ≠ 0 ⇒ hit ⇒ read cycle. Atoms (graph,
  graph): `[[0,0],[1,1]]`, det 0 (law (c)). On E8: never hits. Outcome: converts a supplied hit into a read cycle; supplies nothing.
* T5 — K4: on the cubic fixture (owner :138-165, (a) true, (b) false) and DOT's quartic (1023:134) no source line
  exists for that `P`; `no_solution_of_not_mem_range`. Outcome: **needs a hypothesis the example does not satisfy**.
* T6 — K5 on E3: `hlink` holds (link line generated by W), `hread` fails for every q killing h (W27 §2). Outcome: **needs `hread`**.
* T7 — K2/K6 explain E1, E5, E10: span of the graph bank = ℚ(H+V) ∌ α, so the detector of `fixed_bank_cannot_pay`
  is (up to scalar) DOT's q; `blind_detector_unique` says no other blind detector is available to a codimension-one bank.
* T8 — K1 on E10: U=H²((P¹)^4) is spanned by fibre classes; letters `{pt} in factor i+1 × ℓ_i`, `ℓ_i = ∏_{j≠i} h_j` a line (genuine
  codim-4 cycles in X×X; operator `v ↦ e i v • h_{i+1}`);
  seed h (blind to v); orbit spans ⇒ read fibre (v(h₁)=1). Outcome: read cycle, same mechanism as T1.

**Decision.** No construction survives on arbitrary `X`. Universal witness (breaks K1, K3, K4, K5 at once):
`V` any world with nonzero Hodge fibre at some `p`, `α ≠ 0` in it, `cl := 0`, `spine := zeroCycleClassSpine`
(F4), any `q` with `q α ≠ 0` (e.g. a coordinate functional of a basis containing α): every supplied cycle is blind.
Non-degenerate witness for every carrier-type construction (E1): `X=P¹×P¹`, `p=1`, `α=H−V`, `q=⟨α,·⟩`, bank =
{(1,1)-curves}: all blind, though the family sweeps X and supplies every local contact (0253:56); the only read cycles
are signed fibre differences, which no carrier construction produces.

**Which hypothesis would make K1 work, and its strength.** Supply (L)+(S) at `(X,p)`. Claim: (L)+(S) ⇒ `ChartHodgeStatement
V H p`. Proof: cyclicity gives `α' ∈ span ℚ {iterT T n (cl Z)}` for every `α' ∈ U`, and `iter_comm` turns each orbit term into
the genuine class `cl (iterC cyc n Z)`; F1. Hence **HODGE-STRENGTH** (also via F2). Conversely
(L) asks that the rank-one operators `e_i ⊗ α_{i+1}` be correspondence operators, i.e. that the `(m−p,m−p)`×`(p,p)`
Künneth pieces `β_i ⊠ α_{i+1}` of `X×X` be algebraic — implied by HC for such classes, not known equivalent to the chart
statement. The seed condition is NOT a visibility condition (T1, T2): all weight sits on (L).

## Lean file
`GLMProposed/GLMS37W32.lean` (≈ 200 lines, `import Mathlib`, no repo import). Label ABSTRACT-LEAN-UNCHECKED.
Theorems: `detector_blind_on_submodule`, `supplied_cycles_blind`, `no_read_when_supplied_in_S`, `zero_class_universally_blind`,
`no_read_at_zero_record` (F4), `exists_blind_detector_of_notMem_range` (W02/W08 shape), defs `iterT`, `iterC`,
`iter_comm`, `cyclic_orbit_never_blind`, `cyclic_orbit_is_read`, **`cyclic_word_pays`** (MAIN), `blind_orbit_not_cyclic`,
`blind_detector_unique`, defs `witnessShift/Seed/Q`, `witness_seed_condition`, `witness_seed_blind`, `witness_orbit_read`,
`witness_cyclic`, `blind_seed_is_legal_seed`; `#print axioms` for all 17 theorems. Identifiers verified by grep in repo
`.lean` files: `Submodule.mem_map_of_mem` (arg = membership proof only, `GSTNativeCoordinateSupport.lean:47`),
`Submodule.mem_bot` (`simp only` form; explicit `R` as in `GSTG5ComapChainLower.lean:263`), `LinearMap.mem_ker`,
`Submodule.mem_top`, `Submodule.span_le`, `Submodule.subset_span`, `Submodule.sub_mem`/`add_mem`/`smul_mem` (`_ _ hx`),
`Submodule.eq_top_iff'`, `Submodule.exists_dual_map_eq_bot_of_notMem`, `LinearMap.comp_apply`, `LinearMap.id_apply`,
`LinearMap.smul_apply`, `LinearMap.smulRight_apply`, `LinearMap.fst/snd/fst_apply/snd_apply`, `LinearMap.sub_apply`,
`LinearMap.mem_range`, `Set.mem_range_self`, `Prod.ext_iff`, `field_simp`. Compile risks: equation-lemma unfolding
`simp only [iterC, iterT, …]`; `Prod` simp normalisation in `witness_cyclic` (`Prod.ext_iff` + `ring` fallback);
`field_simp [hqα]` after `simp only` in `blind_detector_unique`; `ext v` on `q' = r • q`.

## Places that supply the wanted cycle under another name
* `2027-01-01-0253-ist.md:58` — on P¹×P¹ the fibres `H_{y0} − V_{x0}` represent α (DOT's own remark).
* On (P¹)^4, p=2: the split surfaces `{pt}×P¹×{pt}×P¹` (class h₁h₃, read 1 by q above) — products of fibres.
* None for arbitrary `X` (BRIEF F5 unchanged).

## Slice audit
None assigned.

## Repair notes
None assigned.

## What remains
1. (ABSTRACT-LEAN-UNCHECKED, this file) ∀ ℚ-vector spaces `F C`, ∀ `cl : C →ₗ[ℚ] F`, `T : F →ₗ[ℚ] F`, `cyc : C →ₗ[ℚ] C`
   with `∀ x, cl (cyc x) = T (cl x)`, ∀ `Z : C` with `span ℚ {iterT T n (cl Z) | n} = ⊤`, ∀ `q : F →ₗ[ℚ] ℚ`, ∀ `α`, `q α ≠ 0`
   ⇒ `∃ n, q (cl (iterC cyc n Z)) ≠ 0`; contrapositive `blind_orbit_not_cyclic`.
2. (HODGE-STRENGTH, OPEN) The letter supply on arbitrary `X`: ∀ smooth projective `X`, ∀ `p`, ∃ `k`, a basis `α` of
   `U = rationalHodgeSubspace (H.hodgeBigrading p)`, honest Hodge-compatible letters `T_i` (`i < k`) with cohomology
   operator `v ↦ e i v • α (i+1)`, and a genuine `Z` with `H.cycleClass p Z ≠ 0`. This implies `ChartHodgeStatement` at
   `(X,p)` (Result, last paragraph) and is implied by HC for the classes `β_i ⊠ α_{i+1}` on `X×X`; equivalence with the
   chart statement is OPEN. Nothing in the repo constructs `T_i` for arbitrary `X` (F5).
3. (OBSTRUCTED) `∀ inp : ClassicalG0Inputs, ∀ (construction of this session): pays at every chart` — false at the zero record.
