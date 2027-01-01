# W08 (A.8) — Adversarial audit of A.3–A.7: hidden preselected cycles, matched columns

Auditor: GLM worker 08, 2027-01-01. Read-only. Pins: HEAD `3be37040`, Astra `d1aaaedf` (`GSTSWordFusion.lean` = WF,
`GSTSPulseGlobalMax.lean` = PGM, `GSTSOriginalWord.lean` = OW, `GSTQuantaFlux*`), DOT `c928fd72` (0953/0923).
Scope: W03, W04 were present at start; W05, W06, W07 landed during the pass and are audited in full below.
Checks (not proofs), exact rationals, `python3 -I`: `/tmp/uc08/scripts/check_w08.py` (W03/W04, ids C1–C14),
`check_w08b.py` (C15–C20), `check_w08c.py` (W05/W06/W07). No Lean was run.

Tests. T1 preselected cycle (choosing function carries a detector argument / hit assumed). T2 matched column
(read/probe defined as the dual of the column it detects). T3 target defined as source image (or too weak to be the
target). T4 separation from pulses alone. T5 arithmetic re-derived. T6 circular source acquisition. T7 owner
fidelity at the pinned line. Verdicts: PASS / FAIL / OPEN (correctly labelled as open, nothing acquired) / NOTE.

## 1. Table

| item | claim | test | verdict | evidence |
|---|---|---|---|---|
| W03 §2(b) | parameter read linear in `m`; sensitive ⟺ some component visible | T5 | PASS | C1: 2000 trials, 0 violations |
| W03 §2(b) | `QBlindBank`, `bank_hit_forces_visible_atom`: hit on a q-blind bank forces a visible atom in it | T1 | PASS | `native_bank_hit_atom` takes the hit as hypothesis (BankSearch:42-45); W03 labels the hit "must be PROVED", never hypothesised |
| W03 §2(b) | range-separating detector (`separating_read (range cl)`) reads 0 on every cycle; QFSL ⟺ Hodge | T2,T6 | PASS | W03 names the trap itself; `source_iff_hodge` :51-70 confirmed |
| W03 §2(c) Cl.1 | `t ↦ q(cl W_i(t))` locally constant; totals conserved | T4 | PASS | obstruction by flat-family continuity, no separation inferred |
| W03 §2(c) Cl.2 | `Q(J(m)) − Q(I) = −Σ m_i^{p−c} q([W_i])`: amplifies, never creates | T1,T5 | PASS | length `m^{p−c}` confirmed (C5, W06 H(n)); bank is supplied, no acquisition claimed |
| W03 §2(c) Cl.3 | blindness `deg_H Z ≥ 6 p! √ℓ`, `H^{2p} = 9(2p)!`, thresholds `ℓ ≥ 10`, `ℓ > 5184`, `ℓ > 2073600` | T5 | PASS | C2–C4; `p!` coefficient = `binom(p,1)·(p−1)!` (C15) |
| W03 §2(c) | `BoundedGeometricDegreeCharge.class_degree` is "the owner's native degree law" | T7 | NOTE | it is a FIELD of a supplied structure (FinWeightGeometricDegree:53-60), not a theorem; W03's use ("acquires nothing") is right |
| W03 §5 | `UniversalQBlindBankHit` as "OPEN TARGET" | T1,T3 | **FAIL** | `∃ q` (not `∀ q`) and `∃ λ` after `q`: holds at a non-Hodge chart (repair R1) |
| W04 §3 L1 | `P = prior (n+1)` | T7 | PASS | `recovery` WF:170-191, `recover_on_X` WF:221-249 confirmed |
| W04 §3 L2 | chain formula, `κ_{j,i}` homogeneous of degree `j`, receipt homogeneous of degree `n(n−1)/2` | T5 | PASS | C8 (300 trials), C14 (n ≤ 5) |
| W04 §3 L3 | `δ(F^[j]z) = δz·(Σ k_i μ_i)^j`; product-phase multiplier `d_g^p·deg_H V` | T5 | PASS | C9 (300 trials) |
| W04 §3 L4 | `n+1 ≤ finrank U`; owner fuel loose by 2 | T5 | PASS | C13b |
| W04 §3 L5 | rank-one receipt has k-degree ≤ `n−1`; first nonzero `k ≤ n` | T5 | PASS (bound) / FAIL (proof) | C10/C16: 589 trials incl. structured cases, max degree exactly `n−1`; C11: 359/359. Written count is incomplete (repair R3) |
| W04 §4 | `P ⊆ A = range cl ∩ U`; recursion acquires nothing outside `A` | T7,T6 | PASS | `native`/`pin` WF:504-507, 526-529; `hodgeOrbit_algebraic` KrylovFinale:113-119 |
| W04 §4 (IIb) | transfer pair `T = transferPair g c`, `g(cl b)=1`, `g(cl c)=0`, not realised by any word | T2 | PASS (as obstruction) | `g` is built from `cl b`, `cl c` at WF:653-656 — a matched column; W04 uses it only to state the trap, never as a hit |
| W04 §4 | trap "closed exactly by a word realising the transfer pair on points" | T2 | **FAIL** (overclaim) | both directions shown are the same implication; closing needs any licensed `g'⊗α` with `g'(u)≠0` (W01 `Probe`), not the matched `g` (repair R4) |
| W04 §4 | compiler + live seed ⇒ certificate ⟺ `A = U` | T6 | PASS | licence on letters `(∫·θ)⊗y`, `θ,y∈A`; produces a certificate, never a class outside `A` |
| W04 §5 | `deg_H V = d^p h − Σ_{k≤p−c} C(p,c+k) d^{p−c−k} ∫_Z s_k(N)H^{…}`; primitive read `Q(I)` d-independent | T5 | PASS | C7 Chow model of `Bl_{P^c}P^{2p}`, all `p≤4` |
| W04 §5,§9 | "`X = P^4, Z = P^2` gives `5d² − 1`" | T5 | **FAIL** | computed `d² − 1` (h = ∫_{P⁴}H⁴ = 1); repair R2 |
| W04 §5 | escape via product-phase letter needs `Q(I) ≠ 0` | T1 | OPEN | centre `I` must be q-visible; W04 lists "existence of a centre with `Q(I)≠0`" as open; no q-blind `I` constructed |
| W04 §8 | `positive_step_rank_one` | T5 | **FAIL** at `n = 0` | `∃ k, 0 < k ≤ 0` is empty; repair R5 |
| W04 §8 | `degree_acquisition_orbit`, `orbit_eq_prior`, `product_phase_letter_licensed` | T7 | NOTE | argument-order glitches: `fuse z v f w n` → `fuse v f w n` (WF:50), `weights z v n w` → `weights n w` (WF:113) |
| W05 §1 | dictionary DOT → owner (18 rows) | T7 | PASS | every cited line opened at HEAD; all files byte-identical to `a0e6144c` |
| W05 §2 R1 | a shared component `z` of a pure p-cut is a `CodimensionPoint` | T1 | PASS | `z` is an INPUT; realisation only, no visibility claimed |
| W05 §2 | every owner producer of a grade-p point takes the point as input | T7 | PASS | `actual_projective_global_sharp_cut` :208-210 `(x : X) (hp)`; `finite_from_empty_bank` :112-118 needs the empty cut |
| W05 §2(d) | `globalCut_nonempty` | T6,T3 | PASS | pure dimension theory; no `q`, no Hodge class; gives no q-visibility (W05 says so) |
| W05 §4 | filter `= ∅` for `G = X₂`, `1 = 1` for `G = X₀`; counts 200/0, 9/12 | T5 | PASS | `u` uniform on 19 values, node hit rate 1/19 ≈ 10.5/200 |
| W06 §2 | `ℓ(S/K) = C(m+r−1,r)`, `H(n)`, `e(K) = m^{p−c}`, cases A/B/C, `H = 3,13,34,70,125` | T5 | PASS | monomial enumeration, 192 cases, 0 mismatches; `SamuelResidual` finite difference `= m^r` |
| W06 §2 | "`gr K` has Hilbert function `2n+2`" for `K=(x,y²)` | T5 | NOTE | gr dims are `2,2,3,4,…`; `e(K)=2`, `F=2P¹`, `F²=−2` are consistent; phrase not reproducible |
| W06 §3 | L1 recovery `v_i = −(f(2_i)−f(1))/(2^d−1)`; L2 superincreasing dominance | T5 | PASS | 1000+1000 trials |
| W06 §3 | `pushRead d base vis m := base − Σ vis i · m i^d` | T2 | PASS (caveat) | defined from the columns; legitimate only as normal form of the PROVED identity `Q(J(m)) = Q(I) − Σ m_i^d q([W_i])`, never as definition of the geometric read |
| W06 §0.4 | `stalkLength J η_W = ⊤`, `pulseCycle_exact` rejects `J` | T7 | PASS | `(hfinite : ∀ x ∈ S, stalkLength I x ≠ ⊤)` at :171 |
| W07 §2 Thm A, §4 L | read of a pushed cycle is the coefficient-weighted sum of atom reads | T2,T4 | PASS | `packet_roundtrip`, `linearMap_realizeFiniteCodimensionPresentation` :135-141; detector independent |
| W07 §3 Thm M | mixed push `(−1)^{p−1}(2^p[Z]+Σ_{nonshared}[W])`; non-shared reads cancel via `q([Y_i]) = 0` | T4,T5 | PASS | 4000 random banks, 0 violations; `Σ_{a=1}^{p−1}C(p,a) = 2^p−2` |
| W07 §3 | instance `Y₁ = V(u + v x₄, u x₂ + v)`, "`cl[Y_i] = H²`", `Q = −2` | T5 | **FAIL** | rows have bidegrees `(1,0,1,1)`, `(1,1,1,0)`: not sections of `|H|`; bihomogenised `q(cl Y_i) = 1`, `Q = −4` (repair R6) |
| W07 §4 E1 | `q(E²) = 2`, bank reads 0, residual prime read 1 | T5 | PASS | Chow model of `(P¹)⁴`; `α` primitive |
| W07 §4 E2 | `α = h₁²h₂ − h₁h₂²` on `P³×P³` "(`α·H = 0`)", `Q(I_C) = 2` | T5 | **FAIL** | `α·H = h₁³h₂ − h₁h₂³ ≠ 0`; repair R7 (primitive `α'`), conclusion survives |
| W07 §1 | no blow-up push-forward in owner Lean; `IsBlowup` absent | T7 | PASS | `git grep` at HEAD: 0 owner files; `SchemeBlowupGysin` docstring :418-421 confirmed |
| W07 §7 | `residual_hit_of_blind_bank`, `read_of_pushed_cycle` proofs | T7 | NOTE | `read_sum q H.cycleClass …` lacks the grade `p` (`H.cycleClass p`); statements fine |

## 2. FAILURES: smallest repair or exact obstruction

**R1 (W03 `UniversalQBlindBankHit`, T1/T3).** Counter-model: `E = U = ℚ²`, `cl t = t₁e₁`, one atom `x₀` with
`cl(pt x₀) = e₁`, `Λ = Unit`, `β = {x₀}`. For `α = e₂` take `q = (1,1)`: `q α = 1 ≠ 0` and `q(cl(bank)) = 1 ≠ 0`.
The target holds while `e₂ ∉ range cl`, so it implies neither `ChartHodgeStatement` nor the GST target. Cause: with
`∃ q` the detector is chosen to see both `α` and the bank; with `∃ λ` after `q` the bank can be preselected.
Smallest repair (target below, S15): quantify `∀ q`, and choose the bank element from `α` alone, never from `q`.

**R2 (W04 `5d² − 1`).** `deg_H V = d^p·h − Σ …` with `h = ∫_{P⁴}H⁴ = 1`, `c = p = 2`, `s₀ = 1`,
`∫_{P²}H² = 1` gives `d² − 1` (values `0, 3, 8` at `d = 1, 2, 3`; `d = 1` is not ample: `(H−E)² = 0`).
`5d² − 1` would need `h = 5`. The general formula and the Chow model agree (C7); only the instance is wrong.

**R3 (W04 Lemma 5 proof gap).** The "pairwise different `a`" estimate gives degree
`Σ_{j∈S}(j − a_j) ≤ m(n−m)` (S = B-carrying columns), which is `4 > 3` at `n = 4, m = 2` and `⌊n²/4⌋` in general.
What cancels: with `col_j − A^j z = Σ_a C_{j,a}(k)·A^a b` one has `C_{j,a} = D_{j−a}` (Hankel, C18, from
`Σ_j t^j col_j = Z(t) + tk·gZ(t)·B(t)/(1 − tk·gB(t))`, `Z = Σ t^j A^j z`, `B = Σ t^j A^j b`), and the leading
matrix `D_{m} ∋ k^m g(z)g(b)^{m−1}` is rank one, so its `m×m` minors vanish (C19). The integrator must prove the
cancellation at every degree layer, or use the Hankel form directly; the bound itself is solid (C10, C16).

**R4 (W04 "closed exactly").** Shown: word `W` agreeing with `T.cohomologyOperator` on all point classes ⇒
`point_adjust` (WF:572-580) ⇒ `T` licensed ⇒ `T u = g(cl b)·α = α ∉ P`, contradicting `stuck`. The converse
("no trap ⇒ some word agrees with `T`") is not stated or proved, and is not needed: any licensed `g'⊗α` with
`g'(u) ≠ 0` closes the trap. Repair: replace "exactly" by "sufficiently", and take as the closing input
W01's `Probe` (any `g'`), which is free of the matched column `g(cl b) = 1, g(cl c) = 0`.

**R5 (W04 `positive_step_rank_one`).** Add `0 < n` (or conclude `k ≤ max 1 n`). For `n ≥ 1` the polynomial has
degree ≤ `n−1`, is nonzero at `0`, hence cannot vanish on `{1,…,n}`.

**R6 (W07 §3 instance).** `u ∈ H⁰(O(1,0,0,0))`, `v x₄ ∈ H⁰(O(0,0,1,1))`: the sum is not a section of any line
bundle. Bihomogenised rows `X₁Y₃Y₄ + X₃X₄Y₁` and `X₁X₂Y₃ + X₃Y₁Y₂` cut `Y₁` with
`cl Y₁ = (h₁+h₃+h₄)(h₁+h₂+h₃)` and `q(cl Y₁) = 2 − 1 − 1 + 1 = 1 ≠ 0`, so the ambient constraint fails and
`Q = −q[Y₁] − 2q_Z − q[Y₂] = −4`. Repair: either declare the example local and treat `cl[Y_i] = H²` as the
hypothesis of Theorem M(4), or use rows of `|H|`: `u·a + v·b` with `a,b ∈ H⁰(O(0,1,1,1))`,
e.g. `a = D = s₂s₄+t₂t₄`, `b = s₂t₄`, `c = t₂s₄` (Jacobian `aD − bc ≠ 0` at `η_Z`), and check that `Y₁∩Y₂`
has no further codimension-2 component.

**R7 (W07 E2).** On `P³×P³` the primitive line in `H⁶` for `H = h₁+h₂` is spanned by
`α' = h₁³ − h₁²h₂ + h₁h₂² − h₂³` (kernel of `·H`: `a+b = b+c = c+d = 0`). With `q' = ∫α'·(·)`:
`q'([ℓ×Q]) = 2`, `q'([P²×c₁₁]) = −2`, `q'(π_*E³) = −2 + 4 = 2`, `Q(I_C) = (−1)³·2 = −2 ≠ 0`, bank read
`q'([W]) = 2 − 2 = 0`, type `(d,d)` carriers read `0`. The conclusion (nonzero full push over a blind bank)
survives with these numbers; the stated `α` is not primitive and `Q(I_C) = 2` is not the product-phase read.

## 3. Claims that survive all tests (candidate Lean propositions, GLM-PROPOSED, unchecked)

```lean
-- S1 (W03 b, W07 L0). Mathlib only.
theorem read_sum {C E : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup E] [Module ℚ E]
    (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) {ι : Type*} (s : Finset ι) (w : ι → C) (λ : ι → ℚ) :
    q (cl (∑ i in s, λ i • w i)) = ∑ i in s, λ i * q (cl (w i)) := by simp [map_sum, map_smul, smul_eq_mul]

-- S2 (W03 b). Sensitive parameter ⟺ visible component (rational or ℕ weights).
theorem sensitive_iff_visible {C E : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup E] [Module ℚ E]
    (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) {ι : Type*} (s : Finset ι) (w : ι → C) :
    (∃ m : ι → ℚ, q (cl (∑ i in s, m i • w i)) ≠ 0) ↔ ∃ i ∈ s, q (cl (w i)) ≠ 0

-- S3 (W03 b, owner types). A hit on ANY supplied bank forces a visible atom in it.
theorem bank_hit_forces_visible_atom {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (s : Finset (CodimensionPoint V.X p)) (w : CodimensionPoint V.X p → ℚ)
    (hit : q (H.cycleClass p (GSTNativeBankSearch.bank s w)) ≠ 0) :
    ∃ x ∈ s, w x ≠ 0 ∧ q (H.cycleClass p (codimensionPointCycle V.X p x)) ≠ 0

-- S4 (W03 trap). A detector annihilating range cl reads 0 on every cycle.
theorem range_blind_detector_reads_zero {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (hq : ∀ y ∈ LinearMap.range (H.cycleClass p), q y = 0) (Z : codimensionCycles V.X p) :
    q (H.cycleClass p Z) = 0 := hq _ ⟨Z, rfl⟩

-- S5 (W04 L3). Degree law for δ-proportional letters (WF `fuse v f w n`).
theorem degree_acquisition_orbit {H : Type*} [AddCommGroup H] [Module ℚ H] (z : H) (v : ℕ → H)
    (f : ℕ → H →ₗ[ℚ] ℚ) (w : ℕ → ℕ) (n : ℕ) (δ : H →ₗ[ℚ] ℚ) (lam : ℕ → ℚ)
    (hprop : ∀ i < n, f i = lam i • δ) (j : ℕ) :
    δ ((GSTSConstructionField.QuantaFlux.Fusion.fuse v f w n)^[j] z) =
      δ z * (∑ i : Fin n, (w i.val : ℚ) * (lam i.val * δ (v i.val))) ^ j

-- S6 (W04 L5, repaired). Rank-one grid; degree of the receipt in k is ≤ n - 1.
theorem positive_step_rank_one {H : Type*} [AddCommGroup H] [Module ℚ H] {n : ℕ} (hn : 0 < n)
    (z : H) (q : Fin n → H →ₗ[ℚ] ℚ) (A : Module.End ℚ H) (g : H →ₗ[ℚ] ℚ) (b : H)
    (h : GSTPermanentDivision.S.Global.receipt z q A ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ GSTPermanentDivision.S.Global.receipt z q (A + (k : ℚ) • g.smulRight b) ≠ 0

-- S7 (W04 L1). Orbit span of the fused word equals the prior span.
theorem orbit_eq_prior {H : Type*} [AddCommGroup H] [Module ℚ H] (z : H) (v : ℕ → H) (f : ℕ → H →ₗ[ℚ] ℚ)
    {n : ℕ} {w : ℕ → ℕ} (hw : GSTSConstructionField.QuantaFlux.Fusion.weights n w)
    (ok : GSTPermanentDivision.S.Global.receipt z (GSTSConstructionField.QuantaFlux.Fusion.probes f n)
      (GSTSConstructionField.QuantaFlux.Fusion.fuse v f w n) ≠ 0) :
    Submodule.span ℚ (Set.range (fun j : ℕ =>
      (GSTSConstructionField.QuantaFlux.Fusion.fuse v f w n)^[j] z)) =
    GSTSConstructionField.QuantaFlux.Fusion.prior z v (n + 1)

-- S8 (W04 §4). Trap ⟹ source failure or an algebraic residual class (restatement of OW `failure_split`).
theorem trap_forces {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
    [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)] (a : codimensionCycles V.X p)
    (ha : H.cycleClass p a ∈ rationalHodgeSubspace (H.hodgeBigrading p)) (hz : H.cycleClass p a ≠ 0)
    (fail : ¬ ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic) :
    (∃ α : ClassicalHodgeFiber V H p, α.val ∉ LinearMap.range (H.cycleClass p)) ∨
    ∃ b : codimensionCycles V.X p, H.cycleClass p b ∈ AlgebraicHodgeSubspace V H p ∧ H.cycleClass p b ≠ 0

-- S9 (W06 L1/L2). Abstract normal form of the PROVED identity Q(J(m)) = Q(I) − Σ m_i^d q([W_i]).
theorem pushRead_recovery {B : Type*} [Fintype B] [DecidableEq B] {d : ℕ} (hd : 0 < d) (base : ℚ)
    (vis : B → ℚ) (i : B) :
    let f := fun m => base - ∑ j, vis j * (m j : ℚ) ^ d
    -(f (Function.update 1 i 2) - f 1) / ((2 : ℚ) ^ d - 1) = vis i
-- S9b: dominance `|base| + Σ_{j≠i₀} |vis j| m j ^ d < |vis i₀| m i₀ ^ d → f m ≠ 0` (W06 §6).

-- S10 (W06 §2, binomial identities behind the length law; numeric C-W06).
def SamuelResidual (c r m : ℕ) : Prop := 0 < r → 0 < m → let p := c + r
    let H : ℕ → ℕ := fun n => ∑ k ∈ Finset.Icc 1 n, (n - k + c - 1).choose (c - 1) * (m * k + r - 1).choose r
    ∑ i ∈ Finset.range (p + 1), (-1 : ℤ) ^ (p - i) * (p.choose i : ℤ) * (H (i + 1) : ℤ) = (m ^ r : ℤ)
def ColengthResidual (r m : ℕ) : Prop :=
  ((Finset.univ : Finset (Fin r → Fin m)).filter fun β => ∑ j, (β j : ℕ) < m).card = (m + r - 1).choose r

-- S11 (W07 L1–L4). Residual-blind decomposition; mixed law; residual hit over a blind bank.
theorem fullPush_ne_zero_iff {C E : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup E] [Module ℚ E]
    (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) {ι : Type*} (s : Finset ι) (w : ι → C) (λ : ι → ℚ) (ρ γ : C)
    (hγ : γ = ∑ i in s, λ i • w i + ρ) (hρ : q (cl ρ) = 0) :
    q (cl γ) ≠ 0 ↔ ∃ i ∈ s, λ i * q (cl (w i)) ≠ 0
theorem mixed_read_eq_shared_excess {ι : Type*} [Fintype ι] (qW : ι → ℚ) (S : Finset ι) (e₁ e₂ e₁₂ : ι → ℚ)
    (hout : ∀ i, i ∉ S → e₁₂ i = e₁ i + e₂ i) (hY₁ : ∑ i, e₁ i * qW i = 0) (hY₂ : ∑ i, e₂ i * qW i = 0) :
    ∑ i, e₁₂ i * qW i = ∑ i in S, (e₁₂ i - e₁ i - e₂ i) * qW i
-- S11c (owner types): `q (cl Z) ≠ 0`, `Z = bank s w + ρ`, bank blind ⇒ `∃ x ∈ (presentationOfNativeCycle V.X p ρ).support, q (cl (pt x)) ≠ 0` (W07 `residual_hit_of_blind_bank`).

-- S12 (W05 R1). A shared component of a pure p-cut is a native codim-p point (unconditional glue).
theorem realize_shared {X : Scheme.{0}} {k N M p : ℕ} (e : X ⟶ Proj (grade (σ := Fin (k + 1)) (K := ℂ)))
    [IsClosedImmersion e] [IsNoetherian X] (f : X ⟶ Spec (.of ℂ)) [Smooth f]
    (F G : Fin p → MvPolynomial (Fin (k + 1)) ℂ) (hF : ∀ i, (F i).IsHomogeneous N)
    (hlow : ∀ x ∈ globalCut e F, (p : ℕ∞) ≤ Order.coheight x) (z : X)
    (hzF : z ∈ mixedBank (supportIdeal e F)) (hzG : z ∈ globalCut e G) :
    ∃ W : CodimensionPoint X p, (W : X) = z ∧ ∀ i, F i ∈ (e z).asHomogeneousIdeal ∧ G i ∈ (e z).asHomogeneousIdeal

-- S13 (W05 OPEN, never an axiom). Nonemptiness of a p-row positive-degree cut on X of dimension ≥ p.
theorem globalCut_nonempty (V : SmoothProjectiveComplexScheme) (p N : ℕ) (hN : 0 < N)
    (htop : ∃ y : V.X, (p : ℕ∞) ≤ Order.coheight y)
    (F : Fin p → MvPolynomial (Fin (V.projective.n + 1)) ℂ) (hF : ∀ i, (F i).IsHomogeneous N) :
    (globalCut V.projective.immersion F).Nonempty

-- S15 (repaired universal target, replaces W03 `UniversalQBlindBankHit`). The bank family is fixed by (V,H,p)
-- with no detector argument; the element is chosen from the prescribed class α alone; the hit for EVERY q is then
-- arithmetic (S1). Implies ChartHodgeStatement V H p; preselection through q is impossible by the type.
structure QBlindBank (X : Scheme) (p : ℕ) (Λ : Type*) where
  bank : Λ → Finset (CodimensionPoint X p)
def QBlindUniversalBank (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (Λ : ℕ → Type*)
    (B : ∀ p, QBlindBank V.X p (Λ p)) : Prop :=
  ∀ p : ℕ, ∀ α ∈ rationalHodgeSubspace (H.hodgeBigrading p),
    ∃ λ : Λ p, ∃ w : CodimensionPoint V.X p → ℚ,
      H.cycleClass p (GSTNativeBankSearch.bank (B p).bank λ w) = α
theorem chartHodge_of_qBlindUniversalBank (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (Λ : ℕ → Type*) (B : ∀ p, QBlindBank V.X p (Λ p)) (h : QBlindUniversalBank V H Λ B) (p : ℕ) :
    ChartHodgeStatement V H p := by
  intro α hα
  obtain ⟨λ, w, hw⟩ := h p α hα
  exact ⟨GSTNativeBankSearch.bank (B p).bank λ w, hw⟩
```

## 4. T7 citation log

Verified at the pinned lines (statement says what the note claims): W03 19/19 rows; W04 WF 17, 21-23, 48-56,
101-103, 113-114, 124-150, 170-191, 221-249, 260-268, 271-275, 295-304, 342-351, 410-415, 445-460, 480-488,
491, 504-529, 557-560, 572-580, 599-606, 626-643, 653-662; PGM 11, 13-15, 42-44, 119-120, 161, 175, 202-206,
217-220; OW 19-26, 96; QFSL 86-89, 105-120; QFC 17-20, 141-145, 153-155; W05 all rows incl. Mathlib
`IdealSheafData`; W06 all rows; W07 all rows incl. Mathlib `AlgebraicCycle_Basic.lean:55-56, 69-71`.
Mismatches / imprecisions found:
1. W04 §4 cites `WF:513-515` for "every licensed rank-one fold keeps `u` in `P`"; 513-515 is the strict-growth step
   of `cap`. The stuck clause is `WF:413-415`, `433-435`, `524`.
2. W03 cites `pulseCycle_difference` at `:187-211`; the theorem is `:187-205`.
3. W04 §8 signatures (`fuse z v f w n`, `weights z v n w`) do not match WF:50, WF:113 (see table).
4. W07 §7 proofs pass `H.cycleClass` without the grade `p`.
5. W06 "`gr K` Hilbert function `2n+2`" — not the Hilbert function of `gr_K S` (see table).
No note misquotes an owner STATEMENT; every "ABSENT" claim of W05/W07 (no `RegularSequence`, no norm, no
idempotent, no `IsBlowup`, no blow-up push) was confirmed by `git grep` at HEAD.

## 5. Summary for the integrator

* No note assumes a q-visible bank, a live seed or a Hodge class in `range cl` to produce one (T6 clean). Every
  "hit" in W03–W07 is either a hypothesis of a conditional lemma or labelled OPEN.
* The matched column `g(cl b) = 1, g(cl c) = 0` (WF:653-656) appears only as Astra's trap obstruction (W02, W04);
  no construction uses it as a hit. The compiler probe `θ = u` is legitimate: `∫u² ≠ 0` is Hodge–Riemann, not a
  definition. Trap for the integrator: `pointRead x` and `detectorAt z` are functionals built from a cycle; a hit
  of `x` (resp. `z`) by them is matched by construction.
* Real defects: W03 universal target too weak (R1); W04 `5d² − 1` (R2), Lemma 5 proof gap (R3), "exactly" (R4),
  `n = 0` (R5); W07 §3 instance (R6) and E2 non-primitive `α` (R7). All repairs are local; no mechanism dies.
* Arithmetic confirmed: `m^{p−c}` (multiplicity, ≠ colength when `p−c ≥ 2`), `w_{p,c,l}` (4495 triples),
  `deg_H(π_*M^p)` (general formula), rank-one receipt degree `n−1`, Hilbert–Samuel `H(n)`, Theorem M, E1.
