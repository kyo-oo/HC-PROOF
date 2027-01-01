# W14 (B.14) — Symbolic-power mutation with independent local weights (GLM worker 14, 2027-01-01)

Labels: OWNER (file:line at HEAD 58c25b32) / GLM-PROPOSED (Lean, unchecked) / GLM-INFERENCE (paper) / OPEN.
Mathlib from /tmp/mathlib-src/mathlib4-4.33.0-rc2 (paths under `Mathlib/`). Pins: DOT `c928fd72` 0953-ist.md §2
"Actual SAME-SUPPORT symbolic cardinal navigation" (lines 32-36), 0923-ist.md §3 "One-shot cardinal navigation
constant" (line 71). Check, not a proof: `python3 -I /tmp/w14_check/check_w14.py` (monomial model, stalks,
7000 random abstract banks) — 0 failures. W06 §3 (L1-L4), W09, W11 §4 are not repeated.

## 0. Verdict

1. `Ideal.iPow` / `SymbolicPower` are ABSENT from the pinned Mathlib (the only "symbolic power" is a docstring,
   RingTheory/Polynomial/Eisenstein/Criterion.lean:52). The definition to add is `W14.symPow P m` (§1); the
   comaximality toolkit that IS present: `Ideal.isCoprime_of_isMaximal`, `Ideal.isCoprime_iff_sup_eq`,
   `Ideal.mul_eq_inf_of_coprime`, `Ideal.prod_eq_iInf_of_pairwise_isCoprime`, `Ideal.quotientInfEquivQuotientProd`.
2. Two corrections to the item's wording. (i) "comaximal" is too strong and not what is needed: the bank primes
   are pairwise INCOMPARABLE (OWNER `mixed_antichain`), and incomparability is exactly the hypothesis under which a
   symbolic power is a unit at the other primes (`§2 L2`). (ii) "`K(m)` is the unit ideal at every other point of
   `C`" is FALSE: `K(m)` is the unit ideal precisely off `⋃_i closure {W_i}` (the closed support of the bank), and
   at a non-generic point of `closure {W_i}` its stalk is `I_{W_i}`-primary. Smallest counter-model CM1 (§2.3).
   The push is unaffected (only the generic-point multiplicity `m_i^{p−c}` enters, W06 §2).
3. Independence (GLM-INFERENCE, exact): the stalk of `K(m)` at a prime `Q` depends on `m_i` only when
   `W_i ⊆ Q`. At `W_j` it is `(y)^{m_j}` regardless of the other weights; off the support it is the unit ideal.
   Consequently the read is additive with INDEPENDENT coordinates: `f(m) − f(m') = −Σ_i v_i (m_i^d − m'_i^d)`,
   and a one-coordinate step moves the read by `−v_i ((m_i)^d − 1)` alone (§3).
4. (b) `K(m)` and `J(m)` are Mathlib `Scheme.IdealSheafData`s built with instances the owner does not use:
   `K(m) = ⨅ i, (vanishingIdeal (closure {W_i})) ^ m_i`, `J(m) = N' ⊔ (K(m) * I ⊔ I ^ 2)`; then
   `I ^ 2 ≤ J(m) ≤ I` and `support J(m) = support I` by `support_sup`, `support_mul`, `support_pow` (§4).
   OWNER `supportIdeal` and `destroy` are `vanishingIdeal`s (reduced): they carry no `I²`.
5. (c) The N+1-phase decoding is unconditional (W06 L1). The superincreasing one-shot is a HIT whose schedule is
   computed from the visibilities it detects: as stated in the item (`M > (|base| + Σ_{i<N−1}|v_i|)/|v_{N−1}|`)
   it presupposes `v_{N−1} ≠ 0` and all `|v_i|`. Corrected: `i₀ := max {i : v_i ≠ 0}` dominates for
   `M^d > (|base| + Σ_{i<i₀}|v_i|)/|v_{i₀}|` (no reordering), and the difference read `f − base` needs no `base`.
   DOT's 0923 constant makes `M` uniform (`M^d > N·B`) under integrality of the `v_i` and a bound `B` (§5).
6. (d) Exact condition (§6): the navigation over a set `Λ` of achievable weights is a genuine acquisition iff
   some `v_i ≠ 0` AND `{(m_i^d)_i : m ∈ Λ}` is not annihilated by `v`; with `1` and all one-coordinate steps in `Λ`
   this is "some `v_i ≠ 0`". One global exponent (W11 `jumpRows`, a single `H^m`) forces `m_i = m_j` and reads
   `base − (Σ_i v_i) m^d`: blind whenever `Σ_i v_i = 0`, e.g. `v_i = −v_j` (CM2).

## 1. Target statement (Mathlib-level; no geometry in (c),(d))

```lean
namespace W14
open scoped BigOperators
/-- Symbolic power `P^(m) := P^m · R_P ∩ R`.  ABSENT from the pinned Mathlib. -/
def symPow {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] (m : ℕ) : Ideal R :=
  ((P ^ m).map (algebraMap R (Localization.AtPrime P))).comap (algebraMap R (Localization.AtPrime P))

/-- Two-prime intersection with independent weights. -/
def K {R : Type*} [CommRing R] (P₁ P₂ : Ideal R) [P₁.IsPrime] [P₂.IsPrime] (m₁ m₂ : ℕ) : Ideal R :=
  symPow P₁ m₁ ⊓ symPow P₂ m₂

/-- Bank ideal sheaf on the ORIGINAL scheme: `⨅ i, (reduced ideal of closure {W_i}) ^ m_i`. -/
def bankIdeal {X : Scheme.{0}} {B : Type*} [Finite B] (W : B → X) (m : B → ℕ) : X.IdealSheafData :=
  ⨅ i, Scheme.IdealSheafData.vanishingIdeal ⟨closure ({W i} : Set X), isClosed_closure⟩ ^ (m i)

/-- DOT's `J(m)`: preimage in `I` of `N' + K·(I/I²) ⊆ I/I²`  (`I² ⊂ J ⊂ I`). -/
def mutation {X : Scheme.{0}} (I N' K : X.IdealSheafData) : X.IdealSheafData := N' ⊔ (K * I ⊔ I ^ 2)

/-- (a) Independence at the ring level: the stalk of `K` at `P₁` is `P₁^m₁` and ignores `m₂` (and symmetrically). -/
theorem K_stalk_of_le {R : Type*} [CommRing R] {P₁ P₂ Q : Ideal R} [P₁.IsPrime] [P₂.IsPrime] [Q.IsPrime]
    (h₂ : ¬ P₂ ≤ Q) (h₁ : P₁ ≤ Q) (m₁ m₂ : ℕ) :
    (K P₁ P₂ m₁ m₂).map (algebraMap R (Localization.AtPrime Q)) = (P₁ ^ m₁).map (algebraMap R (Localization.AtPrime Q))
theorem K_unit {R : Type*} [CommRing R] {P₁ P₂ Q : Ideal R} [P₁.IsPrime] [P₂.IsPrime] [Q.IsPrime]
    (h₁ : ¬ P₁ ≤ Q) (h₂ : ¬ P₂ ≤ Q) (m₁ m₂ : ℕ) :
    (K P₁ P₂ m₁ m₂).map (algebraMap R (Localization.AtPrime Q)) = ⊤
/-- (a) Model `ℚ[x,y,z]` (`x y z : MvPolynomial (Fin 3) ℚ`; primality of the spans by `haveI` from `ℚ[z]`, `ℚ[y]`),
`W₁ = (x,y)`, `W₂ = (x,z)`: membership in `K`. -/
theorem model_mem (m₁ m₂ : ℕ) (a b c : ℕ) :
    x ^ a * y ^ b * z ^ c ∈ K (Ideal.span {x, y} : Ideal (MvPolynomial (Fin 3) ℚ)) (Ideal.span {x, z}) m₁ m₂
      ↔ m₁ ≤ a + b ∧ m₂ ≤ a + c
/-- (b) Same support and sandwich, sheaf level. -/
theorem mutation_le {X : Scheme.{0}} (I N' K : X.IdealSheafData) (hN' : N' ≤ I) : mutation I N' K ≤ I
theorem sq_le_mutation {X : Scheme.{0}} (I N' K : X.IdealSheafData) : I ^ 2 ≤ mutation I N' K
theorem support_mutation {X : Scheme.{0}} (I N' K : X.IdealSheafData) (hN' : N' ≤ I) :
    (mutation I N' K).support = I.support
/-- (c),(d) Abstract read `pushRead d base vis m = base − ∑ i, vis i * (m i : ℚ) ^ d` (W06). -/
theorem pushRead_sub_update {B : Type*} [Fintype B] [DecidableEq B] (d : ℕ) (base : ℚ) (vis : B → ℚ)
    (m : B → ℕ) (i : B) (k : ℕ) :
    pushRead d base vis (Function.update m i k) - pushRead d base vis m = -vis i * ((k : ℚ) ^ d - (m i : ℚ) ^ d)
theorem one_shot_iff {N : ℕ} {d : ℕ} (hd : 0 < d) (base : ℚ) (vis : Fin N → ℚ) :
    (∃ M : ℕ, 1 ≤ M ∧ pushRead d base vis (fun i => M ^ (i.val + 1)) ≠ base) ↔ ∃ i, vis i ≠ 0
theorem genuine_iff {B : Type*} [Fintype B] [DecidableEq B] {d : ℕ} (hd : 0 < d) (base : ℚ) (vis : B → ℚ)
    (Λ : Finset (B → ℕ)) (h1 : (1 : B → ℕ) ∈ Λ) (hsteps : ∀ i, Function.update 1 i 2 ∈ Λ) :
    (∃ m ∈ Λ, pushRead d base vis m ≠ base) ↔ ∃ i, vis i ≠ 0
end W14
```

## 2. (a) Independence of the local weights

**2.1 Symbolic powers: definition and four facts (GLM-INFERENCE; Lean route GLM-PROPOSED).**
`P^(m) := P^m R_P ∩ R = {a ∈ R : ∃ s ∉ P, s·a ∈ P^m}` (`W14.symPow`). Mathlib has no name for it.
* L0 `P^m ≤ P^(m)` and `P^(m)·R_P = P^m·R_P` (`Ideal.map_comap_le`, `Ideal.map_le_iff_le_comap`, Maps.lean:202, :76).
* L1 membership: `a ∈ P^(m) ↔ ∃ s ∈ P.primeCompl, s * a ∈ P ^ m` (`IsLocalization.mk'_eq_mk'_iff`, `IsLocalization.eq`).
* L2 unit away from the closure: `¬ P ≤ Q ⟹ (P^(m)).map (algebraMap R (Localization.AtPrime Q)) = ⊤` for prime `Q`.
  Proof: pick `t ∈ P \ Q`; `t ^ m ∈ P ^ m ≤ P^(m)` (L0) and `t ^ m ∉ Q` (primality); the image of `t ^ m` is a unit
  (`IsLocalization.AtPrime.isUnit_to_map_iff`, Localization/AtPrime/Basic.lean:157), so the image ideal is `⊤`
  (`Ideal.eq_top_of_isUnit_mem`, RingTheory/Ideal/Lattice.lean:55). Only `t ∉ Q` is used: this is why
  INCOMPARABILITY of the bank primes suffices and comaximality is not needed.
* L3 along the closure: `P ≤ Q ⟹ (P^(m)).map (algebraMap R (Localization.AtPrime Q)) = (P ^ m).map (…)`.
  Proof: `R_Q` is a further localization of `R_P` (at `Q·R_P`; `IsLocalization.isLocalization_isLocalization_atPrime_isLocalization`,
  Localization/LocalizationLocalization.lean:136, with `IsLocalization.AtPrime.orderIsoOfPrime`, AtPrime/Basic.lean:146),
  so `P^(m) R_Q = (P^(m) R_P) R_Q = (P^m R_P) R_Q = P^m R_Q` (`Ideal.map_map`).
* L4 (`Q = P`): `(P^(m)).map (algebraMap R (Localization.AtPrime P)) = (P ^ m).map (…)`.

**2.2 Two primes, two weights.** `K(m₁,m₂) := P₁^(m₁) ⊓ P₂^(m₂)` (`W14.K`). Localization commutes with `⊓`:
  `IsLocalization.map_inf (I J) : (I ⊓ J).map (algebraMap R S) = I.map … ⊓ J.map …` (Localization/Ideal.lean:88-89).
  With `P₁, P₂` incomparable (`¬ P₁ ≤ P₂`, `¬ P₂ ≤ P₁`):
  * at `Q := P₁`: `K(m₁,m₂) R_{P₁} = P₁^{m₁} R_{P₁} ⊓ ⊤ = P₁^{m₁} R_{P₁}` (L4 + L2) — `K_stalk_of_le`;
  * at `Q := P₂`: `K(m₁,m₂) R_{P₂} = P₂^{m₂} R_{P₂}` (symmetric);
  * at any prime `Q` with `¬ P₁ ≤ Q` and `¬ P₂ ≤ Q`: `K(m₁,m₂) R_Q = ⊤` (`K_unit`);
  * at any prime `Q ⊇ P₁`: `K(m₁,m₂) R_Q = P₁^{m₁} R_Q ⊓ (⊤ if ¬ P₂ ≤ Q else P₂^{m₂} R_Q)` (L3 + L2, transitivity).
  **Definition of "independent".** The right-hand side at `Q` involves `m_i` only for the indices with `P_i ≤ Q`.
  Hence for `j ≠ i`: `K(m₁, m₂) R_{P_j}` is independent of `m_i`, and `K(m₁,m₂) R_Q = R_Q` for every `Q` with
  `P₁ ⊄ Q`, `P₂ ⊄ Q`. For a finite bank `{P_i}` that is pairwise incomparable, `K(m) := ⨅_i P_i^(m_i)` satisfies
  `K(m) R_Q = ⨅_{i : P_i ≤ Q} (P_i^{m_i} R_Q)`; in particular `K(m) R_{P_j} = P_j^{m_j} R_{P_j}`.
* The bank is pairwise incomparable by an OWNER lemma: `mixed_antichain (I) {x y} (hx : x ∈ mixedBank I)
  (hy : y ∈ mixedBank I) (hxy : x ∈ closure {y}) : x = y` — GSTNativeActualMixedBranchBank.lean:52-62; the chart
  primes `chartPrime hU ⟨x, _⟩` (GSTNativeActualPrimeBank.lean:20) of two distinct bank points therefore satisfy
  `¬ P_i ≤ P_j` (`P_i ≤ P_j` would give `x ∈ closure {y}` by `Scheme.le_iff_specializes`, contrapositive).
  GLM-PROPOSED glue: `bankIdeal W m` with `W : B → X` injective on `mixedBank (supportIdeal e_C H')`.
* Owner stalk: `stalkIdeal I x = (I.ideal U).map (X.presheaf.germ U.1 x hx).hom` (GSTNativePulseCycleAssembly.lean:93-101);
  `stalkIdeal (bankIdeal W m) (W j) = ⨅ i, (stalkIdeal P_i (W j)) ^ (m i)` (`ideal_iInf`, `ideal_pow`,
  `IsLocalization.map_inf`, `Ideal.map_pow`) `= (chartPrime hU ⟨W j, _⟩).map (algebraMap _ _) ^ m j`, because the
  terms `i ≠ j` are `⊤` by L2 and `vanishingIdeal (closure {W j}) ≤ chartPrime` localizes to the maximal ideal
  (`Ideal.eq_of_le_of_height_le`-route of W09 §3(ii)). GLM-PROPOSED; OPEN: no Mathlib name for "the reduced ideal of
  `closure {W}` localized at `W` is the maximal ideal" was located beyond this route.

**2.3 The explicit model (check A1-A3).** `R = ℚ[x,y,z]`, `C = V(x)`, `W₁ = V(x,y)`, `W₂ = V(x,z)`,
  `P₁ = (x,y)`, `P₂ = (x,z)` (prime: quotients `ℚ[z]`, `ℚ[y]`). Incomparable (`z ∉ P₁`, `y ∉ P₂`) but NOT
  comaximal (`P₁ + P₂ = (x,y,z)`): this is the model showing that "comaximal" is the wrong hypothesis.
  `P_i ^ m` is `P_i`-primary (`R / P_i ^ m ≅ ℚ[v] ⊗ ℚ [u,v] / (u,v)^ m`, whose only associated prime is `P_i`), so
  `P_i^(m) = P_i ^ m` and `K(m₁,m₂) = (x,y)^{m₁} ⊓ (x,z)^{m₂}`. For monomials,
  `x^a y^b z^c ∈ K ⟺ a + b ≥ m₁ ∧ a + c ≥ m₂` (`model_mem`); generators `lcm (x^i y^{m₁−i}) (x^j z^{m₂−j}) =
  x^{max(i,j)} y^{m₁−i} z^{m₂−j}` (5488 monomials, 0 mismatches): `K(2,2) = (x², xyz, y²z²)`, `K(2,3) = (x³, x²z, xyz², y²z³)`.
  * Stalk at `W₁`: `(x,y)^{m₁} R_{P₁}` (multiply by `z^k`, a unit there, to enter `(x,z)^{m₂}`); at `W₂`:
    `(x,z)^{m₂} R_{P₂}`. Independent of the other weight (check A2).
  * At `Q = (y,z)` (contains neither): `x^{max(m₁,m₂)} ∈ K` is a unit, so `K R_Q = R_Q`.
  * CM1 (smallest counter-model to "unit at every other point of `C`"): at the origin `Q = (x,y,z) ⊇ P₁, P₂`,
    every generator of `K` lies in `Q`, so `K R_Q ≠ R_Q`; its stalk is `(x,y)^{m₁} R_Q ⊓ (x,z)^{m₂} R_Q`, an
    `(x,y,z)`-primary ideal. The origin is a point of `C = V(x)` outside the bank. Correct statement: `K(m)` is the
    unit ideal exactly on `C \ (V(W₁) ∪ V(W₂))`, i.e. `support (bankIdeal W m) = ⨆ i, closure {W i}`.
  * Grade: `P_i` has height 2, so this model has `p = 2`, `c = 1`, `d = 1`; the item's `p = 3` is inconsistent with
    `ℚ[x,y,z]` and these primes. For `p = 3, c = 1` (`d = 2`) the bank points must be closed points of the plane
    `C = V(x)`: `W₁ = (x,y,z)`, `W₂ = (x, y − 1, z)`. These ARE comaximal (`y − (y − 1) = 1 ∈ P₁ + P₂`;
    `Ideal.isCoprime_of_isMaximal`, RingTheory/Ideal/Operations.lean:725), so `K(m₁,m₂) = (x,y,z)^{m₁} * (x,y−1,z)^{m₂}`
    (`Ideal.mul_eq_inf_of_coprime`, :685), symbolic = ordinary (maximal ideals), same stalk law; only `m_i^d` uses `d`.
  * DOT's local form at `W₁` for `c = 1`: `I = (x)`, `N' = 0`, `J(m) = I² + K(m)·I = (x², x·K(m))`, and modulo `(x²)`
    only `x·y^{m₁}` survives from `x·(x,y)^{m₁}`: `J(m) R_{P₁} = (x², x y^{m₁})`, i.e. `(x_c², x_c (y)^{m_i})`, a function of `m₁` alone.

## 3. Independence of the coordinates of the read (GLM-INFERENCE)

DOT's law (PAID on paper; re-derived at the generic point in W06 §2): `Q(J(m)) − Q(I) = −Σ_i m_i^{d} q([W_i])`,
`d = p − c`. Write `f(m) = base − Σ_i v_i m_i^d` (`base := Q(I)`, `v_i := q([W_i])`, W06 `pushRead`).
* Why the coordinates are independent: the coefficient of `E_J^p − E_I^p` along `closure (W_j)` is computed in the
  bad-pivot chart over `η_{W_j}` (W06 §2: residual `K_j = (u, x_c, (y)^{m_j})`, `e(K_j) = m_j^{p−c}`); by §2.2 the
  stalk of `J(m)` at `η_{W_j}` is a function of `m_j` alone; the mixed terms `E_I^{p−k} F^k`, `k < p`, push to zero by
  dimension over each component (W06 §2), and distinct components are distinct in codimension `p`. So the read is
  ADDITIVE with no cross terms and each coefficient depends on one weight.
* Algebraic form (`pushRead_sub_update`): `f(m) − f(m') = −Σ_i v_i (m_i^d − m'_i^d)`; in particular
  `f(m with m_i := k) − f(m) = −v_i (k^d − m_i^d)`: a one-coordinate step moves the read by a quantity that
  involves no other weight. This is the exact meaning of "independent local weights".
* Monotonicity (hand lemma H1, §5): `d ≥ 1 ⟹ StrictMono (fun n : ℕ => (n : ℚ) ^ d)`. Hence if `v_i ≠ 0` and
  `k > m_i` the step is nonzero with sign `− sign v_i`; if `v_i = 0` no step in coordinate `i` moves the read (W06 M1).

## 4. (b) Coherence and same support

**4.1 What the owner's Lean has.** Mathlib `Scheme.IdealSheafData` (AlgebraicGeometry/IdealSheaf/Basic.lean:65):
  fields `ideal : ∀ U : X.affineOpens, Ideal Γ(X, U)`, `map_ideal_basicOpen`, `supportSet`. Instances/lemmas used:
  `SemilatticeInf` (:147), `Mul` (`ideal_mul` :422), `Pow` (`ideal_pow` :424), `ideal_iInf` over a finite index (:201),
  `vanishingIdeal : Closeds X → IdealSheafData X` (:565), `support : Closeds X` (:328), `support_sup` (:658),
  `support_mul` (:423), `support_pow` (:426), `support_antitone` (:384), `support_eq_bot_iff : support I = ⊥ ↔ I = ⊤` (:392),
  `mem_support_iff` (:337), `radical`/`support_radical` (:512, :526), `comap`/`map` (Functorial.lean:39, :100).
  OWNER: `supportIdeal e F := Scheme.IdealSheafData.vanishingIdeal ⟨globalCut e F, globalCut_closed e F⟩`
  (GSTNativeProperCutStep.lean:19-20) — REDUCED; `destroy I C := vanishingIdeal ⟨closure (I.support \ C.support), _⟩`
  (GSTNativeSupportIncidenceNavigation.lean:22-24) — REDUCED; `mixedBank I : Finset X` (GSTNativeActualMixedBranchBank.lean:21),
  `actual_select I T hT : ∃ A, (destroy I A).support = ⋃ x ∈ T, closure {x}` (:66-70) — a REDUCED sheaf with a
  prescribed support. None of these carries `I²`; `I`, `N'`, `K(m)`, `J(m)` are Mathlib `IdealSheafData`s the
  integrator must build (`mkOfMemSupportIff`, :357, with the `IsLocalization` compatibility proof).

**4.2 The objects (GLM-PROPOSED, instance-level).** `bankIdeal W m := ⨅ i, (vanishingIdeal ⟨closure {W i}, _⟩) ^ (m i)`
  is a finite `iInf` of powers of coherent ideal sheaves: coherent. `mutation I N' K := N' ⊔ (K * I ⊔ I ^ 2)` is a
  finite lattice/mul expression: coherent. Stalks are computed by the owner's `stalkIdeal` (GSTNativePulseCycleAssembly.lean:93).
* `I ^ 2 ≤ mutation I N' K` (`le_sup_right`). `mutation I N' K ≤ I` from `N' ≤ I`, `K * I ≤ I` (`Ideal.mul_le_right`,
  RingTheory/Ideal/Operations.lean:298) and `I ^ 2 ≤ I`.
* `support (mutation I N' K) = support I`: `support_sup`, `support_mul`, `support_pow` give
  `support N' ⊔ support K ⊔ support I ⊔ support I`, and `support N' ≤ support I` by `support_antitone hN'`. In
  particular `V(J(m)) = V(I) = C` and `J(m) = I` on `C \ support K(m)`.
* `support (bankIdeal W m) = ⨆ i, closure {W i}`: `support (A ⊓ B) = support A ⊔ support B` by `support_antitone`
  applied to `A ⊔ B ≤ A ⊓ B` and `A * B ≤ A ⊓ B` (`Ideal.mul_le_inf`, Operations.lean:438, through `ideal_le_def`),
  then induction on the finite bank. This is the corrected "unit off the bank".
* Local check (DOT's form): at `x ∈ C` with `I_x = (x₁, …, x_c)` a regular sequence and `N'_x = (x₁, …, x_{c−1})`
  a direct summand, `J_x = (x₁, …, x_{c−1}) + K(m)_x · (x₁, …, x_c) + (x_i x_j)`. At `η_{W_j}`: `K(m)_{W_j} = (y)^{m_j}`
  (§2.2) gives `(x₁, …, x_{c−1}, x_c², x_c (y)^{m_j})`. Off `⋃ V(W_i)`: `K(m)` is a unit, so `J(m) = I`.
  With `I_{W_j/X}` in place of `I_{W_j/C}` (as in `bankIdeal`, which lives on `X`) the extra terms
  `x_{i'} x_c^a y^b`, `a ≥ 1`, lie in `I²`, so the same form results.
* Rows version (W11 `jumpRows` with independent weights): `J(m) := (G₀, …, G_{c−2}) + G_{c−1} · (G_{c−1}, bankIdeal W m)`.
  `V(J(m)) = V(I)` as in W11 F2 (`G_{c−1}² ∈ J(m)`), `I² ⊆ J(m)` as W11 F1. W11's single-exponent
  `J_m = (G₀, …, G_{c−2}) + G_{c−1} (G, H^m)` is the case `m_i = m` for all `i` (its `K = (G, H^m)` has stalk
  `(y_1^m, …, y_{p−c}^m)`, integral closure `(y)^m`, same multiplicity, W06 §2). The bank `W : B → X` is
  `mixedBank (supportIdeal e_C H')`, a function of `(G, H')` only (W08 T1: no detector in the choosing function).

## 5. (c) One-shot read with superincreasing weights, and the N+1-phase decoding

Hand facts (Mathlib-only, proofs in §8): H1 `d ≥ 1 → StrictMono (fun n : ℕ => (n : ℚ) ^ d)`; H2 `0 < (2:ℚ) ^ d − 1`;
H3 `1 ≤ (M:ℚ) → (M:ℚ) ≤ (M:ℚ) ^ d`; H4 `∀ r : ℚ, ∃ M, r < (M:ℚ) ^ d` (unboundedness of the schedule).
* C1 (decoding, DOT's N+1 phases; W06 L1, not repeated): `v_i = −(f(2_i) − f(1)) / (2^d − 1)` with `2_i := update 1 i 2`
  (H2 makes the denominator nonzero); `f` is constant iff `v ≡ 0`. UNCONDITIONAL: no bound, no integrality, `N + 1`
  reads. It is the identification; the one-shot below is only a hit (W06 L4).
* C2 (one-shot, data-dependent schedule). Let `i₀ := max {i : v_i ≠ 0}` (no reordering) and `m(M)_i := M ^ (i + 1)`.
  If `(M:ℚ) ^ d > (|base| + ∑_{i<i₀} |v_i|) / |v_{i₀}|` then `f(m(M)) ≠ 0` and `sign f(m(M)) = − sign v_{i₀}`.
  Paper proof: put `T := (M:ℚ) ^ d ≥ 1`; then `|∑_{i<i₀} v_i T^{i+1}| ≤ (∑_{i<i₀}|v_i|) T^{i₀}` and
  `|base| ≤ |base|·T^{i₀}`, so `|base − ∑_{i<i₀} v_i T^{i+1}| < |v_{i₀}| T^{i₀+1}`, while the terms `i > i₀` vanish
  (W06 `pushRead_ne_zero_of_dominant` with `i₀` in place of the last index). Check C2: 2000 banks, 0 failures.
  The item's bound `M > (|base| + ∑_{i<N−1}|v_i|)/|v_{N−1}|` is the case `i₀ = N − 1`; by H3 it is sufficient, not
  necessary (the sharp bound is on `M^d`), and it presupposes `v_{N−1} ≠ 0`.
  Difference read: `f(m) − base = −∑_i v_i m_i^d` needs only `M^d > (∑_{i<i₀}|v_i|)/|v_{i₀}|`; the baseline `Q(I)`
  need not be known when the geometric read is `Q(J(m)) − Q(I)` (W07 §5).
* `one_shot_iff`: `(∃ M, 1 ≤ M ∧ f(m(M)) ≠ base) ↔ ∃ i, v_i ≠ 0`. `⇐` C2 + H4, `⇒` W06 `pushRead_const_iff`.
  No bound appears, but the witness `M` is a function of `(v, base)`: the schedule is computed from the very
  visibilities it is meant to detect. As a construction the one-shot is therefore CIRCULAR unless a priori bounds exist.
* C3 (DOT's "one-shot cardinal navigation constant", 0923 line 71). Assume `v_i ∈ ℤ` (`hint`), `|v_i| ≤ B`, `|base| ≤ B`,
  and `(N * B : ℚ) < (M:ℚ) ^ d`. Then `(∃ i, v_i ≠ 0) ↔ f(m(M)) ≠ base`, with `M` depending only on `(N, B)`.
  Proof: `|v_{i₀}| ≥ 1` and `|base| + ∑_{i<i₀}|v_i| ≤ N·B < M^d ≤ |v_{i₀}|·M^d`, so C2 applies; the converse is
  constancy. Check C3: 3000 banks, 0 failures. Integrality is cheap on paper: `q` takes rational values on the
  finitely generated group of integral cycle classes, which lie in `(1/n)ℤ` for some `n`, and replacing `q` by `n·q`
  changes no visibility (GLM-INFERENCE). The bound `B` is the real ASSUMPTION (comass of a representative of `q`
  times `deg_H` of the total cut, DOT §3 of 0923; W03 §2 Cl.3 states the degree side; W08 notes that
  `BoundedGeometricDegreeCharge.class_degree` is a field of a supplied structure, not a theorem). Without `hint` or
  `B` only `one_shot_iff` holds and the constructive route is C1.

## 6. (d) Failure mode for DOT, and the exact condition for a genuine acquisition

Let `Λ ⊆ (B → ℕ)` be the set of weight vectors the mutation can realise (`1 ∈ Λ`); `Genuine(Λ) := ∃ m ∈ Λ, f(m) ≠ base`.
* Exact condition (GLM-INFERENCE): `Genuine(Λ) ↔ ∃ m ∈ Λ, ∑_i v_i m_i^d ≠ 0` (`f(m) − base = −∑_i v_i m_i^d`), i.e.
  `v` does not annihilate the span of `{(m_i^d)_i : m ∈ Λ}`; `v ≠ 0` is necessary, so this is "some `v_i ≠ 0` AND
  the weights move a visible coordinate". "Weights chosen independently on the support" means that
  `Λ` contains `1` and every one-coordinate step `2_i`; then the condition is exactly `∃ i, v_i ≠ 0` (`genuine_iff`).
* Forced equal weights: if `Λ` is the diagonal (`m_i = c` for all `i`) the condition is `∑_i v_i ≠ 0`
  (`diagonal_genuine_iff`): every bank with `∑_i v_i = 0` reads `base` for all `c`.
* CM2 (`v_i = −v_j`): `B = {W₁, W₂}`, `v = (1, −1)`, `base = 3`, `d = 2`: `f(c, c) = 3` for every `c`; `f(1, 2) = 6`.
  The global constraint that forces `m₁ = m₂` is W11's `jumpRows`: ONE exponent `m` enters `H j ^ m` for every row, so
  every component of `V_C (H')` receives the same weight (`J_m = (G₀, …, G_{c−2}) + G_{c−1} (G, H^m)`). Replacing the
  single power by `bankIdeal W m` (§4.2) gives `f = base − m₁^d + m₂^d ≠ base` as soon as `m₁ ≠ m₂`.
* Why cancellation is forced for the independent detector on a complete-cut bank (W11 §4.4 step 4): if the bank is
  the full component set of the reduced `p`-row cut `(G, H')` (multiplicities `e_i = 1`), `∑_i [W_i]` is the ambient
  class and a detector annihilating `range cl` (W03 §2 Claim 1, W08 S4) has `∑_i v_i = 0`. For such `q` the
  single-exponent mutation is blind on the whole bank; visibility lives in opposite-signed pairs, visible only with independent weights.
* Genuine acquisition ⟺ `∃ i, v_i ≠ 0` AND independent weights on the visible coordinates. Both halves are needed:
  W06 M1 (`v = (1, 0)`: no schedule reaches `W₂`) and CM2 (visible pair, forced equal weights). Choosing weights
  from a read is legitimate; choosing the BANK from `q` is W08 T1 and is not done here (`W : B → X` is
  `mixedBank (supportIdeal e_C H')`, a function of `(G, H')`).

## 7. Paid / assumed / open

* PAID (OWNER): `mixedBank`, `mem_mixedBank`, `actual_support_decomposes`, `mixed_antichain` (GSTNativeActualMixedBranchBank.lean:21-62),
  `actual_select` (:66-70), `supportIdeal` (GSTNativeProperCutStep.lean:19-20), `destroy` (GSTNativeSupportIncidenceNavigation.lean:22-24),
  `stalkIdeal`, `stalkIdeal_eq` (GSTNativePulseCycleAssembly.lean:93-101), `chartPrime` (GSTNativeActualPrimeBank.lean:20).
* PAID (Mathlib): the `IdealSheafData` toolkit of §4.1; `IsLocalization.map_inf`; `Ideal.isCoprime_of_isMaximal`,
  `Ideal.isCoprime_iff_sup_eq`, `Ideal.mul_eq_inf_of_coprime`, `Ideal.prod_eq_iInf_of_pairwise_isCoprime`, `Ideal.map_pow`.
* PAID (DOT, paper): the difference law, the local form, the one-shot constant under integrality and a bound.
* GLM-INFERENCE: §2 L0-L4 and the stalk law; §3; C2, C3; CM1, CM2. GLM-PROPOSED: every Lean name of §1 and §8.
* ASSUMED: `RegularAt` at the bank (W09 §4); the geometric status of the difference read `Q(J(m)) − Q(I)` (W07 §5);
  `hint` and `B` of C3. OPEN: `symPow` as an owner-native definition with L1-L3 in Lean; "the reduced ideal of
  `closure {W}` localizes to the maximal ideal at `W`" beyond the W09 §3(ii) route; the Samuel-multiplicity bridge
  (W06 §5(ii)); a bank with a visible component (`ForcedJumpAcquisition`, W11 §1).
* Correction of the item: "comaximal" → incomparable (§2.1 L2); "unit at every other point of `C`" → unit off
  `⋃ closure {W_i}` (CM1); "`p = 3` with `W = (x,y), (x,z)` in `ℚ[x,y,z]`" → `p = 2` for those primes, closed
  points for `p = 3` (§2.3); "one-shot whenever some `v_i ≠ 0`" → data-dependent bound, uniform only under C3.

## 8. Candidate Lean for the integrator (GLM-PROPOSED, unchecked; no file written)

```lean
/-- H1 (`strictMono_nat_cast`, `pow_lt_pow_left`; the case `a = 0` is `Nat.pos_pow_of_pos`). -/
theorem strictMono_pow {d : ℕ} (hd : 0 < d) : StrictMono (fun n : ℕ => (n : ℚ) ^ d) := by
  refine strictMono_nat_cast.mp fun a b hab => ?_; rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Nat.cast_pos.mpr (Nat.pos_pow_of_pos _ hab)
  · exact pow_lt_pow_left (by exact_mod_cast Nat.succ_le_of_lt ha) (by exact_mod_cast hab)
theorem two_pow_sub_one_pos {d : ℕ} (hd : 0 < d) : 0 < (2 : ℚ) ^ d - 1 := by
  have := Nat.one_lt_two_pow hd; exact_mod_cast this          -- H2
/-- C2: the largest active index dominates; the schedule needs `(base, vis)`. -/
theorem one_shot_of_active {N : ℕ} {d : ℕ} (hd : 0 < d) (base : ℚ) (vis : Fin N → ℚ) (i₀ : Fin N)
    (hvis : vis i₀ ≠ 0) (hlast : ∀ j, i₀ < j → vis j = 0) (M : ℕ)
    (hM : (|base| + ∑ j ∈ Finset.univ.filter (· < i₀), |vis j|) / |vis i₀| < (M : ℚ) ^ d) :
    pushRead d base vis (fun i => M ^ (i.val + 1)) ≠ 0
/-- C3 (DOT's uniform constant): `M` depends on `(N, B)` only. -/
theorem one_shot_uniform {N : ℕ} {d : ℕ} (hd : 0 < d) {B : ℕ} (base : ℚ) (vis : Fin N → ℚ)
    (hint : ∀ i, ∃ k : ℤ, vis i = k) (hB : ∀ i, |vis i| ≤ (B : ℚ)) (hbase : |base| ≤ (B : ℚ)) (M : ℕ)
    (hM : ((N * B : ℕ) : ℚ) < (M : ℚ) ^ d) :
    (∃ i, vis i ≠ 0) ↔ pushRead d base vis (fun i => M ^ (i.val + 1)) ≠ base
/-- (d) Forced equal weights (W11 `jumpRows`, one exponent): blind exactly when the total visibility vanishes. -/
theorem diagonal_genuine_iff {B : Type*} [Fintype B] {d : ℕ} (hd : 0 < d) (base : ℚ) (vis : B → ℚ) :
    (∃ c : ℕ, pushRead d base vis (fun _ => c) ≠ base) ↔ ∑ i, vis i ≠ 0
end W14
```
Proof obligations. `one_shot_of_active`: W06 `pushRead_ne_zero_of_dominant` at `i₀` after `hlast` and W06 `hcast`
(`((M ^ (j+1) : ℕ) : ℚ) ^ d = ((M:ℚ)^d) ^ (j+1)`). `one_shot_uniform`: `i₀` maximal in the support (`Finset.max'`),
`|vis i₀| ≥ 1` from `hint`, then C2; converse W06 `pushRead_const_iff`. `diagonal_genuine_iff`: W06
`pushRead_diagonal` with `c = 2`. `genuine_iff`, `one_shot_iff`: §3, C2 + H4. `K_stalk_of_le`, `K_unit`: §2.1 L2-L4
with `IsLocalization.map_inf`. `model_mem`: `Ideal.mem_inf` (RingTheory/Ideal/Lattice.lean:85). H3, H4:
`one_le_pow_of_one_le`, `Nat.exists_nat_gt`. `support_mutation`: §4.2. `pushRead_sub_update`: W06 `pushRead_sub_one`.
