# W06 (A.6) — Track nonreduced lengths (GLM worker 06, 2027-01-01)

Labels: OWNER (quoted, file:line at HEAD 3be37040), GLM-PROPOSED (Lean, unchecked), GLM-INFERENCE (paper), OPEN.
Pins: DOT `c928fd72` `2027-01-01-0953-ist.md` §2/§3, `2027-01-01-0923-ist.md` §2. Standalone arithmetic CHECK
(not a proof): `python3 -I /tmp/w06_check/check_w06.py` — 0 mismatches (monomial enumeration, 3000 random reads).

## 0. Verdict

1. DOT's coefficient `m^{p−c}` is the Hilbert–Samuel MULTIPLICITY `e(K)` of the first-blow residual
   `K = (u_good, x_c, (y)^m)`; CONFIRMED on paper (§2) and by enumeration for all `c+r ≤ 5`, `m ≤ 6`.
2. The COLENGTH `ℓ(S/K) = binom(m+p−c−1, p−c)` is NOT `m^{p−c}` once `p−c ≥ 2` and `m ≥ 2` (first disagreement:
   `p=3, c=1, m=2`: colength 3, multiplicity 4). The two cases named in the item have `p−c = 1`, where they coincide.
3. The owner's only length record (`stalkLength`, hence `pulseCycle`) is the COLENGTH. So the owner's native
   multiplicity and DOT's push weight are different integers as soon as `p−c ≥ 2`. No Samuel multiplicity exists in
   the owner's Lean; that is the NEXT definition (§5).
4. `ℓ(R/J)` is infinite (`J` is `I`-primary, not `m`-primary), so `stalkLength (J) η_W = ⊤` and the owner's
   `pulseCycle_exact` hypothesis `stalkLength ≠ ⊤` (GSTNativePulseCycleAssembly.lean:171) REJECTS `J` at `η_W`.
5. Tracking: the read `f(m) = base − Σ_i v_i m_i^d` recovers every visibility exactly by `N` one-component steps
   `v_i = −(f(2_i) − f(1))/(2^d − 1)`; superincreasing weights give a one-read hit with `sign f = −sign v_last`.
   Cancellation is unavoidable exactly on equal-weight classes with zero total visibility, or for blind `v_i = 0`.

## 1. Owner names for lengths and multiplicities (item a)

| name | file:line | type / value | kind |
|---|---|---|---|
| `localizedLength (I : X.IdealSheafData) (U : X.affineOpens) (P : PrimeSpectrum Γ(X,U.1)) : ℕ∞ := Module.length (Localization.AtPrime P.asIdeal) (Localization.AtPrime P.asIdeal ⧸ (I.ideal U).map (algebraMap _ _))` | GSTNativePulseCycleAssembly.lean:16-20 | colength of the localized chart ideal | chart-ring integer (ℕ∞) |
| `stalkLength (I) (x : X) : ℕ∞ := Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ stalkIdeal I x)`; `stalkLength_eq_localizedLength` | :121-122; :124-143 | colength in the stalk; equals `localizedLength` at the chart point | chart-ring integer (ℕ∞) |
| `bankCycle (S : Finset X) (m : X → ℚ) : AlgebraicCycle X ℚ := ∑ x ∈ S, Function.locallyFinsuppWithin.single x (m x)` | :49-50 | ℚ-coefficient cycle | cycle multiplicity |
| `pulseCycle (I) (S) : AlgebraicCycle X ℚ := bankCycle S (fun x => (stalkLength I x).toNat)` | :165-166 | coefficient at `x` is `(stalkLength I x).toNat` (ℕ cast to ℚ) | cycle multiplicity in `codimensionCycles X p` (Submodule ℚ of `AlgebraicCycle X ℚ`, GSTGeometricRealizationStage2D.lean:42-44) |
| `pulseCycle_exact … (hfinite : ∀ x ∈ S, stalkLength I x ≠ ⊤) : … (pulseCycle I S) x = (stalkLength I x).toNat` | :168-183 | finiteness is a HYPOTHESIS | record of colengths |
| `pulseCycle_difference … (hbase : ∀ x ∈ S, stalkLength I x = 1) (hswitch : ∀ x ∈ S, stalkLength J x = if x = w then 2 else 1) : pulseCycle J S − pulseCycle I S = single w 1` | :187-205 | the owner's "1→2" cardinal step, on COLENGTHS | difference of cycle multiplicities |
| `localized_cut_length (J) (hJ : J.map … = m P) : Module.length (R P) ((R P) ⧸ J.map …) = 1`; `actual_local_cut`, `actual_counted_local_cut`, `actual_regular_local_cut` | GSTNativeLocalCutGeneration.lean:79-85; :87-97; :101-108; :110-121 | REDUCED length only (= 1) | chart-ring integer |
| `chart_bank_stalk_length_one … : Module.length … = 1` | GSTNativeCoherentBankStalk.lean:83-93 | reduced bank pulse | chart-ring integer |
| `chartLengthPacket (U) (m : CodimensionPoint X p → ℕ) (S) (hs) : Packet X p`; `finite_multiplicity_glue … ∃! w : Packet X p, ∀ i x, … pointRead x (realizeFiniteCodimensionPresentation X p w) = (m i x : ℚ)` | GSTNativeStalkPacket.lean:47-57; :66-101 | ℕ multiplicities glued to ℚ packets | cycle multiplicity |
| `actual_jacobian_length_glue … (hfinite : ∀ i x, … Module.length (A x) (A x ⧸ jacIdeal (f i x) (g i x)) ≠ ⊤) … := ((Module.length …).toNat : ℕ) : ℚ` | :105-126 ("True local module lengths, not the base-complex finrank", :103) | colength of a Jacobian ideal as multiplicity | both: chart-ring length → cycle multiplicity |
| `ActualGradePulse p Z : ∃ …, Z y = (stalkLength I y).toNat ∧ Z = pulseCycle I S …` | GSTNativeAllGradePulseEncoder.lean:24-30 | pulse = colength record | cycle multiplicity |
| `stalkLength (I top) x = 1`; `Z j y = (stalkLength (I j) y).toNat` | GSTNativeSevenAxisBirth.lean:36; :38 | atom of length one | both |
| `bank (s) (w : CodimensionPoint X p → ℚ) : codimensionCycles X p := ∑ x ∈ s, w x • codimensionPointCycle X p x` | GSTNativeBankSearch.lean:14-15 | arbitrary ℚ weights | cycle multiplicity |
| `proper_blowup_mixed_push (pull : A →+* B) (push : B →+* A) (hProjection) (source center sign : A) (exceptional : B) (c : ℕ) (hExceptional : push (exceptional^c) = sign*center) : push (pull source * exceptional^c) = sign * (source*center)` | GSTUniversalResolvedSupportHodge.lean:2638-2648 | formal ring identity; NO multiplicity: the push weight must already sit inside `center : A` | exceptional law without length |
| `primeSeam (P) (m) (L : R ⧸ (P 0)^m → ℚ) (Rr : R ⧸ (P 1)^m → ℚ) (base : ℚ) (f) : ℚ := L … + Rr … + base`; `primeChargeContrast`; `genuine_prime_seam_cancel … : primeChargeContrast … = 0` | GSTNativeCenteredPrimePatch.lean:179-181; :183-184; :189-197 | ℚ reads on symbolic-power quotients with a baseline; centered contrast cancels identically | ℚ read (the owner's analogue of `f`), not a length |

`GSTNativeCenteredPatchBirth.lean` (108 lines) contains no `Module.length`/`Finset.card`; its integers are ideal
exponents `m` (`incoming_left/right/interior`, :20-52) and the ℚ coefficients `4, 3, 14` of `sevenReturn` (:73-79).
`GSTNativeCenteredPrimePatch.lean` likewise has only exponents (`m`, `m*m`, `2*d`, :16, :72-73).

GLM-INFERENCE. Every owner length is `Module.length R (R ⧸ J)` = COLENGTH. DOT's push weight is the Samuel
multiplicity `e(K) = p!·lim_n ℓ(S/K^{n+1})/n^p`. They agree for parameter-power ideals in dimension ≤ 1 only (§2).
The owner's record cannot express the residual weight `m^{p−c}` as a `stalkLength` once `p−c ≥ 2`; it can still
express the PUSHED CYCLE `(m^(p-c) : ℚ) • codimensionPointCycle V.X p η_W` in `codimensionCycles` (ℚ-coefficients).

## 2. The length formula (item b): paper proof with arithmetic

Local model (DOT 0953 §2; GLM-INFERENCE). At `η_W`, `W ⊂ C_reg` of codim `p`, `R = ℚ⟦x_1..x_c, y_1..y_r⟧`, `r = p−c ≥ 1`,
`I = (x_1..x_c)`, `J = (x_1..x_{c−1}, x_c², x_c (y)^m)` with `(y)^m` the monomials of degree `m` in `y`.
`ℓ(R/J) = ∞`: no generator is free of `x`, so `√J = I`. The nilpotent layer `nil(R/J) = (x_c)/J ≅ ℚ⟦y⟧/(y)^m` has
`ℓ = binom(m+r−1, r)` (monomials `y^β`, `|β| < m`). The pushed class never uses these numbers:

Bad-pivot chart of `Bl_I R` (`u_j = x_j/x_c`): `S = ℚ⟦u_1..u_{c−1}, x_c, y_1..y_r⟧`, regular of dimension `p`;
`I·O = (x_c)`, `J·O = x_c·K`, `K = (u, x_c, (y)^m)` (m-primary). In every good chart `J·O = x_j·(1, …) = I·O`:
the residual lives over the unique direction `[0:…:0:1]` of `E_I = P^{c−1}` (DOT: "unique direction").

Colength and Hilbert–Samuel function of `K`. A monomial `u^γ x_c^a y^β` lies in `K^n` iff `|γ|+a ≥ n` or
`|β| ≥ m(n−|γ|−a)` (`K^n = Σ_{i≤n} (u,x_c)^i (y)^{m(n−i)}`). Hence, with `#{(γ,a): |γ|+a = e} = binom(e+c−1, c−1)`,
* `H(n) := ℓ(S/K^n) = Σ_{k=1}^{n} binom(n−k+c−1, c−1)·binom(mk+r−1, r)`, in particular `ℓ(S/K) = H(1) = binom(m+r−1, r)`.
* Asymptotics: `binom(mk+r−1,r) = (mk)^r/r! + O(k^{r−1})` and `Σ_k binom(n−k+c−1,c−1) k^r ~ r!·n^p/p!`
  (generating function `Li_{−r}(t)(1−t)^{−c} = t·P_r(t)/(1−t)^{p+1}`, `P_r(1) = r!`). So `H(n) ~ m^r n^p/p!` and
  `e(K) = p!·lim H(n+1)/n^p = m^r = m^{p−c}`. CONFIRMED for the multiplicity; REFUTED for the colength.
* DOT's "parameter reduction": `(y)^m` is the integral closure of `(y_1^m, …, y_r^m)` (each `y^β`, `|β| = m`, is
  integral over it: the characteristic polynomial of multiplication by `y^β` on the free `ℚ⟦y_j^m⟧`-module
  `ℚ⟦y⟧` is weighted-homogeneous, so its `i`-th coefficient lies in `(y_j^m)^i`); multiplicities agree under
  integral closure and `e(x_c, y_j^m) = Π m = m^r`.

Case A (`c=1, p=2`, `r=1`), as stated in the item: `ℚ⟦x,y,z⟧`, `I=(x)`, `W=V(x,y)`, `z` tangent to `W` (free).
`J=(x², x y^m)`: `ℓ(ℚ⟦x,y,z⟧/J) = ∞` (free `z`, free `y^b`); the first blow is an isomorphism (`I` Cartier,
`E_I = div x`); residual `K=(x, y^m)` in the `η_W`-fibre `ℚ⟦x,y⟧`. `ℓ(S/K)=m`, `H(n)=m·binom(n+1,2)`, `e(K)=m`.
`nil(R/J)` has length `m`. Colength = multiplicity = `m^{1}`: the item's case cannot distinguish them.

Case B (`c=2, p=3, l=1`, `r=1`): `R=ℚ⟦x_1,x_2,y⟧`, `I=(x_1,x_2)`, `J=(x_1, x_2², x_2 y^m)`. Bad pivot (`x_2`):
`S=ℚ⟦u, x_2, y⟧`, `J·O = x_2 (u, x_2, y^m)`, `K=(u,x_2,y^m)`. `ℓ(S/K)=m`, `H(n)=Σ_{k=1}^n (n−k+1)·mk = m·binom(n+2,3)`,
`e(K)=3!·m/6 = m`. Good pivot (`x_1`): `J·O = x_1(1, v²x_1, v y^m) = (x_1)`. With `l=1` DOT's first-construction
weight is `w_{3,2,1} = binom(1,0) = 1`, so the symbolic step is `1·m^{3−2} = m`. Check: `m=2`: `H = 2, 8, 20, 40`,
third difference `2`.

Case C (first disagreement, `c=1, p=3`, `r=2`): `R=ℚ⟦x,y,z⟧`, `I=(x)`, `J=(x², x(y,z)^m)`, residual
`K=(x,(y,z)^m)`. `ℓ(S/K)=binom(m+1,2)`, `e(K)=m²`. `m=2`: `H(n) = 3, 13, 34, 70, 125`, third difference `4`;
colength `3 ≠ 4`. `nil(R/J)` has length `3`, the push weight is `4`.

Coefficient in the push. On the common graph `E_J = E_I + F` with `F` the exceptional of `Bl_K S → S` and `E_I`
the pullback of the Cartier divisor `div(x_c)`. Then `E_J^p − E_I^p = Σ_{k=1}^p binom(p,k) E_I^{p−k} F^k` and, by the
projection formula, `σ_*(E_I^{p−k}F^k) = div(x_c)^{p−k}·σ_*(F^k)`; for `k ≤ p−1` the cycle `F^k` has dimension
`p−k ≥ 1` and is contracted, so `σ_*(F^k) = 0` (DOT: "only `F^p` contributes"). For `k=p`,
`σ_*(F^p) = (F|_F)^{p−1}∩[F]` with `O(−F)|_F = O_{Proj gr K}(1)`, hence `σ_*(F^p) = (−1)^{p−1} e(K)·[W]`
(the degree of `Proj(gr K)`, also when `Bl_K S` is singular and `F` is nonreduced, e.g. `K=(x,y²)`: `gr K` has
Hilbert function `2n+2`, `F = 2·P¹`, `F² = −2`). Therefore
`Q(J) − Q(I) = (−1)^p q(π_*(E_J^p − E_I^p)) = (−1)^p (−1)^{p−1} e(K) q([W]) = −m^{p−c} q([W])`. DOT's sign and
exponent CONFIRMED. `Q(I) = (−1)^p q(π_*E_I^p) = −q(s_{p−c}(N_{C/X})∩[C])` is the baseline (0923 §2).

## 3. Tracking statement (item c)

GLM-INFERENCE. Summing §2 over a finite bank `W_i ⊂ C` with independent symbolic exponents `m_i` (away from the
bank `K(m)` is the unit ideal, so `J(m) = I` there):
`Q(J(m)) = Q(I) − Σ_i m_i^{d} q([W_i])`, `d = p−c`. This is a polynomial in the `m_i`, multi-homogeneous of degree `d`
in each, whose coefficient at `m_i^d` is `−q([W_i])`; its absolute value `|q([W_i])|` is DOT's strictly positive
weight ("each W coefficient strictly positive, polynomial in `m_i` with positive leading `m_i^p`", 0953 §2 last
paragraph, for the non-lci case). Lean-level abstraction (GLM-PROPOSED, §5): `pushRead d base vis m` with
`vis x := q (H.cycleClass p (codimensionPointCycle V.X p x))`, `base := Q(I)`.

L1 (exact sensitivity). `f(m) − f(1) = −Σ_i v_i (m_i^d − 1)`. Hence for `d ≥ 1`:
`v_i = −(f(2_i) − f(1))/(2^d − 1)` with `2_i` the weight vector with a single `2` at `i` — DOT's "N+1 phases";
no bound on the `v_i` is needed. `f` is constant in `m` iff all `v_i = 0`.
L2 (dominance, Mathlib-only). If `|base| + Σ_{j≠i₀} |v_j| m_j^d < |v_{i₀}| m_{i₀}^d` then `f(m) ≠ 0` and
`sign f(m) = −sign v_{i₀}`. With the superincreasing schedule `m_i = M^{i+1}` (`T := M^d`): every term with
`i < N−1` is `≤ |v_i| M^{(N−1)d}` and `|base| ≤ |base|·M^{(N−1)d}`, so it suffices that
`M^d > (|base| + Σ_{i<N−1}|v_i|)/|v_{N−1}|`; then `f = base − Σ_i v_i T^i` is a polynomial in `T` of degree `N−1`
with nonzero leading coefficient `−v_{N−1}`. Pairwise distinctness of the `v_i` is NOT needed for L2.
L3 (cancellation locus). For a schedule confined to a set `Λ` of weight vectors, `f|_Λ` is constant iff
`Σ_i v_i (m_i^d − m'_i^d) = 0` for all `m, m' ∈ Λ`. (i) `Λ = ℕ^B`: iff `v ≡ 0`. (ii) Diagonal `m_i = c` for all `i`:
`f(c) = base − (Σ_i v_i) c^d`, constant iff `Σ_i v_i = 0` — unavoidable cancellation for every bank with zero total
visibility (DOT 0923 §3 "total q canceled"). (iii) Equal weights on a class `S`: iff `Σ_{i∈S} v_i = 0` and `v_j = 0`
off `S`. Two components with `v_i = −v_j` cancel exactly when they receive equal weights.
L4 (single-shot decoding needs a digit bound). With integer digits `a_i`, `Σ_i a_i T^i` determines `a` only if
`|a_i|` is bounded below `T/2`; without a bound `(a_0,a_1) = (T,0)` and `(0,1)` give the same read. The `v_i` are
unbounded rationals, so the superincreasing read is a HIT, not an identification; identification is L1.

## 4. Failure modes (item d) and smallest counter-models

M1 (blind component). `B = {W_1, W_2}`, `d=1`, `base=0`, `v=(1,0)`: `f(m) = −m_1`; `f(3,1) = f(3,2) = −3`.
No weight ever moves the read through `W_2`; `native_bank_hit_atom` (GSTNativeBankSearch.lean:42-58) applied to the
hit returns only `W_1`. Geometric source: `W_2` a smooth generic point of a smooth ample carrier, `q([W_2]) = 0`
(0923 §2, 0823 compact PD comparison). Smallest: `B={W}`, `v=0`, `base=0`: `f ≡ 0`, no parameter is q-sensitive.
M2 (equal visibility, opposite signs). `B = {W_1, W_2}`, `v=(1,−1)`, `base=0`: `f(m) = m_2^d − m_1^d`;
`f(M,M) = 0` for every `M` (the common-cardinal navigation loses BOTH), `f(1,M) = M^d − 1 ≠ 0` (independent weights
recover the pair, and L1 recovers each). The owner's own `genuine_prime_seam_cancel` (GSTNativeCenteredPrimePatch.lean
:189-197) is a built-in cancellation of this type: the centered contrast of `primeSeam` reads is identically `0`.
M3 (unbounded digits). `v = (M^d, 0)` and `v = (0, 1)` have the same superincreasing read `−M^d`; one read cannot
say which component is visible.
M4 (wrong length). Using the colength `binom(m+r−1,r)` as the weight gives the wrong step: for `r = 2` the step
`m → m+1` changes the colength by `m+1` and the push by `(m+1)² − m² = 2m+1`; so `1→2` reads `2` vs `3`, `2→3` reads
`3` vs `5` (DOT's `2^d − 1` with `d = p−c` is the push step `3`). DOT §3's rule "use true reduced `D`, not nonreduced
generic algebra length unless matching weighted sample" is the analytic side of the same fact: `∫_S η` sees the
reduced support; the weights `m_i^d` exist only in the algebraic read `Q`.

## 5. Paid / assumed / open; the NEXT definition

* PAID (OWNER): all names of §1; `native_bank_hit_atom`; `pulseCycle_difference` (colength step).
* PAID (DOT, paper): `Q(J(m)) − Q(I) = −Σ m_i^{p−c} q([W_i])`, here re-derived with the multiplicity identified.
* ASSUMED: `q` independent (not range-separating, W03 §2); the bank inside `C_reg` with transverse normal form.
* OPEN: (i) a native Samuel-multiplicity record; (ii) the bridge `push (F^p) = (−1)^(p−1) • e(K) • [W]` inside
  `proper_blowup_mixed_push` (the owner's `hExceptional` must be supplied with `center := (e : A) * [W]`);
  (iii) a bank with a visible component (W03 §2(c)); (iv) for `p−c ≥ 2`, no `IdealSheafData` has
  `stalkLength = m^{p−c}` at `η_W` (its length is `⊤`), so the pushed cycle must be built in `codimensionCycles`.

## 6. Candidate Lean statements for the integrator (GLM-PROPOSED, unchecked; no file written)

```lean
namespace W06
/-- Abstract signed push read; `vis x = q (H.cycleClass p (codimensionPointCycle V.X p x))`, `base = Q (I)`, `d = p - c`. -/
def pushRead {B : Type*} [Fintype B] (d : ℕ) (base : ℚ) (vis : B → ℚ) (m : B → ℕ) : ℚ :=
  base - ∑ i, vis i * (m i : ℚ) ^ d

/-- L1: exact sensitivity. -/
theorem pushRead_sub_one {B : Type*} [Fintype B] (d : ℕ) (base : ℚ) (vis : B → ℚ) (m : B → ℕ) :
    pushRead d base vis m - pushRead d base vis 1 = -∑ i, vis i * ((m i : ℚ) ^ d - 1) := by
  simp only [pushRead, Pi.one_apply, one_pow, mul_one, mul_sub]
  rw [Finset.sum_sub_distrib]; ring

/-- L1: every visibility is recovered by one one-component step (DOT's N+1 phases). -/
theorem visibility_recovery {B : Type*} [Fintype B] [DecidableEq B] {d : ℕ} (hd : 0 < d) (base : ℚ)
    (vis : B → ℚ) (i : B) :
    -(pushRead d base vis (Function.update 1 i 2) - pushRead d base vis 1) / ((2 : ℚ) ^ d - 1) = vis i := by
  rw [pushRead_sub_one, Finset.sum_eq_single i]
  · rw [Function.update_self]
    have h2 : (1 : ℚ) < (2 : ℚ) ^ d := by exact_mod_cast Nat.one_lt_two_pow hd
    field_simp; ring
  · intro j _ hj; rw [Function.update_of_ne hj.symm]; ring
  · intro h; exact absurd (Finset.mem_univ i) h

/-- L1: the read is independent of the weights iff the bank is blind. -/
theorem pushRead_const_iff {B : Type*} [Fintype B] [DecidableEq B] {d : ℕ} (hd : 0 < d) (base : ℚ)
    (vis : B → ℚ) : (∀ m : B → ℕ, pushRead d base vis m = base) ↔ ∀ i, vis i = 0 := by
  constructor
  · intro h i
    have hz := visibility_recovery hd base vis i
    rw [h (Function.update 1 i 2), h 1] at hz
    simp at hz; exact hz.symm
  · intro h m; simp [pushRead, h]

/-- L2: dominance. -/
theorem pushRead_ne_zero_of_dominant {B : Type*} [Fintype B] [DecidableEq B] (d : ℕ) (base : ℚ) (vis : B → ℚ)
    (m : B → ℕ) (i₀ : B)
    (h : |base| + ∑ j ∈ Finset.univ.erase i₀, |vis j| * (m j : ℚ) ^ d < |vis i₀| * (m i₀ : ℚ) ^ d) :
    pushRead d base vis m ≠ 0 := by
  intro h0
  rw [pushRead, Finset.sum_erase_add (Finset.mem_univ i₀)] at h0
  have hkey : vis i₀ * (m i₀ : ℚ) ^ d = (∑ j ∈ Finset.univ.erase i₀, vis j * (m j : ℚ) ^ d) - base := by linarith
  have habs : |∑ j ∈ Finset.univ.erase i₀, vis j * (m j : ℚ) ^ d|
      ≤ ∑ j ∈ Finset.univ.erase i₀, |vis j| * (m j : ℚ) ^ d :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)])
  have hle : |vis i₀| * (m i₀ : ℚ) ^ d ≤ |base| + ∑ j ∈ Finset.univ.erase i₀, |vis j| * (m j : ℚ) ^ d := by
    rw [← abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _), ← abs_mul, hkey, abs_sub_le]; linarith
  linarith

/-- L2: the superincreasing schedule `m i = M ^ (i+1)`; the last component dominates. -/
theorem pushRead_superincreasing_ne_zero {N : ℕ} (hN : 0 < N) {d : ℕ} (hd : 0 < d) (vis : Fin N → ℚ) (base : ℚ)
    (hvis : vis ⟨N - 1, Nat.sub_lt hN one_pos⟩ ≠ 0) (M : ℕ)
    (hM : (|base| + ∑ j ∈ Finset.univ.erase ⟨N - 1, Nat.sub_lt hN one_pos⟩, |vis j|)
          / |vis ⟨N - 1, Nat.sub_lt hN one_pos⟩| < (M : ℚ) ^ d) :
    pushRead d base vis (fun i => M ^ (i.val + 1)) ≠ 0 := by
  have hlast : ((⟨N - 1, Nat.sub_lt hN one_pos⟩ : Fin N).val + 1) = N := by omega
  have hR : (0 : ℚ) ≤ (|base| + ∑ j ∈ Finset.univ.erase ⟨N - 1, Nat.sub_lt hN one_pos⟩, |vis j|)
      / |vis ⟨N - 1, Nat.sub_lt hN one_pos⟩| :=
    div_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)
  have hTp : (1 : ℚ) ≤ (M : ℚ) ^ d := by
    have hpos : (0 : ℚ) < (M : ℚ) ^ d := lt_of_le_of_lt hR hM
    have hM0 : M ≠ 0 := by rintro rfl; simp [hd] at hpos
    have hM1 : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM0
    simpa using pow_le_pow_left hM1 (Nat.zero_le d)
  have hcast (j : Fin N) : ((M ^ (j.val + 1) : ℕ) : ℚ) ^ d = ((M : ℚ) ^ d) ^ (j.val + 1) := by
    rw [Nat.cast_pow, ← pow_mul]; congr 1; omega
  have hsum : (1 : ℚ) ≤ ((M : ℚ) ^ d) ^ (N - 1) := by
    simpa using pow_le_pow_left hTp (Nat.zero_le (N - 1))
  have hle : ∑ j ∈ Finset.univ.erase ⟨N - 1, Nat.sub_lt hN one_pos⟩, |vis j| * ((M : ℚ) ^ d) ^ (j.val + 1)
      ≤ (∑ j ∈ Finset.univ.erase ⟨N - 1, Nat.sub_lt hN one_pos⟩, |vis j|) * ((M : ℚ) ^ d) ^ (N - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left hTp ?_) (abs_nonneg _)
    have hj' := (Finset.mem_erase.mp hj).2; simp only at hj'; omega
  have hN' : ((M : ℚ) ^ d) ^ N = ((M : ℚ) ^ d) ^ (N - 1) * ((M : ℚ) ^ d) := by
    rw [← pow_succ]; congr 1; omega
  apply pushRead_ne_zero_of_dominant d base vis _ ⟨N - 1, Nat.sub_lt hN one_pos⟩
  rw [hcast ⟨N - 1, Nat.sub_lt hN one_pos⟩, hlast, hN']
  have hmul := mul_lt_mul_of_pos_left ((div_lt_iff₀ (abs_pos.mpr hvis)).mp hM) (lt_of_lt_of_le one_pos hsum)
  calc |base| + ∑ j ∈ Finset.univ.erase ⟨N - 1, Nat.sub_lt hN one_pos⟩, |vis j| * ((M : ℚ) ^ d) ^ (j.val + 1)
      ≤ |base| * ((M : ℚ) ^ d) ^ (N - 1)
          + (∑ j ∈ Finset.univ.erase ⟨N - 1, Nat.sub_lt hN one_pos⟩, |vis j|) * ((M : ℚ) ^ d) ^ (N - 1) :=
        add_le_add (le_mul_of_one_le_left (abs_nonneg _) hsum) hle
    _ = ((M : ℚ) ^ d) ^ (N - 1) * (|base| + ∑ j ∈ Finset.univ.erase ⟨N - 1, Nat.sub_lt hN one_pos⟩, |vis j|) := by
        ring
    _ < |vis ⟨N - 1, Nat.sub_lt hN one_pos⟩| * (((M : ℚ) ^ d) ^ (N - 1) * ((M : ℚ) ^ d)) := by
        convert hmul using 1 <;> ring

/-- L3: common-cardinal (diagonal) navigation; constant in `c` iff `∑ i, vis i = 0`. -/
theorem pushRead_diagonal {B : Type*} [Fintype B] (d : ℕ) (base : ℚ) (vis : B → ℚ) (c : ℕ) :
    pushRead d base vis (fun _ => c) = base - (∑ i, vis i) * (c : ℚ) ^ d := by
  simp only [pushRead, Pi.const_apply, Finset.mul_sum]; ring

/-- Combinatorial core of the colength (a binomial identity; not proved here). -/
def CardWeakCompositionsLt (r m : ℕ) : Prop :=
  ((Finset.univ : Finset (Fin r → Fin m)).filter fun β => ∑ j, (β j : ℕ) < m).card = (m + r - 1).choose r

/-- Combinatorial core of the push weight: the p-th finite difference of the Hilbert–Samuel function of
`(u, x, (y)^m)` is `m ^ r` (`p = c + r`), while `H 1 = (m + r - 1).choose r` (§2; not proved here). -/
def SamuelResidual (c r m : ℕ) : Prop :=
  0 < r → 0 < m → let p := c + r
    let H : ℕ → ℕ := fun n => ∑ k ∈ Finset.Icc 1 n, (n - k + c - 1).choose (c - 1) * (m * k + r - 1).choose r
    ∑ i ∈ Finset.range (p + 1), (-1 : ℤ) ^ (p - i) * (p.choose i : ℤ) * (H (i + 1) : ℤ) = (m ^ r : ℤ)
end W06
```
All proofs above are UNCHECKED sketches over Mathlib only (`pow_le_pow_left`, `Finset.sum_erase_add`,
`Finset.abs_sum_le_sum_abs` may need the argument order of the pinned Mathlib). `CardWeakCompositionsLt` and
`SamuelResidual` are binomial identities checked numerically (§2), proved on paper for `H`, OPEN in Lean. The
owner-side candidate (OPEN): a `samuelMultiplicity` of an `m`-primary ideal in a regular local ring, with the law
`push (F ^ p) = (-1) ^ (p - 1) • e • [W]` supplied to `GSTNativeExceptionalInteraction.proper_blowup_mixed_push` as
`hExceptional` (the owner's `center` must carry the multiplicity `e`).
