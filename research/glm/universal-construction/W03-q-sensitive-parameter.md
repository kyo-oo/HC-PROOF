# A.3 — A q-sensitive parameter for complete cuts (GLM worker 03, 2027-01-01)

Labels: OWNER (quoted, file:line at HEAD 3be37040; owner files identical to DOT base
a0e6144c), GLM-PROVED, GLM-PROPOSED (Lean, unchecked), GLM-INFERENCE (paper), OPEN.
Standalone arithmetic checks: `python3 -I /tmp/w03_check/check_w03.py` (checks, not proofs).

## 1. Target statement

On `V` smooth projective with `H : HodgeBigradedBettiData V`, a *complete cut* of codim `p`
is (paper) a regular sequence `s_1..s_p` of global sections; its cycle is
`Y = Σ_i m_i [W_i]`. A *parameter* of the cut is the data that determines `m = (m_i)`.
**Target (exact Lean):** for a prescribed detector
`q : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ`, produce a bank
`s : Finset (CodimensionPoint V.X p)` and a multiplicity vector `w` with
`q (H.cycleClass p (GSTNativeBankSearch.bank s w)) ≠ 0`, where `s` is produced WITHOUT
consulting `q`. Then a non-preselected q-visible component exists in `s`.

### (a) Owner types (quoted) and the functional grep

| data | exact owner type | file:line |
|---|---|---|
| cycle group | `noncomputable def codimensionCycles (X : Scheme.{u}) (p : Nat) : Submodule ℚ (AlgebraicCycle X ℚ)` with carrier `{Z \| Z.support ⊆ {x : X \| Order.coheight x = p}}` | GSTGeometricRealizationStage2D.lean:42-44 |
| component / atom | `abbrev CodimensionPoint (X) (p) := {x : X // Order.coheight x = p}`; `codimensionPointCycle X p x : codimensionCycles X p` | GSTNativeCodimensionCyclePresentation.lean:33-34, 37-47 |
| class map | `cycleClass : ∀ p : Nat, codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology analytification (2 * p)` (field of `structure HodgeBigradedBettiData (V)`, fields `analytification`, `hodgeBigrading`, `cycleClass`) | GSTGeometricRealizationStage2G.lean:126-137 |
| cohomology | `abbrev RationalSingularCohomology (A : AnalytificationData V) (n : Nat) : Type := rationalSingularCohomologyObj A n` | GSTGeometricRealizationStage2F.lean:96-98 |
| bank (weights) | `def bank (s : Finset (CodimensionPoint X p)) (w : CodimensionPoint X p → ℚ) : codimensionCycles X p := ∑ x ∈ s, w x • codimensionPointCycle X p x` | GSTNativeBankSearch.lean:14-15 |
| multiplicity parameter | `def stalkLength (I : X.IdealSheafData) (x : X) : ℕ∞`; `def pulseCycle (I : X.IdealSheafData) (S : Finset X) : AlgebraicCycle X ℚ := bankCycle S (fun x => (stalkLength I x).toNat)`; `bankCycle S m := ∑ x ∈ S, Function.locallyFinsuppWithin.single x (m x)` | GSTNativePulseCycleAssembly.lean:121, 165-166, 49-50 |
| prime bank | `actual_projective_common_prime_bank (X) (e : X ⟶ Proj (grade σ K)) [IsClosedImmersion e] (p) (hp : 0 < p) (x : B → X) (hx : Injective x) (hcodim : ∀ b, Order.coheight (x b) = p) : ∃ a ha hmem, … (∀ b, (P b).IsPrime) ∧ (∀ b, (P b).height = p) ∧ (∀ i j, i ≠ j → ¬ P j ≤ P i) ∧ …` with `P b := chartPrime hU ⟨x b, _⟩ : Ideal (embeddedA X e a)` | GSTNativeActualPrimeBank.lean:71-81, 20 |
| chart ring | `embeddedA X e a` with `embeddedU X e a` affine open ` Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e` | GSTNativeActualPrimeBank.lean:77-79 |
| sections w/ parameters | `def sectionAt (T f g H a b : R) (d : Nat) : R := T^(2*d)*H + a*T^d*f + b*T^d*g + a*b*f*g`; `contrast … = a*b*f*g` (theorem `contrast_eq`) | GSTNativeCenteredPrimePatch.lean:72-73, 75-80 |
| ideals at primes | `genuine_prime_interaction (P : Fin 3 → Ideal R) (hp : ∀ i, (P i).IsPrime) (hincomp : …) (m) : ∃ T f g, (∀ i, T ∉ P i) ∧ ∀ H a b, sectionAt T f g H a b (m*m) − T^(2*(m*m))*(H+a) ∈ (P 0)^m ∧ … (H+b) ∈ (P 1)^m ∧ … (H+a+b+a*b) ∈ (P 2)^m` | GSTNativeCenteredPrimePatch.lean:136-142 |
| birth | `actual_seven_axis_birth … : ∃ ell hell N Q hQ, let I j := nativeJacobianSheaf e (axes ell) … (phaseField Q (phase j)) …; let Z j := pulseCycle (I j) (centerMask x j); … (∑ j, signed j (Z j)) = Function.locallyFinsuppWithin.single x (1:ℚ)` | GSTNativeSevenAxisBirth.lean:28-39 |
| spine | `def NativeGSTSingleFoldOrbitLaw (V) (H) : Prop := ∀ p, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic`; `IsKrylovCyclic C := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤` | GSTHodgeSingleHypothesisOrbitCore.lean:29-33; GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:123-125 |

**No owner type of "complete cut" / "regular sequence of p global sections" exists.** The
only `RegularSequence` occurrence in the repo is an import
(`import Mathlib.RingTheory.Regular.RegularSequence`, GSTClassicalHodgeLocalRegularCutDimension.lean:2)
backing the local one-step dimension lemma `ringKrullDim_quotient_regular_succ` (:27); the
string "complete cut" occurs in no `.lean` file. The owner's cut data is ideal-sheaf-level
(`IdealSheafData` + `stalkLength`) and prime-ideal-level (`chartPrime`), never a section tuple.

**Linear functional on `RationalSingularCohomology`: YES, the owner has it (80 single-line
hits).** `grep -rnE "RationalSingularCohomology[^→]{0,80}→ₗ\[ℚ\] ℚ" --include=*.lean` gives 80
hits; the load-bearing ones:
* `def QFSL : Prop := ∀ (p : ℕ) (q : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ) (a : …), a ∈ rationalHodgeSubspace (H.hodgeBigrading p) → q a ≠ 0 → ∃ Z ∈ pulseSet V p, q (H.cycleClass p Z) ≠ 0` — GSTNativeActualQFSL.lean:42-46 (the all-sheet certificate, as a Prop).
* `separating_read (W : Submodule ℚ M) (x : M) (hx : x ∉ W) : ∃ q : M →ₗ[ℚ] ℚ, (∀ w ∈ W, q w = 0) ∧ q x ≠ 0` — GSTNativeActualQFSL.lean:16-36 (builds q from a residual direction).
* `actual_q_hit_iff_atom_hit (p) (q : … →ₗ[ℚ] ℚ) : (∃ Z ∈ pulseSet V p, q (H.cycleClass p Z) ≠ 0) ↔ ∃ x : CodimensionPoint V.X p, q (H.cycleClass p (codimensionPointCycle V.X p x)) ≠ 0` — :72-92.
* `GPS (P) : ∀ p (ell : … →ₗ[ℚ] ℚ) alpha, alpha ∈ rationalHodgeSubspace … → ell alpha ≠ 0 → ∃ Z ∈ P p, ell (H.cycleClass p Z) ≠ 0` — GSTGlobalPulseSeparation.lean:22-26.
* cycle-group reads: `pointRead x : codimensionCycles X p →ₗ[ℚ] ℚ` (GSTNativeStalkPacket.lean:16-19); `native_bank_hit_atom (r : codimensionCycles X p →ₗ[ℚ] ℚ) …` (GSTNativeBankSearch.lean:42-58).
* `read : Fin r → RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ` in `global_original` — GSTSOriginalWord.lean:96; `detectorAt (z) : H →ₗ[ℚ] ℚ` — GSTNativeDetectorCyclePairing.lean:47-51.

## 2. Construction / proof

### (b) Linear-algebra core (Mathlib-only; GLM-PROPOSED, unchecked) and non-circularity

Let `cl : C →ₗ[ℚ] E`, `q : E →ₗ[ℚ] ℚ`, components `Z : Fin r → C`, multiplicities `m`.
`q ∘ cl` is linear, so `q (cl (∑ i, m i • Z i)) = ∑ i, m i * q (cl (Z i))`: the parameter read
is a linear form in `m`. Hence (i) `∃ m, q(cl(∑ m_i Z_i)) ≠ 0 ↔ ∃ i, q (cl (Z i)) ≠ 0`
(the same over `m : Fin r → ℕ`), and (ii) a q-sensitive parameter REQUIRES a q-visible
component. Arithmetic check 1: 0 violations in 2000 random trials.

OWNER already proves the cycle-group form: `native_bank_hit_atom (r) (s) (w) (hit : r (bank s w) ≠ 0) : ∃ x ∈ s, w x ≠ 0 ∧ r (codimensionPointCycle X p x) ≠ 0` (GSTNativeBankSearch.lean:42-58), and the cohomology iff `actual_q_hit_iff_atom_hit` (GSTNativeActualQFSL.lean:72-92). Setting `r := q.comp (H.cycleClass p)` is the only new glue. So (b) is not a new lemma; it is OWNER modulo one composition.

**Precise non-circularity condition.** The bank map `β : Λ → Finset (CodimensionPoint X p)`
(Λ = auxiliary-choice space) must be a *fixed function whose type has no detector argument*
(`structure QBlindBank` below). `q` is applied only AFTER `β λ` is fixed, and the hit
`q (H.cycleClass p (bank (β λ) w)) ≠ 0` must be a THEOREM proved from geometry of `β λ` and a
Hodge-direction property of `q` — never a hypothesis of the form `∃ x ∈ β λ, q (cl (atom x)) ≠ 0`
(preselected atom) or `q (cl (bank (β λ) w)) ≠ 0` (assumed q-visible bank). Under exactly this
condition, the atom delivered by `native_bank_hit_atom` is *not preselected*: it is found by the
disjunction `∃ x ∈ s` after the bank is fixed, not by choosing `x` via `q`.

**Circularity trap (OWNER + GLM-INFERENCE).** If `q` is built by `separating_read (LinearMap.range (H.cycleClass p)) α hα` from a residual `α ∉ range (H.cycleClass p)`, then `q (H.cycleClass p Z) = 0` for EVERY `Z` (take `w := H.cycleClass p Z ∈ W`). No parameter is q-sensitive for such a q; its existence is EQUIVALENT to failure of Hodge at `(V,p)` by `source_iff_hodge` (GSTNativeActualQFSL.lean:51-70). Therefore a "detector from a residual Hodge direction" (item A.2) must NOT be a range-separating functional; it must be an independent functional (e.g. a normalised pairing `q = (·, β)/β²`, DOT 0953 §4) for which a hit is possible but must be proved.

### (c) The mechanism and its exact failure

**Claim 1 (GLM-INFERENCE): `t ↦ q (cl W_i(t))` is locally constant, not a polynomial of degree ≥ 1.**
For a one-parameter family of cuts `t ↦ s_t` with fixed line bundles, the total cycle `Y_t` is a
proper flat family over the open `t`-set where the cut has expected codimension (Koszul). On each
flat stratum the reduced components `W_i(t)` form flat families of effective p-cycles on the fixed
projective `X`. The map `t ↦ cl(W_i(t)) ∈ H^{2p}(X,ℚ)` is locally constant: the family gives a
holomorphic map to the Chow variety, and the cycle class of a continuous (analytic) family of
cycles is a continuous map into a discrete lattice, hence constant on connected strata
(principle of continuity of cycle classes). A polynomial in `t` that is locally constant on a
Zariski-open subset of the line is constant. So every coefficient of degree ≥ 1 is identically
zero; no generic choice of sections can force a nonzero leading coefficient (check 2: 0 violations).
At a splitting parameter `t_0` classes jump, but the total is preserved:
`Σ_i m_i(t) q (cl W_i(t)) = q (cl Y_t) = q(c_1(L_1)⋯c_1(L_p) ∩ [X])` for all `t`. If `q` kills the
ambient class (pairing with a primitive β against `H^p·α`), then `Σ_i m_i q (cl W_i) = 0`: q-visibility
is CONSERVED and comes in opposite-signed pairs (DOT 0953 §5: "Generic blind parent can birth
q-visible children only via splitting and compensating opposite q").

**Claim 2 (DOT 0953 §2, GLM-INFERENCE): the only honest polynomial is in the multiplicity vector.**
Same-support symbolic navigation on a lower-grade lci carrier `C` (codim `c < p`) with bank
`W_i ⊂ C` gives `Q(J(m)) − Q(I) = −Σ_i m_i^{p−c} q([W_i])` — a polynomial of degree `p−c` per
`m_i` whose leading coefficient at `m_i` is `−q([W_i])`. It is nonzero for some `m ≥ 1` iff some
`W_i` is q-visible (check 5: 0 violations). The parameter amplifies existing visibility; it never
creates it. Genericity cannot force a nonzero leading coefficient because the coefficients ARE
the visibilities of the fixed bank.

**Claim 3 (DOT 0953 §4, blindness example): fixed-degree q-blind banks can be entirely blind.**
`X_ℓ = E×E_ℓ × (P¹)^{2p−2}`, `H = H_s + Σh_i`, Hilbert polynomial `9t²(t+1)^{2p−2}` (fixed),
`H^{2p} = 9(2p)!`, `q = (·,β)/β²`. Every q-visible p-prime `Z` has `deg_H Z ≥ 6 p! √ℓ`; a degree-`d`
complete cut has total degree `9(2p)! d^p`. Blind whenever `9(2p)! d^p < 6 p! √ℓ`, i.e.
`ℓ > ((3/2)·(2p)!/p!·d^p)²`, for EVERY choice of sections (generic or not):
`p=1,d=1 → ℓ ≥ 10` (ℓ=11); `p=2,d=2 → ℓ > 5184` (ℓ=5189); `p=3,d=2 → ℓ > 2073600` (check 3).
The owner's native degree law `BoundedGeometricDegreeCharge.class_degree : bettiDegree p (H.cycleClass p Z) = nativeDegree p Z` (GSTResearchFiniteWeightGeometricDegree.lean:53-66) is a COMPATIBILITY law between a cohomology functional and a cycle read; it constrains reads already compatible and acquires nothing, so it cannot force a leading coefficient either.

**Verdict.** The mechanism "polynomial in `t` with generically forced leading coefficient" fails
by Claim 1; the degree obstruction (Claim 3) kills even the constant value for fixed `d` and
large `ℓ`. The NEXT definition that must exist (brief rule 5): a `QBlindBank` `β` for which the
hit is PROVED for an independent pairing detector — DOT §2/§8 locate the only candidates: banks of
singular-contact grade-p primes of a lower-grade carrier whose conormal jump carries the residual
direction (needs non-H-polynomial normal Segre class), or SNC non-Q-factorial total families.
Both are OPEN.

## 3. Paid / assumed / open
* PAID (OWNER): `native_bank_hit_atom` (GSTNativeBankSearch.lean:42-58), `actual_q_hit_iff_atom_hit`
  (GSTNativeActualQFSL.lean:72-92), `separating_read` (:16-36), `source_iff_hodge` (:51-70),
  `actual_projective_common_prime_bank` (GSTNativeActualPrimeBank.lean:71-81), `actual_seven_axis_birth`
  (GSTNativeSevenAxisBirth.lean:28-39), `pulseCycle_difference` (GSTNativePulseCycleAssembly.lean:187-211),
  `permanent_class_range` (GSTPermanentGeometryReserve.lean:159-166).
* PAID (DOT): all-sheet finite q certificate (0953 §3), same-support symbolic law (§2), degree
  obstruction (§4) — verification/navigation of a SUPPLIED bank, not acquisition.
* ASSUMED: `H.cycleClass` exists as a field of `HodgeBigradedBettiData`; flat-family cycle-class
  continuity (standard, used only to authenticate the failure in Claim 1).
* OPEN: a `QBlindBank` with a proved hit for a prescribed independent `q` on arbitrary `V` (= the
  source acquisition; equivalently `QFSL H` / `ChartHodgeStatement V H p` by `source_iff_hodge`).

## 4. Counter-model / failed identity
* Failed identity: `q (cl W_i(t)) = Σ_k a_k t^k` with some `a_k ≠ 0, k ≥ 1`. Smallest model:
  `p=1`, `X=P²`, pencil of conics `Q_t` splitting at `t=0` into `L_1+L_2`; `cl(Q_t)=2h` for `t≠0`,
  `cl(L_j)=h`; every component class is locally constant, all `a_k (k≥1)=0`.
* Blindness: `S=E×E_11`, `H_s=3(B1+B2)`, `p=1`, `d=1`: every curve in `|3(B1+B2)|` has total
  degree `18 < 6√11 = 19.90`, below the visibility bound `6√ℓ`; EVERY component of EVERY member
  of the linear system is q-blind. No parameter of a degree-1 cut is q-sensitive. (DOT §4.)

## 5. Candidate Lean statements for the integrator (GLM-PROPOSED, unchecked; no file written)

```lean
namespace W03
open GSTGeometricRealizationStage2D GSTNativeCodimensionCyclePresentation GSTNativeBankSearch

/-- Mathlib-only core: the parameter read is linear in the multiplicity vector. -/
theorem read_linear {C E : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup E] [Module ℚ E]
    (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) (r : ℕ) (Z : Fin r → C) (m : Fin r → ℚ) :
    q (cl (∑ i, m i • Z i)) = ∑ i, m i * q (cl (Z i)) := by
  simp [map_sum, map_smul, smul_eq_mul]

/-- The parameter is q-sensitive iff some component is q-visible (rational weights). -/
theorem sensitive_iff_visible {C E : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup E] [Module ℚ E]
    (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) (r : ℕ) (Z : Fin r → C) :
    (∃ m : Fin r → ℚ, q (cl (∑ i, m i • Z i)) ≠ 0) ↔ ∃ i, q (cl (Z i)) ≠ 0 := by
  constructor
  · rintro ⟨m, h⟩
    by_contra h0
    apply h; rw [read_linear]; apply Finset.sum_eq_zero
    intro i _; have hz : q (cl (Z i)) = 0 := fun hn => h0 ⟨i, hn⟩; simp [hz]
  · rintro ⟨i, hi⟩
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    rw [read_linear, Finset.sum_eq_single i]
    · simpa using hi
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Same over actual multiplicities `ℕ`. -/
theorem sensitive_iff_visible_nat {C E : Type*} [AddCommGroup C] [Module ℚ C]
    [AddCommGroup E] [Module ℚ E] (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) (r : ℕ) (Z : Fin r → C) :
    (∃ m : Fin r → ℕ, q (cl (∑ i, (m i : ℚ) • Z i)) ≠ 0) ↔ ∃ i, q (cl (Z i)) ≠ 0 := by
  constructor
  · rintro ⟨m, h⟩
    have := (sensitive_iff_visible q cl r Z).mp ⟨fun i => (m i : ℚ), h⟩
    exact this
  · rintro ⟨i, hi⟩
    exact ⟨fun j => if j = i then 1 else 0, by
      simpa using (sensitive_iff_visible q cl r Z).mpr ⟨i, hi⟩⟩

/-- Detector composed with the owner's cycle-class map: a cycle-group read. -/
def read {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) :
    codimensionCycles V.X p →ₗ[ℚ] ℚ := q.comp (H.cycleClass p)

/-- OWNER `native_bank_hit_atom` specialised to a detector: a q-hit on ANY supplied bank
forces a q-visible atom IN that bank. -/
theorem bank_hit_forces_visible_atom {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V)
    (p : ℕ) (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (s : Finset (CodimensionPoint V.X p)) (w : CodimensionPoint V.X p → ℚ)
    (hit : q (H.cycleClass p (bank s w)) ≠ 0) :
    ∃ x ∈ s, w x ≠ 0 ∧ q (H.cycleClass p (codimensionPointCycle V.X p x)) ≠ 0 :=
  native_bank_hit_atom (read H p q) s w (by simpa only [read, LinearMap.comp_apply] using hit)

/-- NON-CIRCULARITY: a bank-valued construction whose type carries no detector argument. -/
structure QBlindBank (X : Scheme) (p : ℕ) (Λ : Type*) where
  bank : Λ → Finset (CodimensionPoint X p)

/-- A q-blind bank with a PROVED hit delivers a non-preselected q-visible atom. -/
theorem noncircular_visible_atom {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V)
    {p : ℕ} {Λ : Type*} (B : QBlindBank V.X p Λ)
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) (λ : Λ)
    (w : CodimensionPoint V.X p → ℚ)
    (hit_proved : q (H.cycleClass p (bank (B.bank λ) w)) ≠ 0) :
    ∃ x ∈ B.bank λ, w x ≠ 0 ∧ q (H.cycleClass p (codimensionPointCycle V.X p x)) ≠ 0 :=
  bank_hit_forces_visible_atom H p q _ w hit_proved

/-- CIRCULARITY TRAP: a detector separating the range of `cl` from a residual direction
is annihilated by every cycle; no parameter is q-sensitive for it. -/
theorem separating_detector_never_sensitive {V : SmoothProjectiveComplexScheme}
    (H : HodgeBigradedBettiData V) (p : ℕ)
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (hq : ∀ y ∈ LinearMap.range (H.cycleClass p), q y = 0) :
    ∀ Z : codimensionCycles V.X p, q (H.cycleClass p Z) = 0 :=
  fun Z => hq _ ⟨Z, rfl⟩

/-- OPEN TARGET (must be proved, never hypothesised): every rational (p,p) direction is
seen by an independent detector that hits a q-blind bank. -/
def UniversalQBlindBankHit (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (Λ : ℕ → Type*) (B : ∀ p, QBlindBank V.X p (Λ p)) : Prop :=
  ∀ p, ∀ α ∈ rationalHodgeSubspace (H.hodgeBigrading p),
    ∃ q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ, q α ≠ 0 ∧
      ∃ λ : Λ p, ∃ w : CodimensionPoint V.X p → ℚ,
        q (H.cycleClass p (bank (B p).bank λ w)) ≠ 0
end W03
```
