# W31 (D.31) — Transport a genuine lower-grade source back to X with nonzero trace (GLM worker 31, 2027-01-01)

Clone read at HEAD `136ef5b9` (branch `glm53/universal-gst-word`; sibling notes W15/W19 of this directory cite `58c25b32`
— every owner line below was re-read at `136ef5b9`). No lake/lean was run; every Lean line is GLM-PROPOSED (unchecked).
Arithmetic check (not a proof): `python3 -I /tmp/w31_check/check_w31.py` (§2.2, §2.4). Setting: `V :
SmoothProjectiveComplexScheme`, `A : AnalytificationData V`, `H : HodgeBigradedBettiData V`, `F_q :=
RationalSingularCohomology A (2*q)`, `A_q := LinearMap.range (H.cycleClass q)`, detector `q_p : F_p →ₗ[ℚ] ℚ` (W15 §1),
`n := dim_ℂ X`. Labels: OWNER / GLM-PROVED / GLM-PROPOSED / GLM-INFERENCE / OPEN.

## 0. Verdict

1. Grade raising is OWNER-native at the cycle level (`successorNativeOperator V p`,
   `GSTClassicalHodgePrincipalCutSuccessorOperator.lean:177-184`) and linked to cohomology by a SUPPLIED field
   (`ArbitraryLefschetzData.lefschetz`, `GSTG0DArbitraryWorld.lean:212-216`). Transport of an actual grade-q cycle to an
   actual grade-p cycle with `cl_p (transport D) = cup^{(p−q)} (cl_q D)` is one-induction glue (GLM-PROPOSED, §5).
2. The trace `q_p (cl_p (transport D))` is owner-native. On paper it is `∫_X ω^{p−q} ∪ v ∪ β_p`, nonzero for SOME `β_p`
   iff `L^{p−q} v ≠ 0` (Poincaré duality only). Exact criterion: `L^{k} v ≠ 0 ⟺ k ≤ n − 2q + ℓ(v)` (ℓ = Lefschetz
   level, §2.2). In the spine's range `n ≥ 2p` the transport of ANY nonzero lower-grade class is nonzero.
3. The task's question — for `2q ≤ n`, is `L^{n−2q} v ≠ 0` always? — YES (hard Lefschetz: `L^{n−2q}` is an
   isomorphism). The vanishing inequality the task fears has no solution for `j ≥ 0` (§2.2 C3). Its proof needs hard
   Lefschetz, which owner Lean holds only as SUPPLIED hypotheses (§2.3), never as a law about `cup`.
4. A transported class has level `≥ p − q ≥ 1`, hence is NEVER primitive. Lower-grade transport can pay only the
   non-primitive part `L·H^{2p−2}` of the grade-p fibre; primitive Hodge classes of grade p are unreachable (§2.2 C4).
5. The free source (grade 0) transports to the hyperplane power `ω^p` on paper. It pays exactly the detectors with
   `q_p (ω^p) ≠ 0` and NOTHING to a detector dual to a primitive Hodge direction (§3.3) — the detectors item A.2
   builds from residual directions. What remains is the whole statement for detectors vanishing on `ω^p` (§3.4).
6. The record does not force `ω^p ≠ 0` (CM1, a full-spine record; CM2 abstract nilpotent, §2.4). Terminology: a closed
   point is a grade-`n` cycle; the free grade-0 source is `[X]`, and `L^p [X] = ω^p = cl_p [H^p]` (§3.1).

## 1. (a) The statement in the owner's names

* Target — OWNER `GSTStratificationGate.lean:115-118`: `def ChartHodgeStatement (V) (H : HodgeBigradedBettiData V)
  (p : ℕ) : Prop := rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`. Detector form:
  `∀ q_p : F_p →ₗ[ℚ] ℚ, (∃ α : ClassicalHodgeFiber V H p, q_p α.val ≠ 0) → ∃ Z : codimensionCycles V.X p,
  q_p (H.cycleClass p Z) ≠ 0` (`ClassicalHodgeFiber` is an abbrev, `GSTClassicalHodgeFiberedCosmology.lean:44`; the
  owner uses `x.2 : x.val ∈ rationalHodgeSubspace (H.hodgeBigrading p)` at `GSTStratificationGate.lean:273-274`).
* Lower-grade source: `D : codimensionCycles V.X q`, `q < p`, `v := H.cycleClass q D`, with (G1) `v ≠ 0`; (G2) `v ∈
  rationalHodgeSubspace (H.hodgeBigrading q)` — OWNER spine field `algebraic_is_hodge` (`GSTClassicalHodgeGeometric
  CycleClassSpine.lean:63-66`: "Algebraic cycles have Hodge type `(p,p)`"); (G3) `∃ q_q : F_q →ₗ[ℚ] ℚ, q_q v ≠ 0`
  ("seen by a detector at grade q"; equivalent to (G1) for a linear functional).
* Grade raising, native side — OWNER `GSTClassicalHodgePrincipalCutSuccessorOperator.lean:176-184`: `/-- **UNCONDITIONAL
  GEOMETRY-BUILT GRADED SUCCESSOR OPERATOR.** -/ noncomputable def successorNativeOperator (V : SmoothProjectiveComplex
  Scheme) (p : Nat) : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X (p + 1) := by letI : CompactSpace V.X :=
  smoothProjectiveCompactSpace V; exact (successorFiniteNativeOperator V p).comp (presentationOfNativeCycleLinear V.X p)`.
  Header `:24-27`: "No Hodge data and no cycle-class map occur in this construction. The later nonvanishing/exhaustion
  theorem must prove that the exact-stratum filter really captures the projective principal-cut successors required for
  Lefschetz propagation; it is not assumed here."
* Grade raising, cohomological side — SUPPLIED field, OWNER `GSTG0DArbitraryWorld.lean:203-216`: `structure
  ArbitraryLefschetzData (D : ArbitraryBCInputs) where cup : ∀ (V) (A : AnalytificationData V) (p : Nat), F_p →ₗ[ℚ]
  F_{p+1} | lefschetz : ∀ (V) (A) (p : Nat) (Z : codimensionCycles V.X p), D.cycleClass V A (p + 1) (successorNative
  Operator V p Z) = cup V A p (D.cycleClass V A p Z)`. Docstring `:200-202`: "Grade: classical-unimplemented — the
  hard-Lefschetz/hyperplane realization of the principal-cut successor."
* Cohomological lift of the native operator — OWNER `GSTClassicalHodgeGradedNativeCohomologyRealization.lean:82-88`:
  "Descend the graded native transport to the actual source cycle-class range, landing in ambient target cohomology."
  `noncomputable def gradedRangeOperatorIntoAmbient (A : SourceCycles V p →ₗ[ℚ] TargetCycles V q) (hA :
  GradedKernelStable (H := H) A) : LinearMap.range (H.cycleClass p) →ₗ[ℚ] TargetCoh H q where toFun := fun x =>
  H.cycleClass q (A (sourceRangeRepresentative x))`; `gradedAmbientOperator` (`:107-114`) := `Classical.choose
  (LinearMap.exists_extend (gradedRangeOperatorIntoAmbient A hA))`, with `gradedAmbientOperator_comp_rangeSubtype`
  (`:118-125`). So `cup` is pinned on `A_q` by the square and is an arbitrary extension off `A_q`.
* Transport (GLM-PROPOSED, §5 `sourceTransport`): `T_{q,k} : codimensionCycles V.X q →ₗ[ℚ] codimensionCycles V.X (q+k)`,
  `T_{q,0} = id`, `T_{q,k+1} = T_{q+1,k} ∘ successorNativeOperator V q`. The transported cycle `Z := T_{q,p−q} D` is
  ACTUAL of codimension `p`; `sourceTransport_class` gives `H.cycleClass p Z = cupIterate … q (p−q) v` from `p−q`
  applications of `lefschetz` (`cupIterate` as in W19-audit §7). Its class is Hodge by `algebraic_is_hodge p Z`.
* Trace (owner-native): `Tr(q_p, D) := q_p (H.cycleClass p (T_{q,p−q} D))`. "Transport back to X with nonzero trace" =
  `Tr(q_p, D) ≠ 0`; it PAYS `q_p` by the actual cycle `Z`.
* Centre variant: a source that is a cycle on a centre `C ⊆ X` (grade `q − c` on `C`) first needs the GRADED centre
  push, a NEW hypothesis (`CenterPushforward`, W19-audit §5/§7; the owner's `GeometricPushforwardNaturality` is for
  endomorphisms at one grade). A source that is already a cycle on X needs no such field; only this variant is treated.

## 2. (b) The trace on paper

### 2.1 Pairing form (GLM-INFERENCE)
`ω := c_1(O_X(1)) ∈ H²(X,ℚ)`, `L(x) := ω ∪ x`. On paper `cup = L`; the identification `cup_is_lefschetz` is NOT in owner
Lean (W19-audit §3). Poincaré duality makes `⟨x, β⟩ := ∫_X x ∪ β` nondegenerate on `H^{2p} × H^{2n−2p}`, so every
`q_p` is `x ↦ ⟨x ∪ β_p⟩` for a unique `β_p = PD^{-1}(q_p)`; the detector is PRESCRIBED, so `β_p` is fixed before `Z`.
For a grade-`q` source transported `k := p − q` times: `Tr = q_p (L^{k} v) = ∫_X ω^{k} ∪ v ∪ β_p`.

### 2.2 Exact criterion (GLM-INFERENCE; needs hard Lefschetz)
`P^{2m} := ker (L^{n−2m+1} : H^{2m} → H^{2n−2m+2})` (`2m ≤ n`); Lefschetz decomposition `v = Σ_{j=0}^{q} L^{j} v_j`,
`v_j ∈ P^{2(q−j)}`; LEVEL `ℓ(v) := max {j | v_j ≠ 0}`. Hard Lefschetz (`L^{n−2m} : H^{2m} ≅ H^{2n−2m}`) gives
(F1) `0 ≠ w ∈ P^{2m} ⟹ (L^{i} w ≠ 0 ⟺ i ≤ n − 2m)`, and (F2) `H^{2r} = ⊕_i L^{i} P^{2(r−i)}`.
**Criterion.** `v ≠ 0` in `H^{2q}`, `k ≥ 0`: `L^{k} v ≠ 0 ⟺ k ≤ n − 2q + ℓ(v)`.
*Proof.* `L^{k} v = Σ_j L^{j+k} v_j`; the `j`-term lies in the `i = j+k` summand of `H^{2(q+k)}` and vanishes iff
`j + k > n − 2(q−j) = n − 2q + 2j` (F1), i.e. iff `k > n − 2q + j`. So `L^k v ≠ 0` iff some `v_j ≠ 0` has
`k ≤ n − 2q + j`. ∎
(C1) `k ≤ n − 2q` ⟹ `L^k` is injective on `H^{2q}`; in the spine's range (`n ≥ 2p`, `q < p`) the transport never kills a
nonzero source. (C2) The largest grade reachable from `v` is `n − q + ℓ(v)`; a primitive `v` reaches only `n − q`.
(C3) For `2q ≤ n`, `v ≠ 0`: `L^{n−2q} v ≠ 0` ALWAYS (`n − 2q ≤ n − 2q + ℓ(v)`). For `v = L^j w`, `w` primitive of grade
`q − j`, the task's condition `n − 2q + j > n − 2(q − j)` reads `j > 2j`, impossible for `j ≥ 0`.
(C4) `ℓ(L^{k} v) = k + ℓ(v)` when `L^{k} v ≠ 0`; a class transported by `k ≥ 1` steps is never primitive.
Check (`check_w31.py`, `(P¹)⁴`, `n = 4`, `q ∈ {0,1,2}`, 789 random rational vectors): criterion, (C1)'s threshold
(`L^k` injective on all of `H^{2q}` iff `k ≤ n − 2q`), (C4), and `primitive ⟺ Λ v = 0 ⟺ L^{n−2q+1} v = 0`: ALL OK.

### 2.3 Which supplied input the proof needs, in owner names
Hard Lefschetz. OWNER holds it only as hypotheses: `GeometricHigherLefschetzData` field `hardLefschetz :
Function.Surjective cupH2` (`GSTUniversalCodimensionTwoPrimitiveExtraction.lean:54-68`, field `:59`; `cupH2 :
ClassicalHodgeFiber V H 1 →ₗ[ℚ] ClassicalHodgeFiber V H (d - 1)`, grade `1 → d−1` only; likewise
`GSTUniversalFourfoldPrimitiveExtraction.lean:61`), and the hypothesis `bettiHardLefschetz : WL ≃ₗ[ℚ] WH` of OWNER
`upper_hodge_of_lower_native_sources` (`GSTCardinalLowHalfLefschetzTransfer.lean:38-54`): from `cycleClassLow : AL →ₗ[ℚ]
WL`, `cycleClassHigh : AH →ₗ[ℚ] WH`, `nativeAmple : AL →ₗ[ℚ] AH`, `bettiHardLefschetz`, `hcanonical : ∀ z, cycleClassHigh
(nativeAmple z) = bettiHardLefschetz (cycleClassLow z)` and `hlow : Function.Surjective cycleClassLow` it concludes
`Function.Surjective cycleClassHigh`. This IS D.31 in the owner's abstract form (`hlow` + `hcanonical` + a SUPPLIED
Betti isomorphism ⟹ the upper grade is paid; docstring `:36-37`: "No algebraic inverse Lefschetz or analytic Hodge-star
correspondence is assumed"). None of these is a law about `cup V A q` at arbitrary `q`; `ArbitraryLefschetzData` has no
nonvanishing law (W19-audit §2). New field (§5 `HardLefschetzCup`): injectivity of `cupIterate q k` for `2(q+k) ≤ n`. OPEN.

### 2.4 Counter-models: `L^{k} v = 0` with `v ≠ 0` actual, spine square satisfied
* CM1 (record level). `H' := { H with cycleClass := fun q => if q = 0 then H.cycleClass 0 else 0 }` is a valid
  `HodgeBigradedBettiData` carrying a full `GeometricCycleClassSpine` with `cup := 0` (OWNER `zeroCycleClassSpine`,
  `GSTClassicalHodgeGeometricCycleClassSpine.lean:162-181`, through W19-audit §2-3). For `Z₀` with `H.cycleClass 0 Z₀ ≠ 0`
  the field `lefschetz V A 0 Z₀` reads `0 = cup V A 0 (H.cycleClass 0 Z₀)`: the ACTUAL nonzero `cl_0 Z₀` is killed at
  step 1, and the free source transports to the zero class at every grade `≥ 1`. Lean: `cup_kills_actual_of_zero_successor`
  (§5), one `rw`. The spine fields (`:60-92`: `algebraic_is_hodge`, `pushforward_naturality`, `principalCutPair` `:73-77`,
  `principalCutPair_native` `:79-84`, `principalCut_hodge` `:86-92`) all hold on `H'`.
* CM2 (abstract nilpotent). `E = ℚ × ℚ`, `L (a, b) = (0, a)`: `L ≠ 0`, `L² = 0`; `v = (1,0)`: `v ≠ 0`, `L v = (0,1) ≠ 0`,
  `L² v = 0` (§5 `exists_nilpotent_killing`). The square pins `cup` only on `A_q`; the one other spine constraint on it
  is `principalCut_hodge` (`:86-92`: the Hodge subspace of grade `p` is carried into that of grade `p + 1`). A
  nilpotent `L` placed on Hodge subspaces of dimension `≥ 2` (or on a complement of them) meets both, so CM2 is
  consistent with the square and the spine; it is NOT realised by the geometric `L` in range (C1). Genuine realisation
  (GLM-INFERENCE; checked): `X = E₁ × E₂`, `q = 1`, `p = 2 > n/2` (out of range): `D = [E₁×pt] − [pt×E₂]` is actual,
  Hodge, nonzero and primitive (`D·H = 1 − 1 = 0`), and `L D = D·H = 0`.

## 3. (c) "Genuine": the free source and what it pays

### 3.1 The free grade-0 source (correction of "[pt]")
Grade 0 is codimension 0: `Z₀ := codimensionZeroFundamentalCycle V : codimensionCycles V.X 0` (OWNER
`GSTClassicalHodgeCodimensionZeroFundamentalCycle.lean:92`); the leaf `H.cycleClass 0 Z₀ ≠ 0` is OWNER
`codimensionZeroPoint_cycleClass_ne_zero` (`GSTClassicalHodgeZeroWeightLocalSeed.lean:93`, under the degree-trace
semantics; W19-audit §4). A CLOSED POINT has coheight `n` (grade `n`, class in `H^{2n}`) and `L` kills it, so "point
source" must read "fundamental-class source". Its transport is `Z_p := T_{0,p} Z₀` (ACTUAL codimension `p`; on paper
`[H^p]`), with `ω_p := H.cycleClass p Z_p = cupIterate 0 p (H.cycleClass 0 Z₀)`; on paper `H.cycleClass 0 Z₀ = c·1`,
`c ≠ 0`, so `ω_p = c·ω^p = c·cl_p [H^p]`. Genuineness: (G1) is the leaf; (G2) is `algebraic_is_hodge`; (G3) ⟸ (G1).

### 3.2 Monogenic payment (exact theorem, GLM-PROPOSED §5)
**For every `V`, `A`, `p` and every SUPPLIED `L : ArbitraryLefschetzData D`: every detector `q_p` with
`q_p (cupIterate D L V A 0 p (D.cycleClass V A 0 Z₀)) ≠ 0` is paid by the actual cycle `Z_p`** (`source_pays`). The
witness is independent of `q_p`. The paid set is exactly `{q_p | q_p (ω_p) ≠ 0}`, the complement of the annihilator of
the line `ℚ·ω_p`; on paper, for the dual class `β_p = ω^{n−p}`, `Tr = c·∫_X ω^n = c·deg_H(X) ≠ 0`.
Owner's name for the line part — OWNER `GSTStratificationGate.lean:127-135`: `def MonogenicStratum (V) (H) (p : ℕ) :
Prop := ∃ Z : codimensionCycles V.X p, ∃ hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p), ∀ x :
ClassicalHodgeFiber V H p, ∃ r : ℚ, x = r • (⟨H.cycleClass p Z, hZ⟩ : ClassicalHodgeFiber V H p)`. OWNER
`chartHodgeStatement_of_monogenic_stratum` (`:319-326`): `MonogenicStratum V H p → ChartHodgeStatement V H p`. Hence in
the monogenic stratum EVERY demanding detector is paid (`monogenic_pays`, §5, via `chart_pays_every_demanding_detector`).
The point source pays all demanding detectors exactly when its class generates the fibre: `ω_p ≠ 0` and `MonogenicStratum
V H p` (then `ω_p ∈ ℚ·cl Z`, `ω_p ≠ 0`). Monogenicity is a property of the fibre, not of the source.

### 3.3 What the point source can never pay
Let `α` be a nonzero PRIMITIVE rational Hodge class of grade `p` (`2p ≤ n`). By Hodge–Riemann (OPEN in Lean) `β_α :=
L^{n−2p} α` is a Hodge class of grade `n − p` with `⟨α ∪ β_α⟩ ≠ 0` (definiteness on primitive `(p,p)` classes), while
`⟨ω^p ∪ β_α⟩ = ∫_X ω^{n−p} ∪ α = 0` (α primitive, `n − p ≥ n − 2p + 1`). So `q_α : x ↦ ⟨x ∪ β_α⟩` DEMANDS payment and
reads `0` on `ω^p`: **the free source pays nothing to any detector dual to a primitive Hodge direction**. A grade-`q`
source of level `ℓ` yields classes of level `≥ p − q + ℓ ≥ 1`, likewise orthogonal to those duals.

### 3.4 What remains for the rest of the fibre
(Rem-p) `∀ q_p, q_p (ω_p) = 0 → (∃ α : ClassicalHodgeFiber V H p, q_p α.val ≠ 0) → ∃ Z : codimensionCycles V.X p,
q_p (H.cycleClass p Z) ≠ 0`.
`source_pays` + (Rem-p) is the detector form of `ChartHodgeStatement V H p` (conversely a nonzero Hodge `α` has a
functional `q_p` with `q_p α ≠ 0`, by extension off the line `ℚ·α`; W15 S23 `GSTClassicalHodgeAtomicAnnihilator`).
(Rem-p) is untouched by lower-grade transport: no transported class is primitive (C4), and the lower grades `1 ≤ q < p`
are not free in the record (W19-audit §4). On paper the fibre is `⊕_{j=0}^{p} L^{j} P^{hod}_{p−j}`; the point source pays
the line `j = p`; the summands `j < p` need the lower-grade Hodge statement at grade `p − j` (W19 R2') for `j ≥ 1` and
the grade-`p` primitive statement (W19 R1) for `j = 0`.

## 4. (d) Comparison with the parallel notes
* W15 (this directory) — AGREED: push-forward of actual cycles is supplied (`pushforward_cycleClass`, W15 §3) and the read
  `q (cl Z)` is owner-native. D.31 uses the owner's on-`X` operator, so `B`, `π`, `hγ` are not needed; W15's
  `read_of_transport` (one direction) has the shape of `source_pays`.
* session-037 W15 — AGREED: its `transport_visible_to_native` is `source_pays` with `π` replaced by `cupIterate` and its
  square `hsq` by the SUPPLIED `lefschetz`. Its ambient seed `d^p H^p` in `π_*M^p` IS the point-source class, the only
  term of that formula defined without blow-up data; §3.3 says which detectors it cannot pay.
* W19 (this directory) — AGREED: `lefschetz` is SUPPLIED without nonvanishing content; (R3) is paid by the square; grade 0
  is the only free grade; the descent buys only the line `ℚ·ω^p`; (R1) remains. ADDED: the criterion `k ≤ n − 2q + ℓ(v)`,
  "transported classes are never primitive", the Hodge–Riemann dual detectors, CM1/CM2, and the owner theorem
  `upper_hodge_of_lower_native_sources`. PARTIAL: W19-audit §4 says the descent "buys exactly the lowest piece `ℚ·ω^p`";
  D.31 adds that this line is paid only to detectors with `q_p (ω_p) ≠ 0`, and `ω_p = 0` fits the record.
* session-037 W19 — PARTIAL, as in W19-audit §6: `descent_iff` is correct; `lowerGradesActual` lives in ONE space and
  models neither (R3) nor the Hodge subspace. Its pairing half (`θ = Σ ± H^j u_j`) generalises the trace; D.31 treats the
  case `θ = β_p` and agrees that the Hodge–Riemann input is OPEN.
* Task hints — corrected: "[pt]" at grade 0 is `[X]` (§3.1); `L^{n−2q} v ≠ 0` for `2q ≤ n`, `v ≠ 0` (§2.2 C3).

## 5. (e) Candidate Lean for the integrator (GLM-PROPOSED, unchecked; no Lean file written)
```lean
open GSTG0DArbitraryWorld GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G

/-- Native transport: k principal-cut successors of a grade-q cycle (owner operator iterated). -/
def sourceTransport (V : SmoothProjectiveComplexScheme) : (q k : ℕ) → codimensionCycles V.X q →ₗ[ℚ]
    codimensionCycles V.X (q + k)
  | _, 0 => LinearMap.id
  | q, k + 1 => (sourceTransport V (q + 1) k).comp (successorNativeOperator V q)

/-- Its class is the supplied cup iterate (`cupIterate` as in W19-descent-audit §7). -/
theorem sourceTransport_class (D : ArbitraryBCInputs) (L : ArbitraryLefschetzData D)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) : ∀ (q k : ℕ) (Z : codimensionCycles V.X q),
      D.cycleClass V A (q + k) (sourceTransport V q k Z) = cupIterate D L V A q k (D.cycleClass V A q Z)
  | _, 0, Z => by simp [sourceTransport, cupIterate]
  | q, k + 1, Z => by
      rw [sourceTransport, LinearMap.comp_apply, cupIterate, LinearMap.comp_apply, sourceTransport_class,
        L.lefschetz V A q Z]

/-- MONOGENIC PAYMENT: a detector reading the transported source is paid by an ACTUAL grade-p cycle. -/
theorem source_pays (D : ArbitraryBCInputs) (L : ArbitraryLefschetzData D) (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) {q p : ℕ} (hpq : q ≤ p) (Z : codimensionCycles V.X q)
    (qₚ : RationalSingularCohomology A (2 * p) →ₗ[ℚ] ℚ)
    (hseen : qₚ (cupIterate D L V A q (p - q) (D.cycleClass V A q Z)) ≠ 0) :
    ∃ W : codimensionCycles V.X p, qₚ (D.cycleClass V A p W) ≠ 0 := by
  refine ⟨sourceTransport V q (p - q) Z, ?_⟩
  have h := sourceTransport_class D L V A q (p - q) Z
  rw [Nat.add_comm q (p - q), Nat.sub_add_cancel hpq] at h  -- grade `q + (p - q)` → `p`
  rw [h]; exact hseen

/-- The chart statement pays every demanding detector (its detector form, one direction). -/
theorem chart_pays_every_demanding_detector (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ)
    (hC : ChartHodgeStatement V H p) (qₚ : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (α : ClassicalHodgeFiber V H p) (hα : qₚ α.val ≠ 0) :
    ∃ Z : codimensionCycles V.X p, qₚ (H.cycleClass p Z) ≠ 0 := by
  obtain ⟨Z, hZ⟩ := LinearMap.mem_range.mp (hC α.2)
  exact ⟨Z, by rw [hZ]; exact hα⟩

/-- In the owner's monogenic stratum every demanding detector is paid (OWNER `chartHodgeStatement_of_monogenic_stratum`). -/
theorem monogenic_pays (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ)
    (hmono : MonogenicStratum V H p) (qₚ : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (α : ClassicalHodgeFiber V H p) (hα : qₚ α.val ≠ 0) :
    ∃ Z : codimensionCycles V.X p, qₚ (H.cycleClass p Z) ≠ 0 :=
  chart_pays_every_demanding_detector V H p (chartHodgeStatement_of_monogenic_stratum V H p hmono) qₚ α hα

/-- CM1: the supplied square lets `cup` kill an ACTUAL class whenever the successor has zero class. -/
theorem cup_kills_actual_of_zero_successor (D : ArbitraryBCInputs) (L : ArbitraryLefschetzData D)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (q : ℕ) (Z : codimensionCycles V.X q)
    (hS : D.cycleClass V A (q + 1) (successorNativeOperator V q Z) = 0) :
    L.cup V A q (D.cycleClass V A q Z) = 0 := by rw [← L.lefschetz V A q Z, hS]

/-- CM2 (Mathlib only): nilpotent `L ≠ 0` with `v ≠ 0`, `L v ≠ 0`, `L² v = 0`. -/
theorem exists_nilpotent_killing : ∃ (L : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) (v : ℚ × ℚ), L ≠ 0 ∧ v ≠ 0 ∧ L v ≠ 0 ∧
    (L ∘ₗ L) v = 0 := by
  refine ⟨LinearMap.prod 0 (LinearMap.fst ℚ ℚ), (1, 0), ?_, ?_, ?_, ?_⟩
  · intro h; have := congrFun h (1, 0); simp [LinearMap.prod_apply] at this
  · simp
  · simp [LinearMap.prod_apply]
  · simp [LinearMap.prod_apply]

/-- NEW SUPPLIED field (absent from owner Lean): hard Lefschetz for `cup` up to the middle dimension. -/
structure HardLefschetzCup (D : ArbitraryBCInputs) (L : ArbitraryLefschetzData D) (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (d : ℕ) where
  injective : ∀ q k : ℕ, 2 * (q + k) ≤ d → Function.Injective (cupIterate D L V A q k)
```
Integrator obligations: the equation lemmas of the two pattern-matching definitions; `Nat.sub_add_cancel`;
`LinearMap.prod_apply`, `LinearMap.fst` (`Mathlib/Algebra/Module/LinearMap/Prod.lean`); the coercion `α.val` of the
abbrev `ClassicalHodgeFiber` (check it is `↥(rationalHodgeSubspace (H.hodgeBigrading p))` so that `α.2` has the type the
owner uses at `GSTStratificationGate.lean:273-274`).

## 6. Paid / assumed / open
* PAID (OWNER): `successorNativeOperator` (definition); the square `lefschetz`; spine fields `algebraic_is_hodge`,
  `principalCut_hodge`; `chartHodgeStatement_of_monogenic_stratum`; `upper_hodge_of_lower_native_sources` as the abstract
  transport theorem; the grade-0 leaf on connected carriers (W19-audit §4).
* ASSUMED (SUPPLIED): `ArbitraryLefschetzData.cup/lefschetz` (G0-D, classical-unimplemented); `cup = L`
  (`cup_is_lefschetz`, not in owner Lean); `bettiHardLefschetz`; Poincaré duality, `q_p = ⟨· ∪ β_p⟩` (paper only).
* OPEN: hard Lefschetz / Lefschetz decomposition for `cup` on arbitrary `V` (`HardLefschetzCup`); the nonvanishing
  `cupIterate 0 p (cl_0 Z₀) ≠ 0` (the record permits `0`); Hodge–Riemann definiteness (§3.3); (Rem-p) for detectors
  vanishing on `ω_p`, including every detector dual to a primitive Hodge class; the centre push (W19-audit §7).
