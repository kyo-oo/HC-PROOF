# W15 (B.15) — Transport the exceptional class to native codimension cycles on X (GLM worker 15, 2027-01-01)

Pins: repo `58c25b32` (`glm53/universal-gst-word`); Mathlib `/tmp/mathlib-src/mathlib4-4.33.0-rc2` (paths under
`Mathlib/`). Siblings read in full: W07 (§2-3, §5, §7), W09, W11, W13; not repeated. Checks (not proofs):
`python3 -I /tmp/w15_check/check_w15.py`. No Lean was run. Labels: OWNER (file:line) / GLM-PROPOSED (Lean, unchecked)
/ GLM-INFERENCE (paper) / OPEN. Setting: `V : SmoothProjectiveComplexScheme` (GSTProjectiveOverC.lean:75-79), `H :
HodgeBigradedBettiData V`, `n = dim V.X ≥ 2p`, center `C` of grade `c < p`, `π : B → V.X` proper birational, `E_J`
the exceptional Cartier divisor, `q(x) = ∫_X α ∪ x` on `H^{2p}`, `cl := H.cycleClass p`.

## 0. Verdict

1. **No blow-up exists at the pin.** `BlowingUp`, `Blowup`, `AffineBlowup`, `blowUp`: 0 hits in `Mathlib/`. The only
   ingredient is `reesAlgebra` (RingTheory/ReesAlgebra.lean:39-56; docstring :16-17 "will potentially enable us to
   calculate some blowup in the future"). `AlgebraicCycle.pushforward`: 0 hits; the push is `AlgebraicCycle.map`
   (AlgebraicGeometry/AlgebraicCycle/Basic.lean:69-71) for ANY `[QuasiCompact f]` with two weight functions. So `B`, `π`,
   `[QuasiCompact π]` are SUPPLIED data, never constructed (W07 §1, §5(iii)).
2. **The transport is OWNER glue over Mathlib.** Given `γ : codimensionCycles B.X p` (a representative of
   `E_J^p ∩ [B]`, SUPPLIED), `transport π p γ := ⟨shiftedPushforward π 0 p γ, _⟩ : codimensionCycles V.X p` is
   GLM-PROPOSED from OWNER `shiftedPushforward_support` (GSTClassicalHodgeShiftedCyclePushforward.lean:128-134) and
   Mathlib `ENat.toNat_eq_iff` (Data/ENat/Basic.lean:305). Its coefficients are Mathlib `map_apply`/`mapCoeff`.
3. **Support lemma (exact).** `support (transport π p γ) ⊆ C` follows from Mathlib
   `Function.locallyFinsupp.support_map_subset_of_forall_mem` (Topology/LocallyFinsupp/Pushforward.lean:70-74) from
   ONE supplied geometric fact `hγ : ∀ x ∈ γ.support, π x ∈ C` (= "supp γ ⊆ E_J" and "π(E_J) ⊆ C", the latter from
   `J ⊆ I_C`). No weight, Hodge or detector input. The push lands on the center and nowhere else.
4. **Class identity (b): ABSENT as a theorem.** No owner statement has the form `H.cycleClass p (AlgebraicCycle.map
   π _ _ Z) = …`. It exists only as SUPPLIED fields: `GeometricPushforwardNaturality.naturality`
   (GSTClassicalHodgePrimitivePushforwardNaturality.lean:55-58, endomorphisms `V.X ⟶ V.X` only),
   `SchemeBlowupGysin.cycleClass_natural` (GSTUniversalChowRetractToTarget.lean:466-471; docstring :418-421 "do NOT
   construct the blowup in Mathlib"), `ActualXFiniteProjectiveNativeTrace.push_cycleClass_natural`
   (GSTActualXHodgeResidualProjection.lean:978-981, finite projection). It must be a new hypothesis
   `pushforward_cycleClass` (§3). The detector read `q (cl Z)` needs NEITHER it nor a cohomological push (W07 §2).
5. **Examples (c).** Point on a surface, `p = 1`: `π_* E = 0` (`mapCoeff = 0`: `coheight η_E = 1 ≠ 2`). Curve `C`
   in a threefold (`c = 2`), `p = 2`: `π_* E² = (−1)¹ s₀(N) ∩ [C] = −[C]`, one term, on `C`. The item's `s₁(N) ∩ [C]`
   is the `p = 3` push: `π_* E³ = s₁(N) ∩ [C] = −c₁(N_{C/X}) ∩ [C]`, a 0-cycle of degree `−deg N = deg K_C −
   deg K_X|_C` (line in `P³`: `−2`). Both land on `C` (§4).
6. **Consequence (d).** `Z = Σ_W λ_W [W]` over grade-`p` points `W` of `V.X` with `W ∈ C`; read `Σ_W λ_W q(cl[W])`.
   The transport is useful iff some `W ⊂ C` has `q(cl[W]) ≠ 0`: OPEN, and it is W09 `CenterAcquisition` / W11
   `ForcedJumpAcquisition` with the jump conditions dropped; W13 CM1 gives a detector-independent blind bank. NOTHING
   in owner Lean constructs a grade-`p` prime inside a GIVEN `C` unconditionally (§5); the closest is W09 §4 (D2)
   `exists_centerPrime_of_regular` (GLM-PROPOSED, needs `htopC` + `RegularAt`).

## 1. Target statement (exact Lean types; `codimensionCycles` = GSTGeometricRealizationStage2D.lean:42-59)

```lean
namespace W15
open GSTGeometricRealizationStage2D GSTNativeCodimensionCyclePresentation GSTClassicalHodgeShiftedCyclePushforward

/-- The transport: a native codim-p cycle on B becomes a native codim-p cycle on X through the owner's
    shifted push at `d = 0` (Mathlib `AlgebraicCycle.map f` with natified-coheight weights). -/
noncomputable def transport {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (p : ℕ) (hp : 0 < p)
    (γ : codimensionCycles X p) : codimensionCycles Y p :=
  ⟨shiftedPushforward f 0 p γ, fun y hy => by
    have h1 := shiftedPushforward_support f 0 p γ y hy
    rwa [ENat.toNat_eq_iff hp.ne'] at h1⟩

/-- Coefficients: Mathlib's push at `y` (OWNER analog `actual_return_eval`, GSTNativePhaseReturnCore.lean:54-59). -/
theorem transport_apply {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (p : ℕ) (hp : 0 < p)
    (γ : codimensionCycles X p) (y : Y) :
    (transport f p hp γ).1 y =
      ∑ᶠ x ∈ f ⁻¹' {y}, γ.1 x * (if (Order.coheight x : ℕ∞).toNat = (Order.coheight (f x)).toNat then
        (f.residueDegree x : ℚ) else 0)

/-- OPEN acquisition on the center (never an axiom): the transported exceptional cycle is seen. -/
def ExceptionalTransportAcquisition (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (c p : ℕ) (G : Fin c → MvPolynomial (Fin (V.projective.n + 1)) ℂ) : Prop :=
  ∃ (B : SmoothProjectiveComplexScheme) (π : B.X ⟶ V.X) (hcπ : QuasiCompact π) (γ : codimensionCycles B.X p),
    (∀ x ∈ γ.1.support, π x ∈ (supportIdeal V.projective.immersion G).support) ∧
    ∀ q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ,
      (∃ α : ClassicalHodgeFiber V H p, q α.val ≠ 0) →
        ∃ W : CodimensionPoint V.X p, W.1 ∈ (supportIdeal V.projective.immersion G).support ∧
          q (H.cycleClass p (codimensionPointCycle V.X p W)) ≠ 0
end W15
```
Proof obligations in §2 and §7 (the support lemma `transport_support_subset` is §7 T2). `transport_apply` specializes on
`supp γ` (`(coheight x).toNat = p` there) to W07 (A2): `Z (W) = Σ_{x ∈ supp γ, π x = W} γ x · π.residueDegree x`; a
contracted component (`coheight (π x) < p`) gives `0`.

## 2. (a) The chain of maps and the status of each step

| # | object | exact name, file:line, type | status |
|---|---|---|---|
| i | blow-up of `V.X` along `J` | `BlowingUp`, `Blowup`, `AffineBlowup`, `blowUp`: **ABSENT** (grep over `Mathlib/`, 0 hits; only prose hits in Combinatorics/SimpleGraph/Regularity, RingTheory/ReesAlgebra.lean:17) | OPEN at pin; SUPPLIED `B`, `π : B.X ⟶ V.X` |
| i' | Rees algebra (the only ingredient) | `reesAlgebra (I : Ideal R) : Subalgebra R R[X]` := `{f | ∀ i, f.coeff i ∈ I ^ i}` — RingTheory/ReesAlgebra.lean:39-56; `adjoin_monomial_eq_reesAlgebra` :93-103; `reesAlgebra.fg (hI : I.FG)` :107; `instance : Algebra.FiniteType R (reesAlgebra I)`, `instance : IsNoetherianRing (reesAlgebra I)` :119-123 | MATHLIB (no `Proj`, no universal property, no `π`) |
| i'' | push of cycles along `π` | `AlgebraicCycle.map (f : X ⟶ Y) [QuasiCompact f] {N} [DecidableEq N] (wx : X → N) (wy : Y → N) (c : AlgebraicCycle X R) : AlgebraicCycle Y R := Function.locallyFinsupp.map f (Nat.cast <| mapCoeff f wx wy ·) f.isSpectralMap c` — AlgebraicCycle/Basic.lean:67-71; `mapCoeff f wx wy x := if wx x = wy (f.base x) then f.residueDegree x else 0` :54-56; `Hom.residueDegree f x := Module.finrank (Y.residueField (f x)) (X.residueField x)` — AlgebraicGeometry/ResidueField.lean:147-149; `Scheme.Hom.isSpectralMap [QuasiCompact f]` — Morphisms/QuasiCompact.lean:52-53 | MATHLIB |
| i''' | push support | `Function.locallyFinsupp.map_apply : map f w hf c y = ∑ᶠ x ∈ f ⁻¹' {y}, c x * w x` — Topology/LocallyFinsupp/Pushforward.lean:66-68; `support_map_subset_of_forall_mem (s) (t) (hc : c.support ⊆ s) (h : ∀ x ∈ s, w x ≠ 0 → f x ∈ t) : (map f w hf c).support ⊆ t` :70-74 | MATHLIB |
| ii | exceptional power as a native cycle on `B` | `γ : codimensionCycles B.X p` with `supp γ ⊆ E_J`; for `p = 1` the Weil divisor `E_J = Σ_{V ∈ CodimensionPoint B.X 1} mult_V (E_J) [V]` (Stage2D :68-70: no `IsWeilDivisor` at the pin); for `p ≥ 2` the component decomposition of `E_J^p ∩ [B]` | OPEN (W07 §5(i)): multiplicities of `E^p` are intersection theory; SUPPLIED |
| iii | owner wrapper at `d = 0` | `shiftedPushforward (f : X ⟶ Y) [QuasiCompact f] (d p) : codimensionCycles X (d + p) → AlgebraicCycle Y ℚ := fun Z => shiftedPushforwardRaw f d p Z` — GSTClassicalHodgeShiftedCyclePushforward.lean:112-116; `shiftedPushforwardRaw f d p Z := AlgebraicCycle.map f (relativeCodimensionWeight d) (fun y => (Order.coheight y).toNat) Z.1` :75-82; `relativeCodimensionWeight d x := (Order.coheight x).toNat - d` :52-53 | OWNER |
| iv | landing in `codimensionCycles V.X p` | `shiftedPushforward_support (f) [QuasiCompact f] (d p) (Z) : (shiftedPushforward f d p Z).support ⊆ {y | (Order.coheight y).toNat = p}` :128-134 gives the `toNat` subset; `ENat.toNat_eq_iff {m : ℕ∞} {n : ℕ} (hn : n ≠ 0) : toNat m = n ↔ m = n` (Data/ENat/Basic.lean:305) turns it into `Order.coheight y = p` for `p ≥ 1`; `mem_codimensionCycles_iff : Z ∈ codimensionCycles X p ↔ Z.support ⊆ {x | Order.coheight x = p}` — Stage2D :62-66 | GLM-PROPOSED glue (W07 §5(iv) "unwritten glue") |
| v | support on the center | `transport_support_subset` (§7 T2) via `support_map_subset_of_forall_mem` with `s := γ.1.support`, `t := C`, weight hypothesis discharged by `fun _ hx _ => hγ _ hx` | GLM-PROPOSED; needs SUPPLIED `hγ` |
| vi | presentation of the pushed cycle | `presentationOfNativeCycle (X) [CompactSpace X] (p) (Z) : FiniteCodimensionPresentation X p := Finsupp.ofSupportFinite (fun x => Z.1 x.1) _` — GSTCompactNativeCyclePresentation.lean:35-48; `native_cycle_support_finite` :25-31; `packet_roundtrip (p) (Z) : realizeFiniteCodimensionPresentation V.X p (presentationOfNativeCycle V.X p Z) = Z` — GSTNativeActualPulseRange.lean:35-36 | OWNER (`V.X` compact: projective) |
| vii | the pushed cycle as a ℚ-combination of grade-p points | `Z = realizeFiniteCodimensionPresentation V.X p (presentationOfNativeCycle V.X p Z) = Σ_{W ∈ supp} Z(W) • codimensionPointCycle V.X p W` (definitions GSTNativeCodimensionCyclePresentation.lean:37-61); `cl Z = Σ_W Z(W) • cl (codimensionPointCycle V.X p W)` — `linearMap_realizeFiniteCodimensionPresentation` :135-145 | OWNER |

**Why `AlgebraicCycle.map π (…)` is supported on grade-`p` points of `V.X` and how it corresponds to a
`codimensionCycles V.X p` element.** `mapCoeff` is `0` unless `(coheight x).toNat = (coheight (π x)).toNat`. For
`x ∈ supp γ`, `coheight x = p`, so a nonzero contribution forces `(coheight (π x)).toNat = p`, hence `coheight (π x)
= p` (`p ≥ 1`, `toNat_eq_iff`). So every point of the support of the push has grade exactly `p`: the push is the
submodule element `⟨shiftedPushforward π 0 p γ, proof⟩`. Classically this is the push-forward of Fulton 1.4: a
component `V` of `γ` with `dim π(V) = dim V` contributes `[κ(V) : κ(π(V))] · [π(V)]`, one with `dim π(V) < dim V`
contributes `0` (contracted: `coheight π(η_V) < p`). `residueDegree` IS `[κ(V):κ(π(V))]` (ResidueField.lean:147-149;
`0` when infinite, which cannot occur for a birational `π` on a component of equal dimension).
*Remark.* The raw form `AlgebraicCycle.map π (fun x => Order.coheight x) (fun y => Order.coheight y) γ.1` (ℕ∞ weights)
has `mapCoeff = if coheight x = coheight (π x) then residueDegree else 0`, needs no `toNat` bridge, and agrees with
`transport` on `supp γ`; the owner wrapper is used only because `shiftedPushforward_support` is already OWNER.

**`hγ` on paper (GLM-INFERENCE, authenticates the SUPPLIED hypothesis).** `J · O_B = O_B(−E_J)` is invertible and
`E_J = V(J O_B)` as a set; `J ⊆ I_C` gives `J O_B ⊆ I_C O_B`, so `E_J ⊇ V(I_C O_B) = π⁻¹(C)`, hence
`π (supp (E_J^p ∩ [B])) ⊆ π(E_J) ⊆ C` (equality `π(E_J) = C` for a regular centre; for `I² ⊆ J ⊆ I` the jump locus).

## 3. (b) The class identity `cl_X (π_* γ) = π_* (cl_B γ)`

**Setting (paper).** `π : B → X` proper, `B`, `X` smooth projective of one dimension `n` (a blow-up qualifies),
`p ≤ n`. The honest Betti cycle class factors as `CH^p(Y) → H_{2(n−p)}(Y, ℚ) →^{PD_Y} H^{2p}(Y, ℚ)`, the first arrow
sending `[W]` to the homology fundamental class of `W` (reduced structure). Put `π^*_{coh} := PD_X ∘ π^{hom}_* ∘
PD_B^{-1} : H^{2p}(B) → H^{2p}(X)` (no degree shift: `dim B = dim X`).

**Proposition (GLM-INFERENCE; standard topology, AUTHENTICATES the owner-native `transport` only).**
`∀ γ ∈ CH^p(B), cl_X (π_* γ) = π^*_{coh} (cl_B γ)`.
*Proof.* Both sides linear; take `γ = [V]`, `V ⊂ B` irreducible, `dim V = n − p`. By the factoring,
`π^*_{coh}(cl_B[V]) = PD_X(π^{hom}_*[V])`. (1) `dim π(V) < n − p`: the cycle push is `0` (Fulton 1.4; natively
`mapCoeff = 0`, §2 step iv) and `π^{hom}_*[V] = 0` because `H(V) → H(X)` factors through `H_{2(n−p)}(π(V)) = 0` (a
compact complex variety of complex dimension `d` is a CW complex of real dimension `2d`). (2) `dim π(V) = n − p`:
`π|_V` is generically finite of degree `d = [κ(V) : κ(π(V))]`, `π_*[V] = d[π(V)]` (Fulton 1.4; natively
`residueDegree`), and `π^{hom}_*[V] = d[π(V)]` (fundamental class under a generically finite proper map: resolve
indeterminacies, then the transfer for finite maps). So `π^*_{coh}(cl_B[V]) = d PD_X[π(V)] = cl_X(d[π(V)])`. ∎

**Which owner field or law would carry it.** `H.cycleClass p` is a bare field (GSTGeometricRealizationStage2G.lean:
134-137: `cycleClass : ∀ p : Nat, codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology analytification (2 * p)`)
of `HodgeBigradedBettiData` (:126-137) with NO law. Grep `cycleClass.*AlgebraicCycle.map`,
`cycleClass.*shiftedPushforward`, `cycleClass.*locallyFinsupp.map` over `GST*.lean`: 0 hits. **Statement of absence:**
no owner theorem has the form `H.cycleClass p (AlgebraicCycle.map π _ _ Z) = …`. The laws of that shape are fields of
SUPPLIED structures:

| structure | file:line | the field | why it does not apply to `transport` |
|---|---|---|---|
| `GeometricPushforwardNaturality V H p (f : V.X ⟶ V.X)` | GSTClassicalHodgePrimitivePushforwardNaturality.lean:47-58 | `naturality : ∀ Z : codimensionCycles V.X p, H.cycleClass p (smoothProjectiveNativePushforward V f p Z) = cohomologyPushforward (H.cycleClass p Z)` (:55-58) | same `H` on both sides (`f` an endomorphism); the push is `smoothProjectiveNativePushforward` (GSTClassicalHodgeProjectivePointTransport.lean:188-194), not `AlgebraicCycle.map π`; SUPPLIED |
| `SchemeBlowupGysin B C T HB HC HT c p` | GSTUniversalChowRetractToTarget.lean:447-480 | `native : (i : Option (Fin (c-1))) → codimensionCycles (blowupHodgeSource B C c i).X (blowupSourceCodim p c i) →ₗ[ℚ] codimensionCycles T.X p` (:453-455); `cycleClass_natural : HT.cycleClass p (native i Z) = betti i (HB.cycleClass … Z)` (:466-471) | every field SUPPLIED; `native none` is not `transport`; docstring :418-421 "do NOT construct the blowup in Mathlib" |
| `ActualXFiniteProjectiveNativeTrace F` | GSTActualXHodgeResidualProjection.lean:970-984 | `push_cycleClass_natural : HP.cycleClass p (nativePush Z) = F.bettiPush (HX.cycleClass p Z)` (:978-981) | finite projection, not a blow-up; SUPPLIED |
| `GSTNativeExceptionalInteraction.proper_blowup_mixed_push` | GSTUniversalResolvedSupportHodge.lean:2638-2648 | `push (pull source * exceptional^c) = sign * (source*center)` | abstract ring law; `push : B →+ A` is a hypothesis; no `cycleClass` |

Hence it must be supplied as a NEW hypothesis, named `pushforward_cycleClass` (GLM-PROPOSED, never an axiom; §7). It is
the owner's `GeometricPushforwardNaturality` with `f : V.X ⟶ V.X` replaced by `π : B.X ⟶ V.X`, `H` by `HB` on the
source and `smoothProjectiveNativePushforward` by `transport`; it needs `B : SmoothProjectiveComplexScheme` (SUPPLIED,
true on paper for a smooth centre).

**What the identity is for.** Only to turn the transported read into DOT's `a_* b^*` form: `q (cl_X Z) = (q ∘
cohomologyPushforward) (cl_B γ)` for `Z = transport π p γ`. The read `q (H.cycleClass p Z)` itself is OWNER (`read_of_pushed_cycle`,
W07 §7) and needs neither `pushforward_cycleClass` nor Hodge data on `B`. Sanity (A): `transport π 1 [E] = 0` forces
`cohomologyPushforward (cl_B E) = 0`, the familiar `π_* e = 0`.

## 4. (c) Worked examples and the support lemma

**Push formula (GLM-INFERENCE; DOT 0923 §2; W07 §4; W13 §2 step 3; checks 1-2 verify `σ_* ξ^k` for `r ≤ 4`).**
Regular centre `C` of codim `c`, `E = P(N_{C/X})`, `σ : E → C`, `ξ := c₁(O_{P(N)}(1))`, `O_B(E)|_E = O_{P(N)}(−1)`.
`E^p ∩ [B] = (−ξ)^{p−1} ∩ [E]`; `σ_*(ξ^k ∩ [P(N)]) = 0` for `k < c − 1` and `= s_j(N) ∩ [C]` for `k = c − 1 + j`
(`A(P(N)) = A(C)[ξ]/(ξ^c + c₁ξ^{c−1} + … + c_c)`, Fulton 3.3). Hence
`π_* E^p = 0` (`p < c`) and `π_* E^p = (−1)^{p−1} s_{p−c}(N_{C/X}) ∩ [C]` (`c ≤ p`).

**A. Point on a surface, `p = 1` (in range: `n = 2 ≥ 2p`).** `E ≅ P¹`, `c = 2`. `π_* E = 0` since `p < c`.
Natively: `E = codimensionPointCycle B.X 1 η_E` with `coheight η_E = 1`; `mapCoeff π _ _ η_E = if 1 = (coheight pt).toNat
then _ else 0 = if 1 = 2 then _ else 0 = 0`; `transport π 1 E = 0`; read `0`. (For completeness `π_* E² = −[pt]`,
the self-intersection `−1`; `p = 2 = n`, out of range.)

**B. Curve `C` in a threefold, `c = 2` (toy: `n = 3 < 4 = 2p`).** `N := N_{C/X}`, rank 2.
* `p = 2`: `π_* E² = (−1)¹ s₀(N) ∩ [C] = −[C]`. ONE component, `C` itself, since `coheight η_C = 2 = p`; coefficient
  `−1`. Natively `transport π 2 γ = (−1 : ℚ) • codimensionPointCycle V.X 2 η_C` for EVERY representative `γ` (e.g.
  `γ = −[Γ]`, `Γ` a relative hyperplane section of `σ`: the cycle on `B` is not unique, its push is). Read
  `q(cl π_*E²) = −q(cl[C])`, `Q(I_C) = −q(cl[C])`.
* `p = 3` (the item's `s₁`): `π_* E³ = s₁(N) ∩ [C] = −c₁(N) ∩ [C]`, a 0-cycle on `C` of degree `−deg N = deg K_C −
  deg K_X|_C`; a degree-`d` genus-`g` curve in `P³`: `−(4d − 2 + 2g)` (line `−2`, conic `−6`, twisted cubic `−10`).
  Its components are closed points of `C`, grade 3 in `X`. Out of range on a threefold; in range as `n = 6`, `c = 2`,
  `p = 3`, where `s₁(N) ∩ [C]` is a codim-1 cycle on the 4-fold `C`, i.e. a grade-3 prime of `X` on `C`.

**What they show.** In range with one term: `n = 4`, `C` a smooth surface (`c = 2`), `p = 2`: `π_*E² = −[C]`, read
`−q(cl[C])`; for a jump ideal `I² ⊆ J ⊆ I` the push is `π_*E_I^p + (jump terms)`, all on `C` (W13 §2 step 5).
Every component of the push is `π(V)` for a component `V` of `γ = E_J^p ∩ [B]`, and `π(V) ⊆ C`: for `c < p` the
codim-`(p−c)` subvarieties of `C` cut out by `s_{p−c}(N) ∩ [C]` (plus jump components), i.e. grade-`p` primes
`W ⊂ C`; for `c = p` the single component `C`. Nothing lands off the centre.

**Lemma (support; exact).** *Lean* (`transport_support_subset`, §7): for `f : X ⟶ Y` `[QuasiCompact f]`, `p ≥ 1`,
`γ : codimensionCycles X p`, `t : Set Y`, `(∀ x ∈ γ.1.support, f x ∈ t) → (transport f p hp γ).support ⊆ t`.
*Paper:* for any quasi-compact `π : B → X`, any weight functions `wx, wy`, any codim-`p` cycle `γ` on `B` with
`supp γ ⊆ π⁻¹(C)`: `supp(AlgebraicCycle.map π wx wy γ) ⊆ C`; hence with `C := (supportIdeal e G).support`,
`support(π_* E_J^p) ⊆ C` and `supp (presentationOfNativeCycle V.X p (transport π p γ)) ⊆ {W : CodimensionPoint V.X p | W.1 ∈ C}`.
*Proof.* `support_map_subset_of_forall_mem` with `s := γ.1.support`, `t := C`, weight premise `fun _ hx _ => hγ _ hx`;
the presentation statement from `Finsupp.ofSupportFinite` (support `{W | Z(W.1) ≠ 0} ⊆ Z.support`, `Subtype.val`
injective). `hγ` is the SUPPLIED `supp (E_J^p ∩ [B]) ⊆ E_J` plus `π(E_J) ⊆ C` (§2 end). ∎ (GLM-PROPOSED.)

## 5. (d) Consequence for acquisition

Let `C := (supportIdeal V.projective.immersion G).support` (rows `G : Fin c → _`, W09 §2) and `Z := transport π p hp γ`.
OWNER: `Z = realizeFiniteCodimensionPresentation V.X p φ` with `φ := presentationOfNativeCycle V.X p Z`
(`packet_roundtrip`, GSTNativeActualPulseRange.lean:35-36); `cl Z = Σ_{W ∈ φ.support} φ(W) • cl (codimensionPointCycle
V.X p W)` (`linearMap_realizeFiniteCodimensionPresentation`, GSTNativeCodimensionCyclePresentation.lean:135-145);
`q (cl Z) = Σ_{W ∈ φ.support} φ(W) q (cl [W])` (W07 §7 `read_of_pushed_cycle`). By the support lemma `φ(W) ≠ 0 ⟹
W.1 ∈ C`. Hence `Z = Σ_{W ⊂ C} λ_W [W]`, `λ_W = Z(W) = Σ_{x ∈ supp γ, π x = W} γ(x) · π.residueDegree x` (W07 (A2)),
and `q (cl Z) = Σ_{W ⊂ C} λ_W q (cl [W])`.

**Corollary (one direction, GLM-PROPOSED `read_of_transport`, §7).** `q (cl Z) ≠ 0 → ∃ W : CodimensionPoint V.X p,
W.1 ∈ C ∧ q (H.cycleClass p (codimensionPointCycle V.X p W)) ≠ 0` (W07 L2 with `ρ = 0`: the transported cycle has NO
component outside the centre, so there is no residual and the centre is the whole bank). **The converse is FALSE**
(F1, §6): a visible `W ⊂ C` need not be hit by any transported exceptional class. So the item's "useful exactly when"
must read "useful ONLY when some `W ⊂ C` has `q (cl[W]) ≠ 0`"; the transport moves the exceptional class faithfully but
spans only the Segre classes `s_{p−c}(N) ∩ [C]` and the jump terms on `C`.

**The open visibility step, smallest Lean-level statement (never an axiom):**
`∃ W : CodimensionPoint V.X p, W.1 ∈ (supportIdeal V.projective.immersion G).support ∧ q (H.cycleClass p
(codimensionPointCycle V.X p W)) ≠ 0`.
It is W09 `EmbeddedPrime V H c p q` with `RegularAt ∧ Jump` dropped, W11 `ForcedJumpAcquisition` with `G` given,
W13 `SingularContactAcquisition` with `¬ RegularAt` dropped; it implies the January target at `(α, q)` with `Z :=
codimensionPointCycle V.X p W` (W01 §3). Known obstruction (W13 §5): on a smooth complete intersection of ample
divisors every grade-`p` `W ⊂ C` reads `0` (Lefschetz), so the whole transported cycle reads `0` there; W13 CM1 gives
a detector-independent bank on `Sing(C)` that is blind while `X` has visible grade-`p` primes.

**Does anything in owner Lean construct a single grade-`p` prime inside a GIVEN centre `C`? No.**
* `CodimensionPoint X p := {x : X // Order.coheight x = p}` is an abbrev (GSTNativeCodimensionCyclePresentation.lean:33-34)
  with no constructor; `codimensionPointCycle` (:37-48) consumes a GIVEN point.
* Producers `∃ x : CodimensionPoint V.X p, …` in `GST*.lean` (GSTQuantaFluxResidualOrder.lean:107,145 `(Z.1) x.1 ≠ 0 ∧ …`,
  GSTQuantaFluxClosure.lean:210, GSTClassicalHodgeProjectiveDegreeTrace.lean:132, GSTSWordFusion.lean:604,640 `point_gap`)
  are "a nonzero presentation has a nonzero coordinate" or "two operators differ on an atom"; none mentions
  `globalCut`/`supportIdeal` within ±6 lines (grep): no producer places its point inside a centre.
* `mixedBank (I) : Finset X`, `actual_support_decomposes : (I.support : Set X) = ⋃ x ∈ mixedBank I, closure {x}`
  (GSTNativeActualMixedBranchBank.lean:21, 26-27) and `chartPrime_height (x) : (chartPrime hU x).height = Order.coheight x`
  (GSTNativeActualPrimeBank.lean:25-30) give the components of `C` (grade `c`) and the chart prime of a GIVEN point;
  `proper_simultaneous_bank` on `mixedBank (supportIdeal e G)` is blocked by `hgrade : ∀ b, coheight (x b) = p` (W09 §6 M1).
* `every_ambient_successor_point_has_directed_cut_component (V) (p) (z : CodimensionPoint V.X (p+1))` (W09 §2)
  generalises a GIVEN point; `actual_projective_global_sharp_cut`, `actual_local_cut` take the point/prime as input (W09 §2).
* Closest: W09 §4 (D2) `exists_centerPrime_of_regular` and W11 §4 `forced_bank_grade` (GLM-PROPOSED): `proper_family e_C
  ∅ (p − c)` on `C := (supportIdeal e G).subscheme` plus the dimension input `htopC` ("a closed point of a nonempty
  closed set of a finite-type scheme has coheight `dim`" is NOT in Mathlib, W09 §5) plus `RegularAt` for the grade lift.
  They produce SOME grade-`p` prime on `C`, never a visible one.

## 6. Failed identities and counter-models

* **F1 "visible `W ⊂ C` ⟹ some transported exceptional class is seen" (the item's "exactly when").** FALSE.
  `X = (P¹)⁴`, `α = (h₁−h₂)(h₃−h₄)`, `q(h_i h_j) = σᵢσⱼ` for `i ∈ {1,2}, j ∈ {3,4}`, `σ = (−1,1,−1,1)` (W07 §3), `p = 2`.
  `C := {x₂ = 0}` (class `h₂`, `c = 1`), `J = I_C`, `π = id`, `E = C`: `π_*E² = C² = h₂² = 0`. But `W := {x₂ = x₄ = 0} ⊂ C`
  has `q([W]) = σ₂σ₄ = 1 ≠ 0`. Visible prime on the centre, blind push (check 6). Next definition: a centre whose
  Segre cycle `s_{p−c}(N) ∩ [C]` actually meets the visible primes (W13 §5: non-ample or singular carriers).
* **F2 "`p ≥ c` ⟹ `π_* E^p ≠ 0`".** FALSE. `C` with trivial normal bundle (`X = S × P²`, `C = S × {pt}`, `n = dim S + 2`,
  `c = 2`): `s_j(N) = 0` for `j ≥ 1`, so `π_*E^p = 0` for every `p ≥ 3`. Factor centres transport to zero.
* **F3 "`transport` needs `pushforward_cycleClass` or Hodge data on `B`".** FALSE (§3): the read is `read_of_pushed_cycle` at `Z`.
* **F4 "the `toNat` bridge lands the push in `codimensionCycles V.X 0`".** FALSE: `(⊤ : ℕ∞).toNat = 0`
  (`ENat.toNat_eq_iff` needs `n ≠ 0`), so a point of infinite coheight passes at `p = 0`. Harmless: `hp : 0 < p` is used once.

## 7. Candidate Lean statements for the integrator (GLM-PROPOSED, unchecked; no Lean file written)

`transport` (§1) is T1; `ExceptionalTransportAcquisition` (§1) is the OPEN target, never an axiom. Proof routes:

```lean
namespace W15
open GSTGeometricRealizationStage2D GSTNativeCodimensionCyclePresentation GSTClassicalHodgeShiftedCyclePushforward

/-- T2. Support lemma (§4). `transport f p hp γ |>.1` is `AlgebraicCycle.map f _ _ γ.1` by `rfl`. -/
theorem transport_support_subset {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (p : ℕ) (hp : 0 < p)
    (γ : codimensionCycles X p) {t : Set Y} (hγ : ∀ x ∈ γ.1.support, f x ∈ t) :
    (transport f p hp γ).support ⊆ t := by
  exact Function.locallyFinsupp.support_map_subset_of_forall_mem f.isSpectralMap
    (fun x => (AlgebraicCycle.mapCoeff f _ _ x : ℚ)) γ.1 (s := γ.1.support) (t := t) subset_rfl
    (fun x hx _ => hγ x hx)

/-- T3. The presentation of the transported cycle is supported on the centre.  Route: `Finsupp.ofSupportFinite`
has support `{W | Z.1 W.1 ≠ 0} ⊆ Z.1.support` (injectivity of `Subtype.val`), then T2. -/
theorem transport_presentation_support {V : SmoothProjectiveComplexScheme} (p : ℕ) (hp : 0 < p) {B : Scheme.{u}}
    (π : B ⟶ V.X) [QuasiCompact π] (γ : codimensionCycles B p) {t : Set V.X} (hγ : ∀ x ∈ γ.1.support, π x ∈ t)
    {W : CodimensionPoint V.X p} (hW : W ∈ (presentationOfNativeCycle V.X p (transport π p hp γ)).support) :
    W.1 ∈ t

/-- T4. Corollary of §5 (one direction).  Route: W07 §7 `read_of_pushed_cycle` with `Z := transport π p hp γ`
gives `q (cl Z) = Σ_W φ(W) * q (cl [W])`; a nonzero finite sum has a nonzero term; T3 puts that `W` in `t`. -/
theorem read_of_transport {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ) (hp : 0 < p)
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) {B : Scheme.{u}} (π : B ⟶ V.X)
    [QuasiCompact π] (γ : codimensionCycles B p) {t : Set V.X} (hγ : ∀ x ∈ γ.1.support, π x ∈ t)
    (hseen : q (H.cycleClass p (transport π p hp γ)) ≠ 0) :
    ∃ W : CodimensionPoint V.X p, W.1 ∈ t ∧ q (H.cycleClass p (codimensionPointCycle V.X p W)) ≠ 0

/-- T5. NEW hypothesis (§3), the owner's `GeometricPushforwardNaturality` for `π : B.X ⟶ V.X`. Supplied, never an axiom. -/
structure pushforward_cycleClass (V B : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (HB : HodgeBigradedBettiData B) (π : B.X ⟶ V.X) [QuasiCompact π] (p : ℕ) (hp : 0 < p) where
  cohomologyPushforward : RationalSingularCohomology HB.analytification (2 * p) →ₗ[ℚ]
    RationalSingularCohomology H.analytification (2 * p)
  naturality : ∀ γ : codimensionCycles B.X p,
    H.cycleClass p (transport π p hp γ) = cohomologyPushforward (HB.cycleClass p γ)

/-- T6. Read of the transported cycle in the `a_* b^*` form (needs T5; the bare read does not). -/
theorem read_transport_cohomological {V B : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    {HB : HodgeBigradedBettiData B} {π : B.X ⟶ V.X} [QuasiCompact π] {p : ℕ} (hp : 0 < p)
    (N : pushforward_cycleClass V B H HB π p hp)
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) (γ : codimensionCycles B.X p) :
    q (H.cycleClass p (transport π p hp γ)) = (q.comp N.cohomologyPushforward) (HB.cycleClass p γ) := by
  rw [N.naturality γ]; rfl
end W15
```
Integrator obligations: T1 by `shiftedPushforward_support` (:128-134) and `ENat.toNat_eq_iff` (Data/ENat/Basic.lean:305);
T2 by `support_map_subset_of_forall_mem` (Pushforward.lean:70-74) after unfolding `shiftedPushforward`,
`shiftedPushforwardRaw`, `AlgebraicCycle.map`; T3 needs the one-line `Finsupp.ofSupportFinite` support lemma; T4 is W07
§7 `read_of_pushed_cycle` + T3; `transport_apply` (§1) is `Function.locallyFinsupp.map_apply` (:66-68) after unfolding
`mapCoeff`/`relativeCodimensionWeight` at `d = 0`. SUPPLIED input (OPEN at the pin): `B : SmoothProjectiveComplexScheme`,
`π : B.X ⟶ V.X`, `hcπ : QuasiCompact π`, `γ : codimensionCycles B.X p`, `hγ : ∀ x ∈ γ.1.support, π x ∈ C`; `HB` with
T5 only for the `a_* b^*` comparison. Not in the pinned Mathlib (searched): `BlowingUp`, `Blowup`, `AffineBlowup`,
`AlgebraicCycle.pushforward`, `IsWeilDivisor` for `AlgebraicCycle`, any `Proj` of `reesAlgebra`.
