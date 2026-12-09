# RECEIPT — Lane 6-b-ii (GST Weight-Zero Vandermonde Discharge glue)

**Deliverable:** `/home/z/my-project/campaign/wave6/lane-6b/GSTWeightZeroVandermondeDischarge.lean` (273 lines).
Reading budget honored: file 1 (`GSTWeightZeroUniversalDischarge.lean`, read fully, 128 lines) + file 2
(`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean`, grep-then-read lines 35–164 only), plus
targeted single-name confirmation greps (no third file read; the old 34 KB draft that previously sat at the
deliverable path was overwritten per the lane spec — it carried the algebra inline, which is now lane 6-b-i's module).
No repo files touched, no push/register. Local Lean toolchain is absent in this sandbox (CI only, as stated).

## (i) Answers to the pinned questions

**How is `hodgeOrbit` defined?** `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:92–96`:

```
noncomputable def hodgeOrbit (C : RealizedCorrespondenceKrylovCertificate V H p) :
    Nat → ClassicalHodgeFiber V H p
  | 0 => C.seed
  | n + 1 => C.hodgeOperator (C.hodgeOrbit n)
```

It IS the Krylov power form at the subtype level: `C.seed` is `⟨H.cycleClass p C.seedCycle, C.seed_hodge⟩`
(file 2:78–81) and `C.hodgeOperator alpha = ⟨(realizedWordPair C.word).cohomologyOperator alpha.1, _⟩`
(file 2:68–75). So `hodgeOrbit k` is literally the k-th power-orbit iterate of the seed's class under the
word operator — no summation over words. Definitional reduction of both the zero case and the successor
case is repo-green: file 2:104–110 proves `nativeOrbit_cycleClass` with `| zero => rfl` and a `change`
that reduces `(C.hodgeOrbit (n+1)).1` to `(realizedWordPair C.word).cohomologyOperator (C.hodgeOrbit n).1`
definitionally. `IsKrylovCyclic` (file 2:123–125) is the span in the SUBTYPE:
`Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤` where the span's ambient module is
`ClassicalHodgeFiber V H p = ↥(rationalHodgeSubspace (H.hodgeBigrading p))`
(abbrev, `GSTClassicalHodgeFiberedCosmology.lean:44–48`).

**How does file 1 prove subtype-level cyclicity?** It does NOT use a span induction; the monogenic route
(file 1:98–107) is: `refine ⟨cert, ?_⟩`, `show span(range hodgeOrbit) = ⊤`, `apply top_unique`,
`intro x _`, then the *generator hypothesis* decomposes `x = q • cert.seed` and
`Submodule.smul_mem _ q (Submodule.subset_span ⟨0, rfl⟩)` finishes. Since I have no monogenic
generator, my transport is the honest generalization of that pattern: `top_unique` + `intro x _`, ambient
Vandermonde span `⊤` puts `x.1` in the ambient span, then a `Submodule.span_induction` on the power orbit
exhibits a fiber witness `z` with `z.1 = x.1`, and `Subtype.ext` finishes. The exact `span_induction`
call form was verified repo-green in `GSTQuadricHodgeData.lean:437–455` (motive passed as
`(p := fun y _ => ...)`, four `?_` bullets with intro-arity mem 2 / zero 0 / add 6 / smul 4) — this pins
the v4.33-rc2 signature whose motive is indexed by the element AND its span-membership proof.
`Submodule.span_le.mpr`, `rintro x ⟨n, rfl⟩`, `Module.End.mul_apply`, `pow_succ`, `pow_succ'`,
`one_smul`, `add_zero`, `Subtype.ext`, `Submodule.mem_top`, `Submodule.subset_span ⟨k, rfl⟩`,
`top_unique` were also confirmed green by direct repo greps.

**What is the exact one-letter word construction?**
`RealizedCorrespondenceWord V H p := List (WeightedRealizedCorrespondence V H p)` where
`WeightedRealizedCorrespondence V H p := ℚ × RealizedFiniteClosedCorrespondence V H p`
(abbrevs, `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:197–208`). The one-letter word is
the list literal `[(1, R)]`, mirroring file 1's `word := []`-with-type-ascription style. The word pair
fold is ADDITIVE (`...RealizedClosedCorrespondenceAlgebra.lean:256–262`):
`realizedWordPair [] = .zero` and `realizedWordPair ((q,R) :: W) = .add (.smul q R.operatorPair) (realizedWordPair W)`,
so for `[(1, R)]`: `(1 • R.operatorPair + zero).cohomologyOperator = R.cohomologyOperator` — via the
structure-instance defs of `add`/`smul`/`zero` (lines 213–239, all `where`-instances, projections
definitionally transparent) and the `rfl`-proven @[simp] `operatorPair_cohomology`
(`R.operatorPair.cohomologyOperator = R.cohomologyOperator`, lines 93–97). This is
`oneLetter_word_cohomologyOperator` in the deliverable (proved by one `rfl` + `one_smul, add_zero`).
Note the letter type is a bare `RealizedFiniteClosedCorrespondence` (Hodge compatibility is a separate
Prop, `HodgeCompatible`, line 120–124, exactly the shape of the certificate's `word_hodge` field), so the
word element is `(1, R)`, not `⟨1, R, hR⟩`.

## (ii) Exact theorem signatures delivered

```
theorem oneLetter_word_cohomologyOperator
    (R : RealizedFiniteClosedCorrespondence V H 0) :
    (realizedWordPair ([(1, R)] : RealizedCorrespondenceWord V H 0)).cohomologyOperator
      = R.cohomologyOperator

noncomputable def oneLetterVandermondeCertificate
    (R : RealizedFiniteClosedCorrespondence V H 0) (hR : R.HodgeCompatible)
    (Z : codimensionCycles V.X 0)
    (hZ : H.cycleClass 0 Z ∈ rationalHodgeSubspace (H.hodgeBigrading 0)) :
    RealizedCorrespondenceKrylovCertificate V H 0          -- word := [(1, R)], seedCycle := Z

theorem oneLetter_hodgeOrbit_eq_krylov
    (R : RealizedFiniteClosedCorrespondence V H 0) (hR : R.HodgeCompatible)
    (Z : codimensionCycles V.X 0)
    (hZ : H.cycleClass 0 Z ∈ rationalHodgeSubspace (H.hodgeBigrading 0)) (k : ℕ) :
    ((oneLetterVandermondeCertificate R hR Z hZ).hodgeOrbit k).1 =
    ((realizedWordPair ([(1, R)] : RealizedCorrespondenceWord V H 0)).cohomologyOperator ^ k)
      (H.cycleClass 0 Z)

theorem exists_cyclic_certificate_of_vandermonde_weight_zero
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    {ι : Type} [Fintype ι]
    (B : Module.Basis ι ℚ (RationalSingularCohomology H.analytification 0))
    (R : RealizedFiniteClosedCorrespondence V H 0) (hR : R.HodgeCompatible)
    (lam : ι → ℚ) (hdist : ∀ i j : ι, lam i = lam j → i = j)
    (hdiag : ∀ i : ι, R.cohomologyOperator (B i) = lam i • B i)
    (Z : codimensionCycles V.X 0)
    (hZ : H.cycleClass 0 Z ∈ rationalHodgeSubspace (H.hodgeBigrading 0))
    (hseed : ∀ i : ι, (B.repr (H.cycleClass 0 Z)) i ≠ 0) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H 0, C.IsKrylovCyclic

def HasVandermondeWeightZeroChart (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) : Prop :=   -- the full named-configuration bundle
  ∃ ι : Type, ∃ hι : Fintype ι, ∃ B : Module.Basis ι ℚ (RationalSingularCohomology H.analytification 0),
    ∃ R : RealizedFiniteClosedCorrespondence V H 0, ∃ lam : ι → ℚ, (hdist ∧ hR ∧ hdiag ∧ ∃ Z, hZ ∧ hseed)

theorem weight_zero_vandermonde_family_slice
    (data : ∀ V : SmoothProjectiveComplexScheme, HodgeBigradedBettiData V)
    (h : ∀ V : SmoothProjectiveComplexScheme, HasVandermondeWeightZeroChart V (data V)) :
    ∀ V : SmoothProjectiveComplexScheme,
      ∃ C : RealizedCorrespondenceKrylovCertificate V (data V) 0, C.IsKrylovCyclic
```

**Deviation note (honest):** the task sketch phrased `hdiag` as `(R.hodgeOperator hR) (B i) = …`, but
`R.hodgeOperator hR` is a `Module.End ℚ (ClassicalHodgeFiber V H 0)` — a SUBTYPE operator — which cannot
be applied to the ambient `B i`. The pinned Vandermonde interface demands an ambient `O : W →ₗ[ℚ] W`,
so `hdiag` is stated with the letter's ambient operator `R.cohomologyOperator` (the structure field,
`…RealizedClosedCorrespondenceAlgebra.lean:72–74`; `R.hodgeOperator hR` is its subtype restriction,
lines 128–132). Likewise the family type is spelled `∀ V, HodgeBigradedBettiData V` — exactly the shape of
`GSTHodgeProofSpine.HodgeDataFamily` (atlas line 9251) — to avoid importing `GSTHodgeProofSpine`
outside the sanctioned import list; the receipt records the equivalence for the merge wave.

## (iii) Import list (file 1's proven list + the sibling; opens copied verbatim from file 1)

```
import GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
import GSTClassicalHodgeCodimensionZeroFundamentalCycle
import GSTFinitePointHodgeData
import GSTVandermondeKrylov
```
Opens: `AlgebraicGeometry`, `GSTProjectiveOverC`, `GSTGeometricRealizationStage2D`,
`GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G`, `GSTClassicalHodgeFiberedCosmology`,
`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra`,
`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale`,
`GSTClassicalHodgeCodimensionZeroFundamentalCycle`, `GSTFinitePointHodgeData`.
Options: `maxHeartbeats 100000000`, `maxRecDepth 1000000`. `noncomputable section`.
No forbidden/legacy imports; zero `sorry`/`admit`/`native_decide`/new axioms; 4 `#print axioms` lines.

## (iv) Uncertain Mathlib names + fallbacks

Every non-trivial name was repo-green-confirmed against this exact Mathlib (v4.33.0-rc2) except:

| Name used | Evidence | Fallback if red |
|---|---|---|
| `Module.End.mul_apply` (bridge succ) | green: `GSTClassicalHodgeCyclicSpectralGeneration.lean:64,82` | `LinearMap.mul_apply`; or replace the step with bare `rfl` (Mul on End = `LinearMap.comp` unfolds definitionally) |
| `pow_succ` (bridge succ) | green: same file line 83 (`simp only [smul_smul, pow_succ]`) | `pow_succ'` + re-orient with `Module.End.mul_apply` (green pattern at line 82) |
| bridge zero case = `rfl` | theory: `npow 0 = 1` iota + End-one = `LinearMap.id` instance unfold; LHS chain green via file 2:105 | `rw [pow_zero]; exact Module.End.one_apply _`; then `LinearMap.one_apply`; then `simp` |
| `oneLetter_word_cohomologyOperator`'s `rfl` | all pieces are structure-instance projections (`add`/`smul`/`zero` defs lines 213–239) + `operatorPair_cohomology` is `rfl`-proved | split into two `have`s (`= 1 • R.operatorPair.cohomologyOperator + 0 := rfl` then `rw [operatorPair_cohomology]`); or `simp [realizedWordPair]` |
| `Set.mem_range.1` | standard; same destructuring is green as `rintro _ ⟨k, rfl⟩` | `Set.mem_range.mp` or `rintro ⟨k, hk⟩`-style |
| `Submodule.mem_map_of_mem` / `mem_map_iff` | NOT used — avoided by design (span_induction route) | — |
| `Module.Basis`, `B.repr` | taken verbatim from the pinned interface | none (sibling's own compiles prove them) |
| `AddCommGroup (RationalSingularCohomology H.analytification 0)` instance | required by the pinned `{W} [AddCommGroup W] [Module ℚ W]` binders; the cone uses these modules over ℚ pervasively | if missing, an instance must be exported from the cone — merge-wave issue, not fixable here |

## (v) Residual CI risks (specific)

1. **Sibling dependency (hard):** `import GSTVandermondeKrylov` and the exact pinned signature
   `krylov_span_eq_top_of_basis_diagonal` must land from lane 6-b-i; no such file exists anywhere in the
   workspace at the time of this lane's write. Any signature drift (e.g. `W : Type u` vs `Type`, instance
   binder order, or the span's `fun k : ℕ` shape) breaks the single call in §4.
2. **Two definitionally-loaded `rfl`s:** the bridge zero case (pow-zero → End-one → id; ~92%) and the
   one-letter word fold `rfl` (~93%). Both have mechanical two-line fallbacks listed in (iv); if CI reds
   there, the repair is local to those two proofs and does not touch any statement.
3. **`show`-defeq steps in the bridge successor and in the add/smul transport cases** rely on
   instance-transparent unfolding of `↥S`-add/smul and of `hodgeOperator`-application. Both chains have
   direct repo-green precedent (file 2:107–109 `change`, file 2's `hodgeOperator` `map_add'` proved by
   `ext; simp`), so risk is low; fallback for the add/smul middles is
   `simp only [Submodule.coe_add, Submodule.coe_smul, hp.2.1, hq.2.1]`-style.
4. **`(2 * 0)` vs `0` flavor bridges:** `R.cohomologyOperator` and `H.cycleClass 0 Z` live at degree
   `(2 * 0)` while `B` is stated at `0`; every bridge is a `whnf (2 * 0) → 0` defeq check, which holds
   definitionally, and all such checks appear in `rw`/`exact` positions that use default-transparency
   defeq (no instance search over `2 * 0`). Low risk; if the elaborator balks anywhere, restating `B` at
   `RationalSingularCohomology H.analytification (2 * 0)` is the one-line repair.
5. **`subst hzx` direction:** `hzx : z = x` with both locals — either elimination direction leaves
   `exact hzmem` valid; if `subst` refuses (dependent-context corner), replace by
   `rw [← hzx] at hzmem ⊢`-style.
6. **Axiom expectation:** in CI (real sibling), the two theorems are expected to print
   `[propext, Classical.choice, Quot.sound]`. The `#print axioms` lines for the two support lemmas are
   included so the merge wave can audit the glue independently of the sibling's internals.
