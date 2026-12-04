# SWEEP-M2 — HamSandwich non-AlgebraicTopology sector (comprehension record)

- **Task:** SWEEP-M2, HC-PROOF campaign. READ-ONLY sweep of `/home/z/hc-repo/HamSandwich/` **excluding** the subdirectory `HamSandwich/SphereOddDegree/AlgebraicTopology` (another agent's sector).
- **Provenance context (from `VENDOR_NOTES.md`, `LICENSE.HamSandwich`):** the tree is vendored from upstream `github.com/akopjan/HamSandwich` @ `76202db` (Apache-2.0), forward-ported from Lean/Mathlib v4.28.0 to this repo's pin (Lean v4.33.0-rc2, Mathlib `51e6992e`). Port edits: one lemma rename (`Finset.sum_eq_sum_sdiff_singleton_add` in `BarycentricSubdivisionDiameter.lean`) + two NEW campaign files (`H2SphereAudit.lean`, `H2SphereQ.lean`, the latter described as "not upstream", wave 13 / 13-E1). All other files byte-identical to upstream.

## File inventory (and count discrepancy)

Glob of `HamSandwich/**/*.lean` returns **70 files**: 2 in the root, 9 directly in `SphereOddDegree/`, and 59 under `SphereOddDegree/AlgebraicTopology/` (53 direct + 6 in `AlgebraicTopology/Backports/`). My sector per the exclusion rule is therefore **11 files**, not the "17–19" expected by the task — the expected count matches only if the 6 `Backports/*.lean` files (which live *inside* AlgebraicTopology) were included (11+6=17). Flagging the discrepancy; I read exactly the 11 in-scope files:

```
HamSandwich/H2SphereAudit.lean                                  (18 ln)
HamSandwich/H2SphereQ.lean                                      (260 ln)
HamSandwich/SphereOddDegree/Basic.lean                          (32 ln)
HamSandwich/SphereOddDegree/Antipodal.lean                     (165 ln)
HamSandwich/SphereOddDegree/TopCatBridge.lean                  (178 ln)
HamSandwich/SphereOddDegree/RealProjectiveSpace.lean           (556 ln)
HamSandwich/SphereOddDegree/RPnLowDimensional.lean             (72 ln)
HamSandwich/SphereOddDegree/SphereTopHomology.lean             (198 ln)
HamSandwich/SphereOddDegree/SphereTopHomologyReduction.lean   (223 ln)
HamSandwich/SphereOddDegree/ReducedToUnreducedSphereTopHomology.lean (139 ln)
HamSandwich/SphereOddDegree/BallBoundaryLES.lean               (148 ln)
```

All are namespace `SphereOddDegree` (H2SphereQ additionally opens `GSTSphereUnionComponents`, `GSTSingularCohomologyMaps`, `SphereOddDegree.AffineBarycentricSubdivision`), `noncomputable section` throughout, Type-0 discipline (`TopCat.{0}`, `ModuleCat.{0}`).

---

# SECTION 1 — PER-FILE DIGEST

## 1. `SphereOddDegree/Basic.lean` (32 ln)
**Imports:** `Mathlib.Analysis.Normed.Group.BallSphere`, `Mathlib.Analysis.InnerProductSpace.PiL2`.
**Role:** root of the whole tree; fixes the concrete sphere model and the definition of odd map.

- `abbrev Sphere (n : ℕ) : Type := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ))` — Sⁿ as the unit sphere in `EuclideanSpace ℝ (Fin (n+1))`.
- `def IsOddMap {n : ℕ} (f : C(Sphere n, Sphere n)) : Prop := ∀ x : Sphere n, f (-x) = - f x` — odd = antipodal-equivariant.
- `theorem isOddMap_iff {n} {f : C(Sphere n, Sphere n)} : IsOddMap f ↔ ∀ x : Sphere n, f (-x) = - f x` (by `rfl`; restatement for `rw`/`simp`).

## 2. `SphereOddDegree/Antipodal.lean` (165 ln)
**Imports:** `Basic`, `Mathlib.Analysis.Normed.Module.Ball.Action`.
**Role:** point-set antipodal API; bundles the antipodal involution and proves odd-map closure properties.

- `def antipodal (n : ℕ) : C(Sphere n, Sphere n)` (toFun `fun x => -x`, continuity `continuous_neg`); `@[simp] antipodal_apply`.
- `theorem antipodal_ne_self {n} (x : Sphere n) : -x ≠ x` and `.symm` packaged as `ne_neg_self (x) : x ≠ -x` (fixed-point-freeness; consumed by fiber-cardinality lemmas).
- `theorem antipodal_involutive (n) : Function.Involutive (antipodal n)`; `@[simp] antipodal_comp_antipodal (n) : (antipodal n).comp (antipodal n) = ContinuousMap.id (Sphere n)`.
- `def antipodalHomeomorph (n : ℕ) : Sphere n ≃ₜ Sphere n` (both directions `antipodal n`); `@[simp] antipodalHomeomorph_apply`, `antipodalHomeomorph_symm`; `antipodal_bijective`, `antipodal_injective`, `antipodal_surjective`, `antipodal_isHomeomorph`.
- `theorem isOddMap_id (n)`, `theorem isOddMap_antipodal (n)`; `theorem IsOddMap.apply_neg (hf) (x) : f (-x) = - f x`.
- `theorem IsOddMap.comp {n} {f g : C(Sphere n, Sphere n)} (hg : IsOddMap g) (hf : IsOddMap f) : IsOddMap (g.comp f)` — composition of odd maps is odd.
- `theorem isOddMap_iff_comp_antipodal {f} : IsOddMap f ↔ f.comp (antipodal n) = (antipodal n).comp f`; pointwise variants `IsOddMap.map_antipodal`, `IsOddMap.comp_antipodal_eq`.

## 3. `SphereOddDegree/TopCatBridge.lean` (178 ln)
**Imports:** `Basic`, `Mathlib.Topology.Category.TopCat.Sphere`.
**Role:** the model bridge (upstream's "Option B" of `PR_02_TopCat_Sphere_Alignment.md`): keep raw `Sphere n` for negation/quotients, transport to `TopCat.sphere n` wherever the categorical homology API needs it. `TopCat.sphere n` = `TopCat.diskBoundary (n+1)` with carrier `ULift (Sphere n)`; only a universe wrapper apart.

- `theorem topCatSphere_carrier_eq (n : ℕ) : (TopCat.sphere.{u} n : Type u) = ULift.{u, 0} (Sphere n)` — **by `rfl`** (definitional equality of carriers).
- `noncomputable def topCatSphereHomeomorph (n) : (TopCat.sphere.{u} n : Type u) ≃ₜ Sphere n := Homeomorph.ulift`.
- `noncomputable def topCatSphereIso (n) : TopCat.sphere.{0} n ≅ TopCat.of (Sphere n) := TopCat.isoOfHomeo (topCatSphereHomeomorph n)`.
- simp/`rfl` coercions: `topCatSphereHomeomorph_apply` (= `ULift.down`), `topCatSphereHomeomorph_symm_apply` (= `ULift.up`), `topCatSphereIso_hom_apply`, `topCatSphereIso_inv_apply`; `topCatSphereIso_hom_eq`, `topCatSphereIso_inv_eq` (iso = `TopCat.ofHom` of the homeo).
- `noncomputable def toTopCatSphereMap {n m : ℕ} (f : C(Sphere n, Sphere m)) : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} m := (topCatSphereIso n).hom ≫ TopCat.ofHom f ≫ (topCatSphereIso m).inv` — functorial transport of (possibly dimension-changing) sphere maps.
  - `@[simp] toTopCatSphereMap_apply : (toTopCatSphereMap f) x = ULift.up (f x.down)`; `@[simp] toTopCatSphereMap_id`; `toTopCatSphereMap_comp {n m k} (f) (g) : toTopCatSphereMap (g.comp f) = toTopCatSphereMap f ≫ toTopCatSphereMap g`; `topCatSphereHomeomorph_toTopCatSphereMap` (conjugation/naturality).
**Consumers:** `AlgebraicTopology/Degree.lean` and `AlgebraicTopology/SphereHomologyQ.lean` import this file.

## 4. `SphereOddDegree/RealProjectiveSpace.lean` (556 ln)
**Imports:** `Antipodal`.
**Role:** RPⁿ as the antipodal quotient; the descent machinery for odd maps; the two-sheeted fiber API — the entire point-set layer for the (upstream) odd-degree program.

- `def AntipodalRel {n} (x y : Sphere n) : Prop := x = y ∨ x = -y`; `instance AntipodalSetoid (n) : Setoid (Sphere n)` (equivalence proved); `abbrev RP (n : ℕ) : Type := Quotient (AntipodalSetoid n)`.
- `def proj (n : ℕ) : C(Sphere n, RP n)` (Quotient.mk'); `@[simp] proj_apply`; `proj_isQuotientMap`; `proj_neg (x) : proj n (-x) = proj n x` (+ `proj_eq_proj_neg`).
- Deck transformations (elementary): `@[simp] proj_antipodal (x) : proj n (antipodal n x) = proj n x`; `proj_comp_antipodal (n) : (proj n).comp (antipodal n) = proj n`; `proj_comp_id (n)`.
- Quotient boilerplate packaged: `@[elab_as_elim] RP.ind`, `RP.ind₂`, `RP.exists_rep (q) : ∃ x, proj n x = q`, `RP.funext`, `@[ext] RP.homext {β} [TopologicalSpace β] {f g : C(RP n, β)} (h : ∀ x, f (proj n x) = g (proj n x)) : f = g`; `proj_surjective`.
- `proj_eq_of_antipodalRel`, `antipodalRel_map_of_isOdd (hf : IsOddMap f) (hxy : AntipodalRel x y) : AntipodalRel (f x) (f y)`.
- **Descent:** `def inducedOnRP {n} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f) : C(RP n, RP n)` (Quotient.lift of `proj n ∘ f`).
  - `inducedOnRP_comm (f) (hf) : ∀ x, inducedOnRP f hf (proj n x) = proj n (f x)`; `@[simp] inducedOnRP_proj`; `inducedOnRP_comp_proj : (inducedOnRP f hf).comp (proj n) = (proj n).comp f`;
  - uniqueness: `inducedOnRP_unique (hg : ∀ x, g (proj n x) = proj n (f x)) : g = inducedOnRP f hf`; `inducedOnRP_unique_comp (hg : g.comp (proj n) = (proj n).comp f) : g = inducedOnRP f hf`;
  - functoriality: `inducedOnRP_id (n)`, `inducedOnRP_comp (hf) (hg) : (inducedOnRP g hg).comp (inducedOnRP f hf) = inducedOnRP (g.comp f) (hg.comp hf)`, `inducedOnRP_congr`, `inducedOnRP_antipodal (n) : inducedOnRP (antipodal n) _ = ContinuousMap.id (RP n)` (antipodal descends to identity), `inducedOnRP_surjective (hf) (hsurj : Function.Surjective f) : Function.Surjective (inducedOnRP f hf)`.
- **Fiber API:** `proj_eq_iff {x y} : proj n y = proj n x ↔ y = x ∨ y = -x`; `proj_eq_iff_antipodalRel`; `eq_or_eq_neg_of_proj_eq`; `@[simp] mem_proj_fiber`; `proj_fiber (x) : proj n ⁻¹' {proj n x} = {x, -x}`; `proj_fiber_ncard : (proj n ⁻¹' {proj n x}).ncard = 2`; `proj_fiber_encard` (=2); `proj_two_sheeted : x ≠ -x ∧ proj n ⁻¹' {proj n x} = {x, -x}`; `proj_fiber_eq_deck_orbit`; over arbitrary `q : RP n`: `proj_fiber_eq`, `proj_fiber_ncard_eq_two (q)`, `proj_fiber_encard_eq_two`, `proj_fiber_nat_card_eq_two`, `proj_fiber_finite`; `proj_preimage_singleton_eq_iff {q₁ q₂} : proj n ⁻¹' {q₁} = proj n ⁻¹' {q₂} ↔ q₁ = q₂`.
- **Fiberwise action of the descended map:** `inducedOnRP_mapsTo_fiber (f) (hf) (q) : Set.MapsTo f (proj n ⁻¹' {q}) (proj n ⁻¹' {inducedOnRP f hf q})`; `inducedOnRP_image_fiber (x) : f '' (proj n ⁻¹' {proj n x}) = proj n ⁻¹' {inducedOnRP f hf (proj n x)}`; `inducedOnRP_injOn_fiber (x) : Set.InjOn f (proj n ⁻¹' {proj n x})`; `inducedOnRP_bijOn_fiber (q) : Set.BijOn f (proj n ⁻¹' {q}) (proj n ⁻¹' {inducedOnRP f hf q})` — `f` restricts to bijections between the 2-element fibers (pullback-of-covers input).

## 5. `SphereOddDegree/RPnLowDimensional.lean` (72 ln)
**Imports:** `RealProjectiveSpace`, `AlgebraicTopology.HomotopyToChainHomotopy`; opens `CategoryTheory AlgebraicTopology`.
**Role:** the RP⁰ base case for the (upstream) `H^*(RPⁿ; F₂)` program; honest low-dimensional homology computation.

- `theorem sphere_zero_eq_or_neg (x y : Sphere 0) : x = y ∨ x = -y` — Sphere 0 is the two-point set `{±e}`.
- `instance : Subsingleton (RP 0)`; `instance : Nonempty (RP 0)`.
- `theorem rp0_singularHomologyℤ_isZero (n : ℕ) (hn : n ≠ 0) : Limits.IsZero ((singularHomologyℤ n).obj (TopCat.of (RP 0)))` — Hₙ(RP⁰;ℤ) = 0 for n ≠ 0, via Mathlib's `isZero_singularHomologyFunctor_of_totallyDisconnectedSpace`.
- **Scope note (recorded blocker):** the mod-2 *cohomology* base case `H^k(RP⁰;F₂)` is *not* done (needs dualizing the totally-disconnected complex; "recorded next concrete theorem") — no fake cohomology is introduced.

## 6. `SphereOddDegree/SphereTopHomology.lean` (198 ln)
**Imports:** `AlgebraicTopology.Degree`, `RPnLowDimensional`.
**Role:** the top-homology abbreviations, the model bridge on homology, the honest S⁰ case, the *type* `SphereTopHomologyIso` of the missing input, and the parameterised (conditional) degree API `SphereOrientation`.

- `noncomputable abbrev sphereHomologyℤ (k n : ℕ) : ModuleCat.{0} ℤ := (singularHomologyℤ k).obj (TopCat.sphere.{0} n)`; `abbrev sphereTopHomologyℤ (n) := sphereHomologyℤ n n` (Hₙ(Sⁿ;ℤ)).
- `noncomputable def sphereModelHomologyIso (k n) : sphereHomologyℤ k n ≅ (singularHomologyℤ k).obj (TopCat.of (Sphere n))` — homology transport across `topCatSphereIso`.
- S⁰: `instance instFiniteSphereZero : Finite (Sphere 0)`; `instance instTotallyDisconnectedTopCatSphereZero : TotallyDisconnectedSpace (TopCat.sphere.{0} 0)`; `theorem sphere0_singularHomologyℤ_isZero (k) (hk : k ≠ 0) : IsZero (sphereHomologyℤ k 0)` (H₀(S⁰)≅ℤ² is *not* asserted; degree theory only for n ≥ 1).
- `abbrev SphereTopHomologyIso (n : ℕ) : Type := sphereTopHomologyℤ n ≅ ModuleCat.of ℤ ℤ` — the type of identifications Hₙ(Sⁿ;ℤ) ≅ ℤ; transports `sphereTopHomologyIso_of_modelIso` / `modelIso_of_sphereTopHomologyIso`.
- `structure SphereOrientation where iso : ∀ n, SphereTopHomologyIso n` — bundles the (then-missing) input.
  - `def SphereOrientation.degree (o) {n} (f : C(Sphere n, Sphere n)) : ℤ := degreeOfIso (o.iso n) f`; `@[simp] degree_id (n) : o.degree (id) = 1`; `degree_comp (f g) : o.degree (g.comp f) = o.degree g * o.degree f`; `degree_well_defined (o') (f) : o.degree f = o'.degree f`; `degree_eq_of_homotopic (prism : SingularPrismOperator) (h : ContinuousMap.Homotopic f g) : o.degree f = o.degree g` (conditional on the prism operator).

## 7. `SphereOddDegree/SphereTopHomologyReduction.lean` (223 ln)
**Imports:** `SphereTopHomology`, `Mathlib.Algebra.Category.ModuleCat.Products`.
**Role:** reduces the whole n ≥ 1 top-homology family to a single suspension tower; proves the n = 0 case is a genuine obstruction; defines the non-vacuous `SphereOrientationPos` that the AlgebraicTopology engine finally inhabits.

- `structure SphereSuspensionTower where base : SphereTopHomologyIso 1; step : ∀ n : ℕ, 1 ≤ n → (sphereTopHomologyℤ (n + 1) ≅ sphereTopHomologyℤ n)` — base `H₁(S¹;ℤ)≅ℤ` + suspension steps `Hₙ₊₁(Sⁿ⁺¹;ℤ) ≅ Hₙ(Sⁿ;ℤ)`.
  - `def SphereSuspensionTower.isoSucc (T) (k : ℕ) : SphereTopHomologyIso (k + 1)` (`Nat.rec` induction: `T.step (j+1) ≪≫ ih`); `def SphereSuspensionTower.iso (T) : ∀ n : ℕ, 1 ≤ n → SphereTopHomologyIso n`; `@[simp] isoSucc_zero`.
- `structure SphereOrientationPos where iso : ∀ n : ℕ, 1 ≤ n → SphereTopHomologyIso n` — positive-dimensional orientation.
  - `def SphereOrientationPos.degree (o) {n} (hn : 1 ≤ n) (f) : ℤ := degreeOfIso (o.iso n hn) f`; `degree_id`, `degree_comp`, `degree_well_defined (o')`, `degree_eq_of_homotopic (prism)` — same API as `SphereOrientation` but restricted to n ≥ 1.
- `def SphereSuspensionTower.orientation (T) : SphereOrientationPos := ⟨T.iso⟩` (+ `@[simp] orientation_iso`).
- **The n = 0 obstruction, proved:** `noncomputable def sphere0_H0_iso_coprod : sphereTopHomologyℤ 0 ≅ ∐ (fun _ : TopCat.sphere.{0} 0 ↦ ModuleCat.of ℤ ℤ)`; `theorem card_topCatSphere_zero : Nat.card (TopCat.sphere.{0} 0 : Type) = 2`; `theorem finrank_sphereTopHomologyℤ_zero : Module.finrank ℤ (sphereTopHomologyℤ 0) = 2`; `theorem sphereTopHomologyIso_zero_isEmpty : IsEmpty (SphereTopHomologyIso 0)`; `theorem sphereOrientation_isEmpty : IsEmpty SphereOrientation` — `SphereOrientation` (all n) is **uninhabited** since H₀(S⁰;ℤ) ≅ ℤ², which is exactly why `SphereOrientationPos` is the correct structure.

## 8. `SphereOddDegree/ReducedToUnreducedSphereTopHomology.lean` (139 ln)
**Imports:** `SphereTopHomologyReduction`, `Mathlib.CategoryTheory.Limits.Shapes.Kernels`, `Mathlib.Algebra.Category.ModuleCat.Abelian`.
**Role:** defines reduced integral singular homology honestly (no Mathlib reduced-homology API exists at the pin) and proves the reduced/unreduced bridge in positive degree.

- `def toPUnit (X : TopCat.{0}) : X ⟶ TopCat.of (PUnit : Type)` — the augmentation map (unique map to a point).
- `def reducedSingularHomologyℤ (n : ℕ) (X : TopCat.{0}) : ModuleCat.{0} ℤ := kernel ((singularHomologyℤ n).map (toPUnit X))` — H̃ₙ(X;ℤ) := ker(Hₙ(X) → Hₙ(pt)).
- `theorem isZero_singularHomologyℤ_punit_of_pos (n) (hn : 1 ≤ n) : IsZero ((singularHomologyℤ n).obj (TopCat.of (PUnit : Type)))`.
- `def reducedToUnreducedIsoOfIsZero (n) (X) (hpt : IsZero ((singularHomologyℤ n).obj (TopCat.of PUnit))) : reducedSingularHomologyℤ n X ≅ (singularHomologyℤ n).obj X` (kernel of the zero map is everything); `def reducedToUnreducedIso (n) (hn : 1 ≤ n) (X) : reducedSingularHomologyℤ n X ≅ (singularHomologyℤ n).obj X` — **H̃ₙ(X;ℤ) ≅ Hₙ(X;ℤ) for n ≥ 1, all X**.
- Transport to the goal family: `def sphereTopHomologyIso_of_reduced {n} (hn : 1 ≤ n) (e : reducedSingularHomologyℤ n (TopCat.sphere.{0} n) ≅ ModuleCat.of ℤ ℤ) : SphereTopHomologyIso n`; `def sphereTopHomologyIsoPos_of_reducedSphereHomology (red : ∀ n, 1 ≤ n → reducedSingularHomologyℤ n (TopCat.sphere.{0} n) ≅ ℤ) : ∀ n, 1 ≤ n → SphereTopHomologyIso n`; `def sphereOrientationPos_of_reducedSphereHomology (red) : SphereOrientationPos`.
- Honest blocker recorded: the bridge is an equivalence in positive degree, not a computation — filling the reduced hypothesis needs the (absent) suspension/MV machine.

## 9. `SphereOddDegree/BallBoundaryLES.lean` (148 ln)
**Imports:** `ReducedToUnreducedSphereTopHomology`, `AlgebraicTopology.SingularHomologyHomotopyInvariance`, `Basic`, `Mathlib.Topology.Homotopy.Contractible`, `Mathlib.Analysis.Convex.Contractible`.
**Role:** the genuine (build-clean) part of the disk/boundary-pair route toward Hₙ(Sⁿ;ℤ) ≅ ℤ: homotopy-equivalence iso, contractible vanishing, the disk model. The disk vanishing is consumed downstream by `AlgebraicTopology/SubChainSubspaceBridge.lean` (imports this file).

- `noncomputable def singularHomologyℤ_isoOfHomotopyEquivSpace (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) : (singularHomologyℤ k).obj (TopCat.of X) ≅ (singularHomologyℤ k).obj (TopCat.of Y)` — built from `map_singularHomologyℤ_eq_of_homotopic_continuousMap` (the unconditional homotopy invariance from the AlgebraicTopology sector).
- `theorem isZero_singularHomologyℤ_of_contractibleSpace (k) (hk : 1 ≤ k) (X) [ContractibleSpace X] : IsZero ((singularHomologyℤ k).obj (TopCat.of X))` — Hₖ(X;ℤ)=0 for k ≥ 1, X contractible.
- `abbrev Disk (n : ℕ) : Type := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ))` (topological boundary = `Sphere n`); `instance instContractibleSpaceDisk (n) : ContractibleSpace (Disk n)` (convex + nonempty).
- `theorem isZero_singularHomologyℤ_disk (k n) (hk : 1 ≤ k) : IsZero ((singularHomologyℤ k).obj (TopCat.of (Disk n)))`.
- Recorded blocker: relative homology `Hₙ₊₁(Dⁿ⁺¹,Sⁿ;ℤ) ≅ ℤ` (excision/quotient Dⁿ⁺¹/Sⁿ ≃ Sⁿ⁺¹) is the genuine missing input of this route — same keystone as the suspension route.

## 10. `HamSandwich/H2SphereAudit.lean` (18 ln) — NEW campaign file (wave 13)
**Imports:** `HamSandwich.SphereOddDegree.AlgebraicTopology.SphereOrientationPosFromMV`.
**Role:** the wave-13 axiom-audit receipt for the vendored ℤ machine: `#print axioms SphereOddDegree.sphereTopHomologyIso_unconditional`. Expected axiom set: `propext`, `Classical.choice`, `Quot.sound`; anything else (in particular `sorryAx`) red-flags the lane. Single command, no declarations.

## 11. `HamSandwich/H2SphereQ.lean` (260 ln) — NEW campaign file (wave 13-E1, the ℚ endpoint)
**Imports:** `AlgebraicTopology.SphereSuspensionTowerFromMVQ`, corpus `GSTSphereUnionComponents`, `GSTSingularCohomologyMaps`, `Mathlib`; opens `SphereOddDegree.AffineBarycentricSubdivision` (the namespace of `singularChainComplex`). `set_option maxHeartbeats 4000000`.
**Role:** transports the n = 2 instance of the rational suspension tower onto the corpus carrier and reads off nonvanishing H₂(S²;ℚ) — **the repo's mathematical purpose of the whole vendored tree** (FENCE-Ω discharge input).

- `theorem sphere2_eq_unitSphereType : Sphere 2 = unitSphereType := rfl` (Fin (2+1) ≡ Fin 3 by kernel literal reduction).
- `theorem singularChainsOf_unitSphereType_eq : singularChainsOf (TopCat.of unitSphereType) = singularChainComplex ℚ (TopCat.of (Sphere 2)) := rfl` (both unfold to `((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj X`).
- `noncomputable def sphereTopHomologyIsoQ_two : SphereTopHomologyIsoQ 2 := sphereTopHomologyIso_unconditional_Q 2 (by norm_num)` — H₂(S²;ℚ) ≅ ℚ.
- `noncomputable def h2SphereHomologyIsoQ : (singularChainComplex ℚ (TopCat.of (Sphere 2))).homology 2 ≅ ModuleCat.of ℚ ℚ := (sphereModelHomologyIsoQ 2 2).symm ≪≫ sphereTopHomologyIso_unconditional_Q 2 _`; `noncomputable def h2SphereHomologyIsoQ_corpus : (singularChainsOf (TopCat.of unitSphereType)).homology 2 ≅ ModuleCat.of ℚ ℚ` (same iso, corpus spelling).
- `theorem nontrivial_rat_object : Nontrivial ↥(ModuleCat.of ℚ ℚ)`; `theorem nontrivial_of_iso_Q {A B : ModuleCat.{0} ℚ} (e : A ≅ B) (h : Nontrivial ↥B) : Nontrivial ↥A` (pull the witnessing pair back through `e.toLinearEquiv.symm`; Mathlib at pin has no `Nontrivial.of_equiv`).
- **MAIN ENDPOINT: `theorem nontrivial_sphereHomology_two : Nontrivial ((singularChainsOf (TopCat.of unitSphereType)).homology 2)`** — degree-2 rational singular homology of the honest 2-sphere is nonzero, in the corpus's exact spelling.
- Receipts: `#check`/`#print axioms` for all 7 endpoints (standard-three expected).
- **PORT NOTES (§5)** document the five ℤ-hardwired spots of the vendored machine and their ℚ duplication (SingularHomologyQ, SubChainSubspaceBridgeQ, SingularH0Q, SphereHomologyQ, SphereHomologyMVStepQ, SphereHomologyS1BaseMVQ, SphereSuspensionTowerFromMVQ — all NEW files, importing never modifying the vendored modules); the ℚ homotopy-invariance route via the coefficient-generic `singularChainHomotopyOfHomotopyModule ℚ`; the two `rfl` carrier seams; the not-duplicated items (ℤ degree/orientation consumer layer, the disk layer of BallBoundaryLES, the ℤ-only Sphere 0 obstruction); and residual CI risks.

---

# SECTION 2 — THE CAMPAIGN SHAPE

## What is finally proved

**The ℤ endpoint (upstream's machine, vendored + audited):**
```
SphereOddDegree.sphereTopHomologyIso_unconditional (n : ℕ) (hn : 1 ≤ n) : SphereTopHomologyIso n
```
i.e. `Hₙ(Sⁿ; ℤ) ≅ ℤ` (`sphereTopHomologyℤ n ≅ ModuleCat.of ℤ ℤ`) for every n ≥ 1, on Mathlib's own `singularChainComplexFunctor`, assembled in `AlgebraicTopology/SphereSuspensionTowerFromMV.lean` + `SphereOrientationPosFromMV.lean` (other agent's sector) as a `SphereOrientationPos` — **a structure type defined in MY sector** (`SphereTopHomologyReduction.lean`). Its axiom hygiene is audited by `H2SphereAudit.lean` (standard three only, zero `sorry`).

**The ℚ endpoint (this campaign's own addition, the reason the tree exists in this repo):**
```
SphereOddDegree.nontrivial_sphereHomology_two :
  Nontrivial ((singularChainsOf (TopCat.of unitSphereType)).homology 2)
```
i.e. H₂(S²;ℚ) ≠ 0 in the corpus carrier spelling. Per `VENDOR_NOTES.md`, this (via the corpus-side field-duality composition and the already-certified fence discharge `GSTFiniteLineFenceDischarge`) discharges **FENCE-Ω** (`∃ ω : singularCohomologyOf (TopCat.of unitSphereType) 2, ω ≠ 0`), the single hypothesis of the kernel-certified wave-9 apex package — the last subcase of the X-audit. Corpus consumers confirmed by import graph: `GSTSphereFenceFinalAssembly.lean` imports `HamSandwich.H2SphereQ`; `GSTNonzeroCohomologyOfHomology.lean` imports `AlgebraicTopology.SphereSuspensionTowerFromMVQ`.

## How the pieces fit (dependency spine, imports verified)

```
Basic.lean            Sphere n model + IsOddMap                        (no HamSandwich imports)
 ├─ Antipodal.lean     antipodal homeomorphism, odd-map algebra
 │   └─ RealProjectiveSpace.lean   RP n = S^n/(x~-x), proj, inducedOnRP descent, 2-sheeted fiber API
 │       └─ RPnLowDimensional.lean  Sphere 0 = {±e}, RP⁰ = point, Hₙ(RP⁰;ℤ)=0 (n≠0)
 │           └─ SphereTopHomology.lean  (+ AlgebraicTopology.Degree)
 │               │   sphereHomologyℤ/sphereTopHomologyℤ abbrevs, sphereModelHomologyIso,
 │               │   SphereTopHomologyIso type, SphereOrientation + conditional degree
 │               └─ SphereTopHomologyReduction.lean
 │                   │   SphereSuspensionTower (base+step ⇒ whole family), SphereOrientationPos,
 │                   │   n=0 obstruction (H₀(S⁰)≅ℤ² ⇒ SphereOrientation uninhabited)
 │                   ├─ ReducedToUnreducedSphereTopHomology.lean
 │                   │   reducedSingularHomologyℤ := ker(augmentation), H̃ₙ ≅ Hₙ (n≥1), reduced⇒ordinary
 │                   │   └─ BallBoundaryLES.lean  (+ AlgebraicTopology.SingularHomologyHomotopyInvariance)
 │                   │       homotopyEquiv ⇒ homology iso; contractible ⇒ Hₖ=0 (k≥1); Disk n, Hₖ(D)=0
 │                   │       └─ consumed by AlgebraicTopology/SubChainSubspaceBridge.lean
 │                   └─ consumed by AlgebraicTopology/SphereSuspensionTowerFromMV.lean
 │                       (builds the tower: S¹ base case + MV step) → SphereOrientationPosFromMV.lean
 │                       → sphereTopHomologyIso_unconditional → H2SphereAudit.lean  [ℤ receipt]
 └─ TopCatBridge.lean   TopCat.sphere n ≃ₜ Sphere n (rfl carrier), toTopCatSphereMap
     ├─ consumed by AlgebraicTopology/Degree.lean (degreeOfIso reads Hₙ via the bridge)
     └─ consumed by AlgebraicTopology/SphereHomologyQ.lean (ℚ duplication entry)

H2SphereQ.lean  (root)  ℚ tower n=2 → corpus carrier (2 rfl's) → nontrivial_sphereHomology_two
```

Architecturally: **my sector is the scaffolding + consumer-facing structures**; the AlgebraicTopology subtree (other agent) is the *engine* (prism/homotopy invariance, barycentric subdivision, small chains, Mayer–Vietoris, S¹ base, suspension tower) that inhabits the structures my sector defines (`SphereSuspensionTower`, `SphereOrientationPos`, `SphereTopHomologyIso`). The division of labor is explicit in the file docs: my files repeatedly state "the genuinely missing input is a term of `SphereTopHomologyIso n` for n ≥ 1 … equivalent to the suspension theorem" — and the vendored engine then supplies exactly that, unconditionally.

**Upstream context:** the vendored tree is the dependency cone of `sphereTopHomologyIso_unconditional` (65 files, ~12.2k lines per VENDOR_NOTES). The upstream project's larger goal (sphere odd-degree theorem: odd self-maps of even spheres have odd degree, hence Borsuk–Ulam / ham-sandwich) is only present as the point-set RPⁿ layer (`Basic`→`RealProjectiveSpace`→`RPnLowDimensional`) plus the conditional degree API; the F₂ cohomology ring of RPⁿ is explicitly *not* done (RPnLowDimensional scope note). In this repo the tree is used for one purpose: the nonvanishing H₂(S²;ℚ).

---

# SECTION 3 — REUSABLE TOOLS (beyond spheres)

Everything below is in namespace `SphereOddDegree`; all are general-purpose despite living in the sphere tree.

## Homotopy / homology (any space)
- `singularHomologyℤ_isoOfHomotopyEquivSpace (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) : (singularHomologyℤ k).obj (TopCat.of X) ≅ (singularHomologyℤ k).obj (TopCat.of Y)` — homotopy equivalence ⇒ homology iso (BallBoundaryLES.lean).
- `isZero_singularHomologyℤ_of_contractibleSpace (k : ℕ) (hk : 1 ≤ k) (X : Type) [TopologicalSpace X] [ContractibleSpace X] : IsZero ((singularHomologyℤ k).obj (TopCat.of X))` — contractible ⇒ vanishing positive homology (BallBoundaryLES.lean).
- `isZero_singularHomologyℤ_disk (k n : ℕ) (hk : 1 ≤ k) : IsZero ((singularHomologyℤ k).obj (TopCat.of (Disk n)))` + `instContractibleSpaceDisk (n) : ContractibleSpace (Disk n)` (convexity route, BallBoundaryLES.lean).
- `isZero_singularHomologyℤ_punit_of_pos (n : ℕ) (hn : 1 ≤ n) : IsZero ((singularHomologyℤ n).obj (TopCat.of (PUnit : Type)))` — Hₙ(pt)=0 (ReducedToUnreduced…lean).
- `reducedSingularHomologyℤ (n : ℕ) (X : TopCat.{0}) : ModuleCat.{0} ℤ := kernel ((singularHomologyℤ n).map (toPUnit X))` and the bridges `reducedToUnreducedIsoOfIsZero (n) (X) (hpt : IsZero ((singularHomologyℤ n).obj (TopCat.of PUnit))) : reducedSingularHomologyℤ n X ≅ (singularHomologyℤ n).obj X`, `reducedToUnreducedIso (n) (hn : 1 ≤ n) (X) : reducedSingularHomologyℤ n X ≅ (singularHomologyℤ n).obj X` — reduced/unreduced comparison for **any** `X : TopCat.{0}` in positive degree; the honest definition of reduced homology (kernel of the augmentation `toPUnit X : X ⟶ TopCat.of PUnit`) (ReducedToUnreduced…lean).

## Degree machinery (relative to orientation data)
- `SphereOrientation.degree (o) {n} (f : C(Sphere n, Sphere n)) : ℤ` with `@[simp] degree_id`, `degree_comp : o.degree (g.comp f) = o.degree g * o.degree f`, `degree_well_defined (o' : SphereOrientation) (f) : o.degree f = o'.degree f`, `degree_eq_of_homotopic (prism : SingularPrismOperator) (h : ContinuousMap.Homotopic f g) : o.degree f = o.degree g` (SphereTopHomology.lean); the n ≥ 1-correct `SphereOrientationPos` versions: `degree {n} (hn : 1 ≤ n) (f)`, `degree_id`, `degree_comp`, `degree_well_defined`, `degree_eq_of_homotopic (prism)` (SphereTopHomologyReduction.lean). The choice-independence (`degree_well_defined`) makes degree independent of the supplied orientation — usable by any consumer with any `SphereOrientationPos` (e.g. the MV-produced one).
- `toTopCatSphereMap {n m : ℕ} (f : C(Sphere n, Sphere m)) : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} m` — functorial (`toTopCatSphereMap_id`, `toTopCatSphereMap_comp`) transport of continuous maps into categorical morphisms (TopCatBridge.lean).

## Model bridges / universe plumbing
- `topCatSphere_carrier_eq (n) : (TopCat.sphere.{u} n : Type u) = ULift.{u,0} (Sphere n)` (rfl), `topCatSphereHomeomorph (n) : (TopCat.sphere.{u} n : Type u) ≃ₜ Sphere n`, `topCatSphereIso (n) : TopCat.sphere.{0} n ≅ TopCat.of (Sphere n)` — the raw-subtype ↔ categorical sphere bridge, reusable by anything phrased on `Metric.sphere`/`Metric.closedBall` models (TopCatBridge.lean).
- `sphereModelHomologyIso (k n) : sphereHomologyℤ k n ≅ (singularHomologyℤ k).obj (TopCat.of (Sphere n))` — its homology-level lift (SphereTopHomology.lean).
- `sphere2_eq_unitSphereType : Sphere 2 = unitSphereType := rfl` and `singularChainsOf_unitSphereType_eq : singularChainsOf (TopCat.of unitSphereType) = singularChainComplex ℚ (TopCat.of (Sphere 2)) := rfl` — the two live-certified carrier seams of the corpus (H2SphereQ.lean).

## Quotient/descent and fiber tools (pattern applicable to any free involutive action; stated for antipodal)
- `inducedOnRP (f) (hf : IsOddMap f) : C(RP n, RP n)` with the full descent API: `inducedOnRP_comm`/`inducedOnRP_proj` (computation rule, simp), `inducedOnRP_comp_proj` (the square), `inducedOnRP_unique` / `inducedOnRP_unique_comp` (uniqueness), `inducedOnRP_id`, `inducedOnRP_comp` (functoriality), `inducedOnRP_congr`, `inducedOnRP_antipodal`, `inducedOnRP_surjective` (RealProjectiveSpace.lean).
- Elimination/extensionality for the quotient: `RP.ind`, `RP.ind₂` (`@[elab_as_elim]`), `RP.exists_rep`, `RP.funext`, `@[ext] RP.hom_ext` (RealProjectiveSpace.lean).
- Two-sheeted cover API: `proj_eq_iff`, `mem_proj_fiber`, `proj_fiber`, `proj_fiber_ncard`/`proj_fiber_encard`, `proj_fiber_eq`, `proj_fiber_ncard_eq_two`/`_encard_`/`_nat_card_`, `proj_fiber_finite`, `proj_two_sheeted`, `proj_fiber_eq_deck_orbit`, `proj_preimage_singleton_eq_iff`; fiberwise bijection of odd maps: `inducedOnRP_mapsTo_fiber`, `inducedOnRP_image_fiber`, `inducedOnRP_injOn_fiber`, `inducedOnRP_bijOn_fiber` (RealProjectiveSpace.lean).
- Antipodal/odd algebra: `antipodalHomeomorph`, `antipodal_involutive`, `antipodal_ne_self`/`ne_neg_self`, `IsOddMap.comp`, `isOddMap_iff_comp_antipodal`, `IsOddMap.apply_neg/map_antipodal/comp_antipodal_eq`, `isOddMap_id/antipodal` (Antipodal.lean, Basic.lean).

## Induction / transport combinators
- `SphereSuspensionTower.isoSucc (T) (k) : SphereTopHomologyIso (k+1)` and `SphereSuspensionTower.iso (T) : ∀ n, 1 ≤ n → SphereTopHomologyIso n` — the "base + step ⇒ whole family by Nat.rec" assembler, instantly reusable for any analogous tower (ℚ twin already exists as `SphereSuspensionTowerQ`); `SphereSuspensionTower.orientation (T) : SphereOrientationPos` (SphereTopHomologyReduction.lean).
- `sphereTopHomologyIsoPos_of_reducedSphereHomology (red : ∀ n, 1 ≤ n → reducedSingularHomologyℤ n (TopCat.sphere n) ≅ ℤ) : ∀ n, 1 ≤ n → SphereTopHomologyIso n` and `sphereOrientationPos_of_reducedSphereHomology` — reduced ⇒ ordinary transport (ReducedToUnreduced…lean).
- `nontrivial_of_iso_Q {A B : ModuleCat.{0} ℚ} (e : A ≅ B) (h : Nontrivial ↥B) : Nontrivial ↥A` — backwards nontriviality transport along a `ModuleCat` iso (Mathlib at the pin lacks `Nontrivial.of_equiv`) (H2SphereQ.lean).

## Not present in this sector (for completeness of expectations)
- Compactness tools (Lebesgue numbers, etc.) live in `AlgebraicTopology/SingularSimplexLebesgueNumber.lean` (other agent).
- Path-connectedness tools (H₀ of path-connected spaces) live in `AlgebraicTopology/SingularH0PathConnected.lean` (other agent); my sector's RPnLowDimensional only uses `Subsingleton`/total-disconnectedness.
- The primitive `degreeOfIso` / `degreeRingHomOfIso` / `inducedOnTopHomology` and `SingularPrismOperator` are in `AlgebraicTopology/Degree.lean` and the prism files (other agent).

---

## Key names index (for grep)
`sphereTopHomologyIso_unconditional`, `sphereTopHomologyIso_unconditional_Q`, `nontrivial_sphereHomology_two`, `SphereTopHomologyIso`, `SphereOrientation`, `SphereOrientationPos`, `SphereSuspensionTower`(+`iso`/`isoSucc`/`orientation`), `sphereTopHomologyℤ`, `sphereHomologyℤ`, `sphereModelHomologyIso(Q)`, `reducedSingularHomologyℤ`, `reducedToUnreducedIso`, `toPUnit`, `singularHomologyℤ_isoOfHomotopyEquivSpace`, `isZero_singularHomologyℤ_of_contractibleSpace`, `isZero_singularHomologyℤ_disk`, `Disk`, `antipodal`, `antipodalHomeomorph`, `IsOddMap`, `RP`, `proj`, `inducedOnRP`, `Sphere n`, `TopCat.sphere` bridges (`topCatSphereIso` etc.), `toTopCatSphereMap`, `nontrivial_of_iso_Q`.
