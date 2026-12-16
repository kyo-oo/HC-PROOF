# SWEEP-MV — the HamSandwich Mayer–Vietoris engine, read in full (2026-12-04)

Task SWEEP-MV of the HC-PROOF campaign (branch `research/gpt6-gst-hypothesis-part1-chow-square-20261110`).
READ-ONLY deep read of the corpus's singular-homology + Mayer–Vietoris engine
(`HamSandwich/SphereOddDegree/AlgebraicTopology/`), purpose: assess the transplant of
the MV engine to the G3 quadric front (`QuadricLiveHomology m`). Every signature below
was read from source; file:line pins are given.

**HEADLINE FINDING (answers the route map's open question):** the MV engine is **completely
space-generic**. For ANY `X : TopCat.{0}`, ANY two opens `U V : Opens X` with `U ⊔ V = ⊤`,
and ANY `CommRing R`, the corpus provides a chain-level short exact sequence
`0 → C_*(U∩V) → C_*(U) ⊕ C_*(V) → C_*^{U,V}(X) → 0` (`mvShortComplex_shortExact`), the three
exactness segments of the homology LES (`mvHomology_exact_inter/sum/X`), and the connecting
isomorphisms (`mvConnectingIso`, `mvHomologyIso`, `mvHomologyIso_succ`). **No general
LES-from-two-opens theorem needs to be built — it already exists.** All sphere-specific
content is confined to the tower application files (Sections 2). The G3 blockers are
therefore NOT engine-level; they are the identification of the homotopy types of the
cover pieces (Section 5).

---

## SECTION 1 — THE MV ENGINE API

Files: `MayerVietorisSES.lean` (800 lines) + `MayerVietoris.lean` (209 lines).
Ambient variables throughout: `(R : Type) [CommRing R] {X : TopCat.{0}}`.

### 1.1 The chain-level short exact sequence (MayerVietorisSES.lean)

The two-set open cover and the complexes:

```lean
def twoSetCover (U V : Opens X) (hUV : U ⊔ V = ⊤) : OpenCoverData X        -- :40
  -- sets := {U, V}; an OpenCoverData is (sets : Set (Set X), isOpen_mem, covers)
noncomputable def twoOpenCoverSmallChains (R) {X} (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    ChainComplex (ModuleCat.{0} R) ℕ := smallChainComplex R X (twoSetCover U V hUV)  -- :64
```

The chain maps (`subChainComplex R X S` = singular chains of `X` **supported in** `S`,
"subordinate chains"; `subChainSubmodule R X S n` is its degree-`n` module):

```lean
noncomputable def mvInclUV_U (U V : Opens X) :
    subChainComplex R X (↑U ∩ ↑V) ⟶ subChainComplex R X (U : Set X)          -- :72
noncomputable def mvInclUV_V (U V : Opens X) :
    subChainComplex R X (↑U ∩ ↑V) ⟶ subChainComplex R X (V : Set X)          -- :77
noncomputable def mvInclU_small (U V) (hUV) :
    subChainComplex R X (U : Set X) ⟶ twoOpenCoverSmallChains R U V hUV     -- :82
noncomputable def mvInclV_small (U V) (hUV) :
    subChainComplex R X (V : Set X) ⟶ twoOpenCoverSmallChains R U V hUV     -- :87
theorem mvIncl_comp_eq (U V) (hUV) :                                        -- :92
    mvInclUV_U R U V ≫ mvInclU_small R U V hUV = mvInclUV_V R U V ≫ mvInclV_small R U V hUV
noncomputable def mvLeftChainMap (U V) (hUV) :   -- c ↦ (c, -c)             -- :102
    subChainComplex R X (↑U ∩ ↑V) ⟶ subChainComplex R X (U:Set X) ⊞ subChainComplex R X (V:Set X)
noncomputable def mvRightChainMap (U V) (hUV) :  -- (a, b) ↦ a + b           -- :108
    (… ⊞ …) ⟶ twoOpenCoverSmallChains R U V hUV
theorem mvLeft_comp_mvRight (U V) (hUV) : mvLeftChainMap … ≫ mvRightChainMap … = 0  -- :114
noncomputable def mvShortComplex (U V) (hUV) :                               -- :120
    ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ)
    -- X₁ := subChainComplex R X (U ∩ V);  X₂ := C_*(U) ⊞ C_*(V);
    -- X₃ := twoOpenCoverSmallChains R U V hUV;  f := left;  g := right
```

**The SES theorem** (the file's endpoint; proved by an explicit DEGREewise SPLITTING — a
small simplex lies in `U` or in `V`, so a small chain splits coordinate-wise):

```lean
theorem mvShortComplex_shortExact (U V : Opens X) (hUV : U ⊔ V = ⊤) :        -- :796
    (mvShortComplex R U V hUV).ShortExact
```

The splitting construction (supporting lemmas, all in this file): `restrictKeep` (:133),
`IsSubVnotU` (:148), `keepHom_small_mem_U` (:154), `keepHom_small_mem_V` (:170),
`keepHom_split_small` (:186), `routeU` (:212), `routeV` (:218), `projVtoUV` (:224),
`mvInclU_small_comp_routeU` (:244), `mvInclU_small_comp_routeV` (:284),
`mvInclV_small_comp_routeU` (:312), `keepHom_split_subV` (:351),
`mvInclUV_V_comp_projVtoUV` (:360), `mvSplitSC` (:390), `mvSplit_r` (:403), `mvSplit_s` (:410),
`mvSplit_f_r` (:419), `mvSplit_s_g` (:466), `projVtoUV_inclUV_V_add_inclV_routeV` (:516),
`mvSplit_id` (:576), `mvSplitting` (:658, a `ShortComplex.Splitting`),
`mvSplitSC_shortExact` (:666), `biprodXIso_lift_f` (:675), `biprodXIso_desc_f` (:690),
`mvEvalIso` (:704), `mvShortComplex_degreewise_shortExact` (:790).

**Generality:** `X` arbitrary; `U V` arbitrary opens; `R` arbitrary commutative ring;
**no sphere content anywhere in this file.**

### 1.2 Homology-level packaging (MayerVietoris.lean)

Abstract homological algebra (reusable for ANY SES of chain complexes):

```lean
theorem isZero_biprod_of_isZero {C} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {A B : C} (hA : IsZero A) (hB : IsZero B) : IsZero (A ⊞ B)                -- :60
theorem isIso_shortExact_δ {S : ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ)}
    (hS : S.ShortExact) (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j)
    (h2i : IsZero (S.X₂.homology i)) (h2j : IsZero (S.X₂.homology j)) :
    IsIso (hS.δ i j hij)                                                       -- :81
```

The LES segments and the connecting isomorphisms (`mvShortExact R U V hUV` is the
re-export of `mvShortComplex_shortExact`, :96):

```lean
theorem mvHomology_exact_inter (U V : Opens X) (hUV) (i j : ℕ)
    (hij : (ComplexShape.down ℕ).Rel i j) :          -- Exact at H_j(U∩V)     -- :102
    -- δ : H_i(C_*^{U,V}(X)) → H_j(U∩V) → H_j(U) ⊕ H_j(V)
theorem mvHomology_exact_sum (U V : Opens X) (hUV) (i : ℕ) :                 -- :111
    -- H_i(U∩V) → H_i(U) ⊕ H_i(V) → H_i(C_*^{U,V}(X))
theorem mvHomology_exact_X (U V : Opens X) (hUV) (i j : ℕ) (hij) :           -- :120
    -- H_i(U) ⊕ H_i(V) → H_i(C_*^{U,V}(X)) →δ H_{i-1}(U∩V)
theorem isZero_mvX₂_homology (U V : Opens X) (hUV) (i : ℕ)
    (hU : IsZero ((subChainComplex R X (U : Set X)).homology i))
    (hV : IsZero ((subChainComplex R X (V : Set X)).homology i)) :
    IsZero ((mvShortComplex R U V hUV).X₂.homology i)                         -- :129
noncomputable def mvConnectingIso (U V : Opens X) (hUV) (i j : ℕ) (hij)
    (hUi hVi hUj hVj : vanishing of subChainComplex homology of U, V at i and j) :
    (twoOpenCoverSmallChains R U V hUV).homology i
      ≅ (subChainComplex R X ((U : Set X) ∩ (V : Set X))).homology j          -- :151
noncomputable def mvHomologyIso (U V : Opens X) (hUV) (i j : ℕ) (hij)
    (hUi hVi hUj hVj : same four vanishings) :
    (singularChainComplex R X).homology i
      ≅ (subChainComplex R X ((U : Set X) ∩ (V : Set X))).homology j          -- :185
  -- = (smallChains_homologyIso R X (twoSetCover U V hUV) i).symm ≪≫ mvConnectingIso …
noncomputable def mvHomologyIso_succ (U V : Opens X) (hUV) (n : ℕ)
    (hUi hVi : IsZero (…homology (n+1))) (hUj hVj : IsZero (…homology n)) :
    (singularChainComplex R X).homology (n + 1)
      ≅ (subChainComplex R X ((U : Set X) ∩ (V : Set X))).homology n          -- :200
```

### 1.3 What the engine consumes / produces — the precise interface

**Inputs:** (i) a space `X : TopCat.{0}`; (ii) two OPEN sets `U V : Opens X` with
`U ⊔ V = ⊤` (openness is load-bearing: `twoSetCover` must be an `OpenCoverData`, which
`smallChains_homologyIso` needs for the Lebesgue-number argument); (iii) for the
*connecting-isomorphism* shortcuts, vanishing of the subordinate-chain homology of `U`
and `V` in degrees `i` and `j` (for contractible `U,V` supplied ready-made by
`isZero_subChainComplex_homology_of_contractible` / `…Q`, §3.3).

**Outputs:** the chain SES; the three LES exactness segments; and, under vanishing,
`H_i(X;R) ≅ H_j(U∩V)` where the right side is *subordinate-chain* homology — converted
to honest subspace homology by `subspaceHomologyIso` (§3.3; holds for ANY subset `S ⊆ X`,
not just opens).

**NOT provided by the engine:** 3-open/Čech covers; relative homology; excision as a
standalone; spectral sequences; Künneth; degree-`0` connecting isomorphisms (the
`i = 1, j = 0` corner needs the hand kernel analysis of the base-case pattern, §2.3).

**Bridge to the GST corpus spelling (critical for G3):** `singularChainsOf X`
(`GSTSingularCohomologyMaps.lean:42`) is *definitionally*
`((singularChainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficient).obj X` with
`rationalCoefficient = ModuleCat.of ℚ ℚ` (`GSTGeometricRealizationStage2F.lean:66`) — the
SAME construction as the engine's `singularChainComplex ℚ X`
(`BarycentricSubdivisionChainMap.lean:35`). So `mvHomologyIso ℚ …` outputs isos between
exactly the objects appearing in `QuadricLiveHomology m`
(`GSTQuadricFinalAssembly.lean:96`: `Nontrivial ((singularChainsOf (quadricSpace m)).homology (2*p))`).
The engine plugs into G3 **with zero spelling friction at ℚ**.

---

## SECTION 2 — THE SPHERE TOWER

### 2.1 The geometric step (SphereHomologyMVStep.lean, 340 lines)

Coefficient-free geometry for `S^{n+1}` (variable `(n : ℕ)`):

* **Poles & cover:** `northVec` (:28), `northPole` (:34), `southPole` (:37),
  `northPole_ne_southPole` (:39), `upperPunctured n := {northPole n}ᶜ` (:53),
  `lowerPunctured n := {southPole n}ᶜ` (:56), `isOpen_upperPunctured/lowerPunctured` (:58/:61),
  `upper_union_lower : upperPunctured n ∪ lowerPunctured n = Set.univ` (:64),
  `sphereBand n := upperPunctured n ∩ lowerPunctured n` (:72).
* **Contractibility (stereographic):** `instance contractible_upperPunctured` (:76),
  `instance contractible_lowerPunctured` (:83).
* **Band ≃ Sⁿ (explicit homotopy equivalence):** `eqNormSq` (:99), `eqNormSq_eq` (:101),
  `eqNormSq_pos` (:107), `fFun` (:129, drop coordinate 0 + normalize), `bandToSphere`
  (:154), `gFun` (:158, prepend 0), `sphereToBand` (:189),
  `bandToSphere_comp_sphereToBand = id` (:192), the straight-line-renormalized
  `bandHomotopyFun`/`bandHomotopy` (:199–:285), and
  ```lean
  def sphereBandHomotopyEquiv : ContinuousMap.HomotopyEquiv (sphereBand n) (Sphere n)  -- :288
  ```
* **Opens packaging:** `sphereSpace n := TopCat.of (Sphere (n+1))` (:297),
  `upperOpens`/`lowerOpens : Opens (sphereSpace n)` (:300/:304),
  `instance contractible_upperOpens/lowerOpens` (:307/:310),
  `upperOpens_sup_lowerOpens : upperOpens n ⊔ lowerOpens n = ⊤` (:313).
* **The step's two composite ingredients:**
  ```lean
  def bandHomologyIso :                                                       -- :319
      (subChainComplex ℤ (sphereSpace n) (upperOpens n ∩ lowerOpens n)).homology n
        ≅ sphereTopHomologyℤ n
    -- := subspaceHomologyIsoℤ ≪≫ singularHomologyℤ_isoOfHomotopyEquivSpace n
    --      (sphereBandHomotopyEquiv n) ≪≫ (sphereModelHomologyIso n n).symm
  def sphereTopHomology_step_MV (hn : 1 ≤ n) :                                -- :330
      sphereTopHomologyℤ (n + 1) ≅ sphereTopHomologyℤ n
    -- := sphereModelHomologyIso (n+1) (n+1)
    --      ≪≫ mvHomologyIso_succ ℤ (upperOpens n) (lowerOpens n) (cover) n
    --          (4 × isZero_subChainComplex_homology_of_contractible)
    --      ≪≫ bandHomologyIso n
  ```

**What the step consumes about S^n** (the complete list):
1. the two opens cover (`upperOpens_sup_lowerOpens`) — pure point-set fact;
2. `ContractibleSpace` instances for both (stereographic projection);
3. the explicit homotopy equivalence band ≃ Sⁿ (`sphereBandHomotopyEquiv`);
4. the subspace bridge + homotopy invariance (Section 3) to transport;
5. the model bridge `sphereModelHomologyIso k n : H_k(TopCat.sphere n) ≅ H_k(Sphere n-model)`
   (`SphereTopHomology.lean:91`, via `topCatSphereIso`).

### 2.2 The base case (SphereHomologyS1BaseMV.lean, 470 lines)

`H₁(S¹; ℤ) ≅ ℤ` — NOT an instance of `mvHomologyIso_succ` (the `i = 0` vanishing
hypothesis fails: `H₀(U), H₀(V) ≠ 0`); instead the **bottom-degree kernel pattern**:

* Setup: `circleTop := sphereSpace 0` (:37), `circU/circV/circBand/circUV_top` (:40–:45),
  `circF0` = the MV left map on H₀ (:51).
* The reduced-H₀ computation: `instNonemptySphere0` (:60),
  `linearEquiv_int_of_finrank_one` (:66), `ker_linearEquiv_int_of_finrank_two` (:74),
  `sphere0_equiv_fin2` (:103), `h0_sphere0_free_finrank` (:116, H₀(S⁰;ℤ) free of rank 2
  via Mathlib's `singularHomologyFunctorZeroOfTotallyDisconnectedSpace`),
  `reducedH0_sphere0_iso` (:157, ker(augmentation) ≅ ℤ),
  `kerBand_iso` (:174, ker of band augmentation ≅ ℤ via band ≃ S⁰ + `H0aug_natural`).
* The kernel identification (the reusable algebraic template):
  `circF_comp_fst/snd` (:191/:213, the left map's components are the inclusions),
  `biprod_homology_zero_iff` (:224, y = 0 ↔ both biproduct components 0),
  `kerF0_iso_kerBand` (:278, **ker(MV left map on H₀) = ker(band augmentation)** —
  uses injectivity of `subH0aug` on the contractible opens).
* Assembly: `sphereH1_iso_kerF0` (:402, `H₁(S¹) ≅ ker circF0` via
  `smallChains_homologyIso.symm` + `homology_exact₁.fIsKernel.conePointUniqueUpToIso`,
  with a `haveI` δ-mono from `isZero_mvX₂_homology`),
  `sphereTopHomology_one_iso_nonempty` (:462),
  ```lean
  def sphereTopHomologyIso_one : SphereTopHomologyIso 1                     -- :467
  ```

### 2.3 The tower assembly (SphereSuspensionTowerFromMV.lean + the reduction layer)

```lean
structure SphereSuspensionTower where                 -- SphereTopHomologyReduction.lean:66
  base : SphereTopHomologyIso 1        -- H₁(S¹; ℤ) ≅ ℤ
  step : ∀ n : ℕ, 1 ≤ n → (sphereTopHomologyℤ (n + 1) ≅ sphereTopHomologyℤ n)
-- SphereSuspensionTower.isoSucc k : SphereTopHomologyIso (k+1) :=
--   Nat.rec T.base (fun j ih => (T.step (j+1) …) ≪≫ ih) k      (:82)
-- SphereSuspensionTower.iso : ∀ n, 1 ≤ n → SphereTopHomologyIso n   (:87)

def sphereSuspensionTower_from_MV : SphereSuspensionTower where              -- FromMV:32
  base := sphereTopHomologyIso_one
  step := fun n hn => sphereTopHomology_step_MV n hn
```

`SphereOrientationPosFromMV.lean` exports the stable names:
`sphereOrientationPos_unconditional` (:39), `sphereTopHomologyIso_unconditional (n) (hn : 1 ≤ n)
: SphereTopHomologyIso n` (:50), alias `sphereTopHomologyIso_of_pos` (:56). The ℤ side
additionally carries the degree-consumer layer (`Degree.lean`: `degreeOfIso`, multiplicative,
choice-independent).

### 2.4 The ℚ tower (Q-files)

Perfect mirror; the coefficient-free geometry of §2.1–2.2 is **reused**, only the
algebraic endpoints are duplicated:

* `SphereHomologyQ.lean`: `sphereHomologyQ k n := (singularHomologyQ k).obj (TopCat.sphere n)`
  (:38), `sphereTopHomologyQ` (:43), `sphereModelHomologyIsoQ` (:52),
  `SphereTopHomologyIsoQ n := sphereTopHomologyQ n ≅ ModuleCat.of ℚ ℚ` (:60),
  `structure SphereSuspensionTowerQ` (:67) + `isoSuccQ` (:82) + `isoQ` (:87).
* `SphereHomologyMVStepQ.lean`: `bandHomologyIsoQ` (:40), and
  ```lean
  def sphereTopHomologyQ_step_MV (hn : 1 ≤ n) :                             -- :53
      sphereTopHomologyQ (n + 1) ≅ sphereTopHomologyQ n
    -- mvHomologyIso_succ ℚ … (isZero_subChainComplex_homology_of_contractibleQ × 4)
  ```
* `SphereHomologyS1BaseMVQ.lean`: `circF0Q` (:46),
  `ker_linearEquiv_rat_of_finrank_two` (:59, the field replacement — no ℤ-module
  diamond), `h0_sphere0Q_finite_finrank` (:76), `reducedH0_sphere0_isoQ` (:95),
  `kerBand_isoQ` (:110), `circF0Q_comp_fst/snd` (:126/:135),
  `biprod_homology_zero_iffQ` (:145), `kerF0_iso_kerBandQ` (:182),
  `sphereH1_iso_kerF0Q` (:298), `sphereTopHomologyQ_one_iso_nonempty` (:320),
  `sphereTopHomologyIsoQ_one` (:326).
* `SphereSuspensionTowerFromMVQ.lean` — **the ℚ endpoint of the whole engine**:
  ```lean
  def sphereSuspensionTowerQ_from_MV : SphereSuspensionTowerQ where         -- :34
  def sphereTopHomologyIso_unconditional_Q (n : ℕ) (hn : 1 ≤ n) :
      SphereTopHomologyIsoQ n                                              -- :47
  def sphereTopHomologyIso_of_pos_Q (n) (hn) : SphereTopHomologyIsoQ n        -- :53
  ```
  i.e. **H_n(Sⁿ; ℚ) ≅ ℚ for every n ≥ 1, unconditionally.**

**What the tower does NOT give:** only the TOP homology is packaged. The full homology
of spheres (`H_k(Sⁿ) = 0` for `k > n`, `0 < k < n`) is derivable by iterating
`mvHomologyIso` downward (each step reduces both degrees; it terminates at S⁰/two points
whose positive homology vanishes by Mathlib's totally-disconnected result) — **but nobody
has written that iteration in the corpus.** This "sphere full-homology" gap resurfaces in
Section 5(c).

---

## SECTION 3 — HOMOTOPY INVARIANCE + H₀ (the shortcut layer)

### 3.1 Chain level → homology (the honest consumer)

* `HomotopyToChainHomotopy.lean`: `singularChainℤ` / `singularHomologyℤ` abbrevs (:44/:50);
  `singularHomologyMap_eq_of_singularChainHomotopy` (:64) — a chain homotopy between the
  singular chain maps ⇒ equal maps on homology.
* `HomotopyInvarianceWrappers.lean`: `singularChainHomotopy_precomp/_postcomp` (:44/:56),
  `singularHomologyℤ_map_eq_precomp/_postcomp/_symm` (:65/:73/:82), and the
  chain-equivalence consumer `singularHomologyℤ_isoOfHomotopyEquiv` (:97) — a
  `HomotopyEquiv` **of chain complexes** ⇒ homology iso (hypothesis-level; no topology).
* `HomotopyInvariance.lean`: isolates the missing keystone as
  `SingularPrismOperator : Prop` (:58) and derives all conditional forms
  (`singularHomologyMap_eq_of_homotopy` :67, `…_of_homotopic` :80,
  `…_of_homotopic_continuousMap` :93, `singularHomologyFunctor_map_eq_of_homotopic` :106).
* `SingularHomologyHomotopyInvariance.lean`: **discharges it** —
  `singularPrismOperator : SingularPrismOperator` (:30), hence unconditional
  `map_singularHomologyℤ_eq_of_homotopy/_homotopic/_homotopic_continuousMap` (:36/:43/:50).
* `BallBoundaryLES.lean` (vendored neighbor, the space-level consumer):
  ```lean
  noncomputable def singularHomologyℤ_isoOfHomotopyEquivSpace (k : ℕ)
      {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (e : ContinuousMap.HomotopyEquiv X Y) :
      (singularHomologyℤ k).obj (TopCat.of X) ≅ (singularHomologyℤ k).obj (TopCat.of Y)  -- :90
  theorem isZero_singularHomologyℤ_of_contractibleSpace (k) (hk : 1 ≤ k) (X)
      [TopologicalSpace X] [ContractibleSpace X] :
      IsZero ((singularHomologyℤ k).obj (TopCat.of X))                     -- :121
  ```

### 3.2 The ℚ layer (SingularHomologyQ.lean)

All unconditional (via the coefficient-generic prism `singularChainHomotopyOfHomotopyModule`
from the backports): `singularChainQ`/`singularHomologyQ` (:54/:61), functoriality
(:69/:75), `singularHomologyQ_map_eq_of_singularChainHomotopy` (:87),
`singularHomologyQ_map_eq_of_homotopy/_homotopic/_homotopic_continuousMap` (:103/:112/:122),
```lean
noncomputable def singularHomologyQ_isoOfHomotopyEquivSpace (k : ℕ)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    (singularHomologyQ k).obj (TopCat.of X) ≅ (singularHomologyQ k).obj (TopCat.of Y)  -- :134
theorem isZero_singularHomologyQ_of_contractibleSpace (k) (hk : 1 ≤ k) (X)
    [TopologicalSpace X] [ContractibleSpace X] :
    IsZero ((singularHomologyQ k).obj (TopCat.of X))                        -- :167
```
**So YES: homotopy-equivalent spaces have isomorphic rational singular homology, and
contractible spaces have vanishing positive rational homology — ready-made.** These are
exactly the shortcuts the quadric's `U_A ≃ ℂP^m` retractions want.

### 3.3 H₀ (SingularH0.lean, SingularH0PathConnected.lean, SingularH0Q.lean)

* `SingularH0.lean`: `pointSimplex` (:22), `pathSimplex` (:27),
  `boundary_pathSimplex(_of)` (:99/:109), `chainGenerator_sub_mem_range(_of_path)`
  (:116/:125 — for path-connected X, any two 0-simplices differ by a boundary),
  `aug (X) : singularChainGroup ℤ X 0 ⟶ ModuleCat.of ℤ ℤ` (:145), `aug_boundary` (:161),
  `sub_aug_smul_basept_mem_range` (:183).
* `SingularH0PathConnected.lean`: `H0aug (Y) : H₀(Y;ℤ) ⟶ ℤ` (:38), `H0aug_natural` (:46),
  `instance isIso_H0aug (Y) [Nonempty Y] [PathConnectedSpace Y]` (:182 — **H₀ of a
  nonempty path-connected space ≅ ℤ, as an instance**), `surjective_H0aug` (:191),
  `subH0aug (X) (S : Set X)` (:227), `isIso_subH0aug` (:234),
  `subH0aug_natural_inclusion` (:312).
* `SingularH0Q.lean`: the full ℚ mirror — `augQ` (:94), `H0augQ` (:181),
  `H0augQ_natural` (:187), `instance isIso_H0augQ` (:292), `surjective_H0augQ` (:299),
  `subH0augQ` (:334), `isIso_subH0augQ` (:339), `subH0augQ_natural_inclusion` (:384).
* `SingularHomologyFunctorAPI.lean`: `singularHomologyℤ_map_id/_map_comp/_map_congr`,
  `singularChainℤ_map_id/_map_comp` (:46–:73).
* `SubChainSubspaceBridge.lean` (the MV-facing bridge):
  ```lean
  def subspaceHomologyIso (S : Set X) (n : ℕ) :                              -- :235
      (subChainComplex R X S).homology n
        ≅ (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R))
              .obj (TopCat.of S)).homology n
  def subspaceHomologyIsoℤ (X) (S) (n) : … ≅ (singularHomologyℤ n).obj (TopCat.of S)  -- :243
  theorem isZero_subChainComplex_homology_of_contractible (X) (S) [ContractibleSpace S]
      (n) (hn : 1 ≤ n) : IsZero ((subChainComplex ℤ X S).homology n)        -- :249
  ```
  plus `subChainCorestrict` (:113) and `subChainCorestrict_isIso` (:229) — the
  **subordinate chains of ANY subset S ⊆ X compute the honest homology of S**
  (no openness needed). The ℚ twin: `SubChainSubspaceBridgeQ.lean` —
  `subspaceHomologyIsoQ` (:40), `isZero_subChainComplex_homology_of_contractibleQ` (:47).

---

## SECTION 4 — SUBDIVISION / SMALL-CHAINS MACHINERY (engine-room digest)

Per-file, key names only (this is what feeds `smallChains_homologyIso`, the quasi-iso
inside `mvHomologyIso`):

* **SmallSimplices.lean**: `OpenCoverData` (structure, :46 — `sets : Set (Set X)`,
  `isOpen_mem`, `covers`); `IsSmallSimplex 𝒰 σ` (:65); `IsSmallSimplex.of_range_subset`
  (:71), `.comp_of_range_subset` (:82), `.face` (:95).
* **SubordinateChains.lean**: `IsSubordinate (S) σ := range σ ⊆ S` (:37);
  `.mono`/`.comp_of_range_subset`/`.face`/`.isSmallSimplex`; `subChainSubmodule` (:75);
  `chainGenerator_mem_subChainSubmodule` (:82); `subChainSubmodule_induction` (:89);
  `subChainSubmodule_mono` (:107); `subChainSubmodule_le_smallChainSubmodule` (:115);
  `subBoundary`/`subBoundary_comp_subBoundary` (:146/:159); `subChainComplex R X S` (:170);
  `subChainInclusion` (:191); `subChainToSmall` (:211).
* **SmallChains.lean**: `smallChainSubmodule` (:44);
  `chainGenerator_mem_smallChainSubmodule` (:52); `smallChainSubmodule_induction` (:62);
  `singularBoundary_maps_smallChainSubmodule` (:83).
* **SmallChainComplex.lean**: `smallBoundary`/`smallBoundary_comp_smallBoundary`
  (:58/:72); `smallChainComplex R X 𝒰` (:85); `smallChainsInclusion R X 𝒰` (:123);
  `smallChainsInclusion_boundary_compatible` (:148).
* **SingularSimplexLebesgueNumber.lean**: `ExistsCoverMemberContainingImage` (:36);
  `singularSimplex_hasLebesgueNumber_for_openCover(')` (:47/:77) — compactness of Δⁿ ⇒
  fine enough simplices are small.
* **SmallChainsHomologySurjectivity.lean**: `homologyMapInDegree` (:41);
  `homologyπ_surjective` (:52); `smallChainsInclusion_surjective_on_homology` (:58)
  (via iterated subdivision chain-homotopic to id).
* **SmallChainsHomologyInjectivity.lean**: `exists_d_eq_iCycles_of_homologyπ_zero` (:73);
  `homologyπ_zero_of_iCycles_eq_d` (:122);
  `iterHomotopyBoundaryTerm_eq_zero_of_full_cycle` (:142);
  `exists_small_boundary_witness` (:166); `smallChainsInclusion_injective_on_homology` (:216).
* **SmallChainsQuasiIso.lean** (the endpoint): `smallChainsInclusion_bijective_on_homology`
  (:48); `smallChains_inclusion_homology_iso` (:56);
  ```lean
  noncomputable def smallChains_homologyIso (R) (X) (𝒰 : OpenCoverData X) (n) :
      (smallChainComplex R X 𝒰).homology n ≅ (singularChainComplex R X).homology n  -- :64
  instance smallChains_inclusion_quasiIso … : QuasiIso (smallChainsInclusion R X 𝒰)  -- :74
  ```
* **Barycentric chain (the algebra of Sd):** AffineBarycentricSubdivision.lean
  (`Delta n`, `prefixVertex`, `prefixBarycenter`, `affineSubdivMap`);
  BarycentricSubdivisionOperator.lean (`barycentricSubdivSimplex` :90, `chainGenerator`
  :114, `permSignCoeff` :120, `barycentricSubdivisionLinearMap` :150, `singularBoundary`
  :215); BarycentricBoundaryChainMap.lean (`barycentricSubdivisionLinearMap_commutes_boundary`
  :61 — ∂S = S∂); BarycentricSubdivisionChainMap.lean (`singularChainComplex` abbrev :35,
  `barycentricSubdivisionChainMap` :44); BarycentricSubdivisionHomotopyOperator.lean
  (`barycentricHomotopyUniversal` :168, `barycentricSubdivisionHomotopyLinearMap` :193);
  BarycentricSubdivisionHomotopyFormula.lean (`barycentricSubdivisionHomotopy_boundary_formula`
  :258 — ∂h + h∂ = S − id);
  BarycentricSubdivisionIter.lean (`barycentricSubdivisionIterChainMap` :65,
  `barycentricSubdivisionIter_chainHomotopic_id` :192,
  `barycentricSubdivisionIter_induces_identity_on_homology` :203).
* **Diameter control:** BarycentricSubdivisionDiameter.lean (`contractionFactor` :54,
  `iterVertices_diam_le` :196, `exists_iteratedSubdivision_affine_diameter_lt` :231);
  IteratedSubdivisionSmallSimplex.lean (`affineCompMap` :156,
  `diam_range_affineCompMap` :222, `exists_diam_range_affineCompMap_lt` :230,
  `affineSummandSimplex` :242).
* **Sign bookkeeping:** BarycentricBoundaryCancellation.lean (`cofaceTop` :82,
  `faceSimplex_continuousMap` :121, `internalSwap` :283, `internal_faces_sum_eq_zero` :302,
  `last_faces_sum_eq_subdiv_boundary` :323, `expandedBarycentricBoundaryCancellation` :371);
  BarycentricFiniteCancellation.lean (`finite_sum_cancel_of_fixedPointFree_involution` :35,
  `internal_faces_double_sum_cancel` :74, `last_faces_reindex_of_equiv` :97);
  PermSignAdjacentSwap.lean (`permSignCoeff_adjacent_swap` :68);
  PermSignLastFaceFinished.lean (`lastVertex` :38, `extendLastPerm` :48,
  `sign_insertLastPerm` :94, `permSignCoeff_last_face_of_faceData` :214).
* **Cone (injectivity input):** BarycentricSubdivisionCone.lean (`coneTail` :104,
  `affineConeMap` :136, `coneSimplex` :385, `coneLinearMap` :485,
  `singularBoundary_coneLinearMap` :605).
* **Smallness preservation:** IteratedSubdivisionSmallChains.lean
  (`IsSmallSimplex.barycentricSubdivSimplex` :53,
  `barycentricSubdivisionIter_maps_smallChainSubmodule` :77, `chainGenerator_span_top`
  :116, `exists_iteratedSubdivision_chain_mem_smallChains` :154);
  IteratedSubdivisionHomotopySmall.lean (`iteratedSubdivisionHomotopy_preserves_smallChains`
  :136, `exists_iteratedSubdivision_homotopy_mem_smallChains` :155,
  `exists_iteratedSubdivision_homotopy_boundary_mem_smallChains` :180).
* **Simplicial plumbing:** SingularFaces.lean (`singularSimplices` :27,
  `faceSimplex` :63); CoordinateProjection.lean (`keepHom` :30, `keepHom_generator` :37,
  `keepHom_mem_subChainSubmodule` :61) — the routing projector used by the MV splitting.
* **Backports/ (all 6, listed):**
  `PrismSimplicialHomotopy.lean` — `prismH` (:25), `prism_id_zero/_last/_succ…`
  (:126–:295), `prismHomotopy` (:320), `singularChainHomotopyOfHomotopy` (:336), and the
  **coefficient-generic `singularChainHomotopyOfHomotopyModule R Mod` (:349)** — the prism
  powering ALL ℚ homotopy invariance;
  `SimplexCategoryToMkOne.lean` — `toMk₁ : Fin (n+2) ≃ (⦋n⦌ ⟶ ⦋1⦌)` (:35),
  `toMk₁Equiv` (:176);
  `SimplicialObjectChainHomotopy.lean` — the algebraic prism:
  `CategoryTheory.SimplicialObject.Homotopy.toChainHomotopy` (:174) +
  `map_homology_eq` (:189);
  `SimplicialObjectHomotopy.lean` — the `Homotopy` structure for simplicial objects;
  `StdSimplexOne.lean` — `objMk₁ : Fin (n+2) ≃ (Δ[1] _⦋n⦌)` (:46) + its δ/σ calculus;
  `StdSimplexOneBridge.lean` — `objEquiv_objMk₁` (:32, the yoneda bridge).
* **PrismOperator.lean** (topological half): `cylinder {f g} : Sing X ⨯ Δ[1] ⟶ Sing Y`
  (:98), `homotopyMap_zero/one` (:111/:144), `cylinder_sect_zero/one` (:393/:403).
* **Degree.lean** (consumer): `toTopCatSphereSelfMap` (:86), `inducedOnTopHomology`
  (:109), `degreeOfIso` (:199) + `_id`/`_comp` (:206/:214) — the degree theory that
  eats `SphereOrientationPos`.

---

## SECTION 5 — THE G3 TRANSPLANT ASSESSMENT

Target (G3): for the honest cone-quotient `quadricSpace m` (`GSTQuadricAnalytification.lean:147`
— `Quotient (quadricConeSetoid m)` with the quotient topology; the ℂ*-lines of the isotropic
cone of the hyperbolic form on `Fin(2m+2) → ℂ`), prove
`∀ p, 0 < p → p ≤ 2m → p ≠ m → Nontrivial ((singularChainsOf (quadricSpace m)).homology (2*p))`
(`GSTQuadricFinalAssembly.lean:96`). Since `singularChainsOf ≡ singularChainComplex ℚ`
definitionally (§1.3), the engine at ℚ addresses G3's objects directly.

### (d) first, the headline: is there a general LES-from-two-opens? — **YES, it exists**

`mvShortComplex_shortExact` + `mvHomology_exact_inter/sum/X` + `mvConnectingIso`/
`mvHomologyIso`/`mvHomologyIso_succ` are stated and proved for **every** `X : TopCat.{0}`,
**every** pair of opens with `U ⊔ V = ⊤`, **every** `CommRing R`. The FRONT-G3 route map's
open question ("if the MV step is an ALGEBRAIC tool on the chain complexes (LES from an
open cover)") is answered affirmatively: the sphere-specific content is entirely confined
to `SphereHomologyMVStep.lean` (cover geometry) and `SphereHomologyS1BaseMV.lean`
(bottom-degree kernel analysis), both of which are *applications* of the generic engine.
**Nothing engine-level needs to be built for the quadric; everything that is missing is
geometry/topology of the cover pieces.**

### (a) The stratified cover U_A ∪ U_B (head-nonzero ∪ tail-nonzero)

Facts (route map §design, confirmed by the engine interface): `U_A := {head ≠ 0}`,
`U_B := {tail ≠ 0}` are open, `U_A ∪ U_B = ⊤` (a point with head = tail = 0 is not a
projective point), `U_A` fibers over the head-ℙ^m with fiber ℂ^m (an affine bundle, with
the zero section `[h:0]` = the head ruling ℙ^m_A), so `U_A ≃ ℂP^m` and `U_B ≃ ℂP^m`.

**Engine verdict:** the engine RUNS verbatim — `mvHomologyIso ℚ U_A U_B …` type-checks
the moment the cover identity `U_A ⊔ U_B = ⊤` is proved (on the cone-quotient model this
is a real but elementary lemma). BUT the connecting-isomorphism shortcut
(`mvHomologyIso`) does NOT apply, because `U_A, U_B` are NOT contractible: their homology
is `H_*(ℂP^m) ≠ 0`. What the engine then gives is only the **exact couple**
(`mvHomology_exact_inter/sum/X` + δ), which computes `H_*(Q)` from `H_*(U_A) ⊕ H_*(U_B)`
AND `H_*(U_A ∩ U_B)`. Needed auxiliary facts:

1. **`H_*(ℂP^m; ℚ)`** — not in the corpus, but reachable in the corpus's own style by an
   MV induction on ℂP^m itself: cover ℂP^m = {z₀ ≠ 0} (≅ ℂ^m, contractible) ∪ (ℂP^m ∖ {pt}),
   with the complement retracting onto ℂP^{m-1} (projection from the point — an explicit
   deformation retraction to construct) and the intersection ≅ ℂ^m ∖ {0} ≃ S^{2m-1}
   (radial retraction — `bandHomotopy`-style, very much like the corpus's band
   equivalence). Consumes: contractible vanishing (§3.2 ✓), homotopy equivalence
   (§3.2 ✓), `mvHomologyIso_succ` ✓, the S¹-bottom kernel analysis (§2.2 pattern ✓),
   **and the full sphere homology** `H_k(S^{2m-1}) = 0 for k < 2m-1` — derivable from the
   engine by downward iteration (§2.4 note) but **unwritten**.
2. **`H_*(U_A ∩ U_B)` — the mixed locus.** `U_A ∩ U_B` is the complement of the two
   closed rulings; it fibers over ℙ^m(head) with fiber ≅ ℂ^m ∖ {0} ≃ S^{2m-1} (a
   rank-m vector bundle minus its zero section). Its homology is NOT known and is of the
   same order of difficulty as the target (it is the "link-type space" blocker of the
   route map): the honest tools would be the Serre/Gysin sequence — **absent from
   Mathlib and the corpus**. There is no 2-set cover of the mixed locus with known
   pieces that avoids this.
3. Retractions `U_A → ℙ^m` as explicit `ContinuousMap.HomotopyEquiv`s on the
   cone-quotient model (quotient topology makes even the well-definedness of the
   head-projection `U_A → ℙ^m(head)` a construction: it must be shown to descend along
   `Quotient (quadricConeSetoid m)` and be continuous for the coinduced topology).

**Verdict (a): engine-compatible, but blocked on (1)+(2)+(3), of which (2) is a genuinely
new campaign-grade piece (fibration machinery).** Note also that the naive fix — replace
`U_B` by a tubular neighborhood of the closed tail ruling — hits the same wall: the
intersection is then the sphere bundle of the normal bundle (= the same link), and
tubular neighborhoods on the cone-quotient model are another construction not present.

### (b) The affine split (chart ⊔ projective cone over Q_{2m-2})

`Q_{2m} = D₊(X₀) ⊔ {X₀ = 0} ∩ Q`: the chart is open contractible (`quadChartEquiv`,
GREEN), the complement is the projective cone over Q_{2m-2} (closed, contractible as a
cone). **The engine cannot consume this directly: MV needs two OPENS; the complement is
closed.** The massaged 2-open variant — `U = chart` (contractible open), `V = Q ∖ {pt
inside the chart}` — fails geometrically: for the ℂP^m tower the complement of a point
retracts onto the opposite hyperplane (projection along lines through the point), but on
the quadric the retraction of `Q ∖ {pt}` onto the hyperplane section does NOT exist (a
general line of ℙ^{2m+1} through p meets Q in degree-2 fashion; staying inside Q one
only reaches the union of the two ruling families through p, an m-dimensional subset,
not all of Q). Indeed, if both pieces were contractible the LES would force
`H_k(Q_{2m}) ≅ H_{k-1}(chart ∖ pt ≃ S^{4m-1})`, predicting `H_2(Q) = 0` — false
(`H_2(Q_{2m}) = ℚ`). So route (b) is not merely missing tools; **the honest 2-open
deformation of the affine split is mathematically wrong.** What route (b) really needs is
CW/attachment analysis of the cells (the route map's verdict: "no Lefschetz hyperplane
theorem in Mathlib; the attachment analysis is the classical hard step") — a different
machine from the MV engine entirely.

### (c) Auxiliary-fact ledger, per route

| Route | Engine runs? | Missing pieces | Size |
|---|---|---|---|
| (a) stratified U_A ∪ U_B | YES (exact couple; connecting-iso inapplicable) | `U_A ⊔ U_B = ⊤` on the cone-quotient; `U_A, U_B ≃ ℂP^m` as explicit homotopy equivs (quotient descent + continuity + homotopies); **`H_*(ℂP^m)`** (its own MV induction: point-complement retraction, `ℂ^m∖0 ≃ S^{2m-1}`, sphere full homology, S¹-kernel base); **`H_*(mixed locus)`** (S^{2m-1}-bundle over ℙ^m — needs Serre/Gysin-type machinery, absent) | the last item is campaign-grade |
| (b) affine chart ⊔ cone | NO (not 2 opens; 2-open deformation is false) | would need CW attachment / Lefschetz hyperplane theorem | different machine, absent |
| tower variant: `D(X₀) ∪ D(X_{2m+1})` (complement of the middle sub-quadric) | partial: it is again a 2-open cover, but both charts contractible ⇒ intersection must carry everything: `D(X₀) ∩ D(X_{2m+1}) ∩ Q ≅ ℂ^{2m} ∖ {q = 0}` (complement of the affine quadric cone) | affine quadric `{q=1} ≃ S^{2m-1}` (radial retraction — corpus-style, feasible); the fibration `q: {q≠0} → ℂ*` homology-splitting (Wang-sequence argument — absent) | medium + absent piece |

Reusable corpus assets for any route: `isZero_singularHomologyQ_of_contractibleSpace` ✓,
`singularHomologyQ_isoOfHomotopyEquivSpace` ✓, `subspaceHomologyIso` (any subset!) ✓,
`isIso_H0augQ`/`subH0augQ` (H₀ bookkeeping) ✓, the `kerF0_iso_kerBand` kernel pattern
(§2.2 — the template for turning the exact couple into nontriviality statements, e.g. for
the m=1 computation below) ✓, the full sphere top-homology `sphereTopHomologyIso_unconditional_Q`
✓ (odd-sphere tops appear inside the ℂP^m induction).

### (e) the m = 1 case (Q_2 ≅ ℙ¹×ℙ¹): what the engine gives

Geometry (verified in detail): the pure-head locus A = ℙ(head) and pure-tail locus
B = ℙ(tail) are two SKEW lines of the SAME ruling; `U_A = Q ∖ B ≃ ℙ¹ × ℂ ≃ ℙ¹`,
`U_B = Q ∖ A ≃ ℙ¹`, `U_A ∩ U_B = Q ∖ (A ⊔ B) ≅ (ℙ¹ ∖ {two points}) × ℙ¹ ≃ ℂ* × ℙ¹ ≃ S¹ × S²`.
The engine's LES (with `H_k(U_A) = H_k(U_B) = ℚ` at k = 0,2; `H_k(U_A∩U_B) = ℚ` at
k = 0,1,2,3) then yields the full classical answer by exactness bookkeeping:
`H_0 = ℚ, H_1 = 0, H_2 = ℚ² (the doubled middle cell), H_3 = 0, H_4 = ℚ`.

Crucially for G3 at m = 1 the gate reduces to `p = 2` only (degree 4, the TOP degree),
and the **engine's connecting isomorphism applies directly**:
`mvHomologyIso ℚ U_A U_B … (i := 4) (j := 3)` with vanishing `H_4, H_3` of `U_A, U_B`
(both ≃ ℙ¹ ⇒ contractible-to-2-sphere vanishing) gives
`H_4(Q_2; ℚ) ≅ H_3(U_A ∩ U_B; ℚ)`. So **G3 at m=1 reduces to `Nontrivial H_3(ℂ* × ℙ¹)`**.
That last identification needs a product-type input (`H_3(S¹ × S²) = ℚ`) — the corpus
has **no Künneth theorem** (checked: all "Künneth" hits in the repo are polynomial
gadgets in GST files; the MAP-B verdict "cup/Künneth sector ABSTRACT ONLY" is confirmed).
Escape hatches: (i) an ad hoc MV on a cover of `ℂ* × ℙ¹` (possible but bespoke);
(ii) bootstrap `H_4(Q_2)` through a different cover: e.g. m=1 stratified cover where
`U_A ∩ U_B` could be re-covered by two copies of `ℂ* × ℂ` (contractible factors) with
intersection `ℂ* × ℂ*` — an S¹-fibration chase that again bottoms out at products;
(iii) the ℂP¹-induction: cover `ℙ¹` first (two contractible charts, intersection ≃ S¹ —
all corpus-style!), then handle the quadric as a ℙ¹-family. None is currently written.

### Overall verdict

The engine is **general, unconditional at ℚ, and plugs into the G3 objects with zero
spelling friction**. The G3 front's blockers are, in order of size:
1. **the mixed-locus/link homology** (route a) — needs Serre/Gysin/Wang-type machinery,
   absent everywhere;
2. **Künneth** (m=1 shortcut and any product-type identification) — absent;
3. **`H_*(ℂP^m)` via the corpus's own MV style** — feasible, sizable, needs the
   point-complement retraction + affine-quadric ≃ sphere + full sphere homology
   (the last derivable from the engine by downward iteration, unwritten);
4. small: cover/retraction well-definedness lemmas on the honest cone-quotient topology.

Recommended next strike (per the route map's order, now sharpened): write the
**ℂP^m MV induction** + the **full sphere homology iteration** (both pure corpus-style
MV applications, no new machinery), which converts route (a) into a single remaining
front — the mixed locus — and simultaneously gives the m=1 base modulo a Künneth-free
computation of `H_3(ℂ* × ℙ¹)`.
