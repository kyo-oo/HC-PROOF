# W2-C (builder): Čech / normal-chart / orientation — exactness, complexes, orientation

Repo: `repos/HC-PROOF`, branch `glm53/universal-gst-word`, base `ed3f1f9f`. All paths relative to repo root. Read-only; nothing under `repos/` was touched, no Lean was executed.

## 0. Verdict

The cone `GSTNativeCechNormalChartExact → GSTNativeGlobalCechNormalExact → GSTNativeGlobalCechSmallVanishing → GSTNativeActualSmallRelativeAugment → GSTNativeActualSmallChainVanishing → GSTNativeGlobalRelativeVanishing`, plus `GSTNativeCechOrientationDescent`, `GSTNativeGlobalOrientationCocycle`, `GSTNativeComplexSphereOrientation`, is **purely topological**: relative exactness of *singular chain* complexes for pairs `(chart, chart ∖ zero-section)`, glued over open covers. It **transports and detects**; it does **not give birth**. No file in the cone mentions `HodgeBigradedBettiData`, `codimensionCycles`, `cycleClass`, `RealizedCorrespondence*` or `SmoothProjectiveComplexScheme` (grep: zero hits). Every theorem takes a bare `X : TopCat.{0}`. The owner's own receipt: "This does NOT show every Hodge direction is a source." (`research/proof-assembly/gst-auto-runs/2026-12-31-1123-ist.md:79`). The cone is classified `research/archive`, Lake roots 0, in `research/proof-assembly/module-inventory.md` (rows 937–1119); it terminates in the import-only file `GSTQuantaFluxNativeResearch.lean` (404 lines: 401 `import`s + a 3-line docstring; no declarations), which nothing imports. It is not in the active 228-module cone of `GSTHodgeProofSpine`.

## 1. Top-level Lean statements, complexes, maps, and what "exact" means

### 1.1 The bicomplex — `GSTNativeActualCechBicomplex.lean`
Context (`:9`): `{X:SSet.{0}} {L:Type} (U:L→X.Subcomplex) (W:X.Subcomplex)`.
- `abbrev C (r k:ℕ) := grade (@labels X L U W k) r` (`:14`). `grade I r := Finsupp.supported ℚ ℚ {p : Σ s:S,List (I s) | p.2.length=r}` (`GSTNativeDependentCechGrade.lean:9-10`); `Band := (Σ s:S, List (I s)) →₀ ℚ` (`GSTNativeDependentCechLabels.lean:8`); `labels U W x := {i:L // x.val∈(U i).obj _}` (`GSTNativeActualCechFaces.lean:11`); `survivors n := {x:X _⦋n⦌ // (∃i,x∈(U i).obj _) ∧ x∉W.obj _}` (`:10`). So `C r k` = finitely supported rational chains on pairs (surviving k-simplex, ordered list of cover members containing it, of length r). r=0 is the augmentation row.
- Horizontal map `h (r k) : C U W (r+1) k →ₗ[ℚ] C U W r k := (step _).restrict (step_lowers _ r)` (`:15-16`); `step` is the alternating label-deletion boundary (`GSTNativeDependentCechLabels.lean:16-17`, `bd0`).
- Vertical map `d (r k) : C U W r (k+1) →ₗ[ℚ] C U W r k := (vertical U W k).restrict (vertical_grade U W r k)` (`:26-27`); `vertical n := ∑ i:Fin (n+2), (-1:ℚ)^i.val • actualFace U W i` (`GSTNativeActualCechFaces.lean:39-40`), the simplicial boundary that discards a face landing in `W`.
- Structure laws: `hh : h r k (h (r+1) k x)=0` (`:29`), `dd : d r k (d r (k+1) x)=0` (`:33`), `hd : h r k (d (r+1) k x)=d r k (h r (k+1) x)` (`:37`), `hex : h r k x=0 → ∃ a, h (r+1) k a=x` (`:42`). All proved; `#print axioms` at `:51-54`.

### 1.2 Normal-chart exactness — `GSTNativeCechNormalChartExact.lean`
Ambient `abbrev ambient := SE (T×(Fin m→ℝ))` (`:16`), `SE E := TopCat.toSSet.obj (TopCat.of E)` (`GSTNativePLSimplicialCylinder.lean:15`). "Normal chart" = an open subset of `T×ℝ^m` with closed support the zero section `{x.2 = 0}`; `complement V := {x | x ∈ V ∧ x.2 ≠ 0}` (`GSTNativeFiniteLocalRelativeFill.lean:14`).
- `def PairFill (A D:X.Subcomplex) (h:D≤A) (n:ℕ) : Prop := ∀ c:C A (n+1), ∀ η:C D n, bd A n c = map(h) n η → ∃ b:C A (n+2), ∃ a:C D (n+1), c = bd A (n+1) b + map(h) (n+1) a` (`:19-23`). `PairZero` (`:25-28`) is the degree-0 case. **Exact** means: *relative chain exactness of the simplicial pair (A,D)* — every (n+1)-chain of A whose boundary comes from D is a boundary plus a chain from D. No cohomology, no cycles, no algebra.
- `theorem tuple_pair_fill (V:L→Set (T×(Fin m→ℝ))) (V₀) (hV:∀ i,IsOpen (V i)) (hsub:∀ i,V i⊆V₀) (l:List L) (hl:l≠[]) (n:ℕ) (hn:n+1 < m) : PairFill (B (fun i=>contained (V i)) l) (D (fun i=>contained (V i)) (contained (complement V₀)) l) inf_le_left n` (`:42-46`). Here `B U l := tupleIntersection U l`, `D U l := B U l ⊓ W` (`GSTNativeCechActualRowProjection.lean:11-12`).
- `theorem local_row_exact … (n:ℕ) (hn:n+1 < m) (z:Row … (Opposite.op ⦋n+1⦌) l) (hz:rowBoundary … n l z=0) : ∃ y, rowBoundary … (n+1) l y=z` (`:54-59`); `local_row_zero` (`:61-65`). `Row U W a l := {x:Surv U W a // ∀ i∈l, x.val∈(U i).obj a}→₀ℚ` (`GSTNativeCechTupleDirectSum.lean:11-12`). **Exact** = every closed relative row-chain bounds.
- `theorem actual_chart_closed_lift (V) (V₀) (hV) (hsub) (k:ℕ) (hk:k < m) (z:GSTNativeActualCechBicomplex.C … 0 (k+1)) (hz:d … 0 k z=0) : ∃ x:… C … 1 (k+1), h … 0 (k+1) x=z ∧ d … 1 k x=0` (`:69-85`). **Exact** = a d-closed augmentation-row chain lifts to an h-preimage that is itself d-closed (the "closed lift" of the staircase).

### 1.3 Actual normal-chart transfer — `GSTNativeActualNormalChartTransfer.lean`
Namespace `GSTNativeChartRelativeTransfer`. `C X n := singularChainGroup ℚ X n`, `d X n := (singularBoundary ℚ X n).hom`, `F f n := (singularChainMap ℚ f n).hom` (`GSTNativeChartRelativeTransfer.lean:6-8`).
- `def chartIncl {s t:Set Z} (h:t⊆s) : TopCat.of ↥t ⟶ TopCat.of ↥s` (`:12-13`); `def flattenComplement {s r:Set Z} {V:Set (E)} (e:s ≃ₜ V) (he:∀ x:s, x.val∉r ↔ (e x).val.2≠0) : ↥(s\r) ≃ₜ ↥(complement V)` (`:15-27`); `theorem flatten_square (e) (he) : chartIncl _ ≫ (TopCat.isoOfHomeo e).hom = (TopCat.isoOfHomeo (flattenComplement e he)).hom ≫ incl _` (`:29-37`).
- `theorem chart_relative_fill {s r:Set Z} {V} (e:s ≃ₜ V) (he:∀ x:s, x.val∉r ↔ (e x).val.2≠0) (hV:IsOpen V) (n:ℕ) (hn:n+1 < m) (c:C (TopCat.of ↥s) (n+1)) (η:C (TopCat.of ↥(s\r)) n) (hc:d _ n c = F (chartIncl _) n η) : ∃ b:C _ (n+2), ∃ l:C _ (n+1), c = d _ (n+1) b + F (chartIncl _) (n+1) l` (`:39-48`); `chart_zero_fill` (`:50-56`). Transport of the fill across a homeomorphism that flattens the closed set `r` to the zero section.
- `theorem normal_subchart (e:OpenPartialHomeomorph Z (T×(Fin m→ℝ))) (r s:Set Z) (hs:IsOpen s) (hsub:s⊆e.source) (he:∀ x∈e.source, x∉r ↔ (e x).2≠0) : ∃ (V:Set (T×(Fin m→ℝ))) (g:s≃ₜ V), IsOpen V ∧ ∀ x:s, x.val∉r ↔ (g x).val.2≠0` (`:64-71`). Restricts a chart to an open subset.

### 1.4 Orientation descent — `GSTNativeCechOrientationDescent.lean`
Fully abstract (`:10-23`): `C : ℕ→ℕ→Type*`, `h`, `d`, `hh`, `dd`, `hd`, `hex` (as §1.1), `M : ℕ`, `v0 : ∀ r, Function.Surjective (d r 0)`, `vex : ∀ r k, k+1<M → ∀ x:C r (k+1), d r k x=0 → ∃ a:C r (k+2), d r (k+1) a=x`, an augmented complex `A`, `aug : ∀ k, C 0 k →ₗ[ℚ] A k`, `dA`, `haSurj`, `haComm`, `haExact : ∀ k (x:C 0 k), aug k x=0 → ∃ z:C 1 k, h 0 k z=x`.
- `theorem normalized_reads_descend (k:ℕ) (hk:k<M) (localRead : C 0 (k+1)→ₗ[ℚ] ℚ) (hLocal : ∀ B, localRead (d 0 (k+1) B)=0) (hOverlap : ∀ a, d 1 k a=0 → localRead (h 0 (k+1) a)=0) : ∃ ψ : A (k+1)→ₗ[ℚ] ℚ, (∀ b, ψ (dA (k+1) b)=0) ∧ ∀ z:C 0 (k+1), d 0 k z=0 → ψ (aug (k+1) z)=localRead z` (`:26-51`). Uses `GSTNativeCechStaircase.critical_relations` (`GSTNativeCechStaircase.lean:94-110`) and `GSTNativeDetectorCyclePairing.factor_through_boundary` (`:25-38`). **Output is a linear functional ψ on `A(k+1)` killing boundaries — a coclass read, i.e. a detector. Not a cycle.** `#print axioms` at `:52`. Downstream users: none.

### 1.5 Global exactness — `GSTNativeGlobalCechNormalExact.lean`
`variable (X:TopCat.{0}) {L T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m:ℕ}` (`:12`); `banks V := fun i => inside X (V i)` (`:14`), `comp D := inside X Dᶜ` (`:15`), `inside V := {σ | ∀ w, … σ w ∈ V}` (`GSTNativeTopologicalContained.lean:9-10`).
- `def NormalBank (V:L→Set X) (D:Set X) : Prop := ∀ i, ∃ e:OpenPartialHomeomorph X (T×(Fin m→ℝ)), V i⊆e.source ∧ ∀ x∈e.source, x∉D ↔ (e x).2≠0` (`:20-22`).
- `theorem tuple_model … (hV:∀ i,IsOpen (V i)) (hN:NormalBank X V D) (l:List L) (hl:l≠[]) : ∃ (s:Set (T×(Fin m→ℝ))) (e:↥(inter X V l)≃ₜs), IsOpen s ∧ ∀ x, x.val∉D ↔ (e x).val.2≠0` (`:24-31`).
- `theorem global_tuple_fill … (hN) (l) (hl) (n:ℕ) (hn:n+1 < m) : PairFill (B (banks X V) l) (GSTNativeCechActualRowProjection.D (banks X V) (comp X D) l) inf_le_left n` (`:33-39`); `global_tuple_zero` (`:41-47`).
- `theorem global_chart_closed_lift (V) (D) (hV) (hN:NormalBank X (T:=T) (m:=m) V D) (k:ℕ) (hk:k < m) (z:GSTNativeActualCechBicomplex.C (banks X V) (comp X D) 0 (k+1)) (hz:GSTNativeActualCechBicomplex.d (banks X V) (comp X D) 0 k z=0) : ∃ x:… C … 1 (k+1), h … 0 (k+1) x=z ∧ GSTNativeActualCechBicomplex.d … 1 k x=0` (`:52-67`). Same closed-lift statement as §1.2 but over an arbitrary cover with a normal bank. **Exact** = row-wise relative exactness (`graded_exact`, `GSTNativeCechTupleGrade.lean:45`; `graded_surj`, `:93`) fed into `GSTNativeCechAugmentedStaircaseAdapter.actual_closed_lift` (`:36-46`).

### 1.6 Small vanishing — `GSTNativeGlobalCechSmallVanishing.lean`
- `theorem small_relative_exact (V:L→Set X) (D:Set X) (hV:∀ i,IsOpen (V i)) (hN:NormalBank X (T:=T) (m:=m) V D) (n:ℕ) (hn:n+1 < m) (z:C (banks X V) (comp X D) 0 (n+1)) (hz:d (banks X V) (comp X D) 0 n z=0) : ∃ y:C (banks X V) (comp X D) 0 (n+2), d (banks X V) (comp X D) 0 (n+1) y=z` (`:9-21`).
- `theorem small_relative_zero … (hm:0 < m) : Function.Surjective (d (banks X V) (comp X D) 0 0)` (`:23-34`).
**Exact** = in the augmentation row (r=0) of the actual relative bicomplex, `d` is surjective in degree 0 and exact in every degree n+1 < m. Equivalently: the relative homology of the pair (cover-intersection chains, chains supported on D) vanishes below the normal dimension m.

### 1.7 Orientation cocycle — `GSTNativeGlobalOrientationCocycle.lean`
- `theorem actual_global_orientation (𝒰 : OpenCoverData X) (W : Set X) (hW : Wᶜ ∈ 𝒰.sets) (v : Set X → singularSimplices X n → ℚ) (hagree : ∀ U∈𝒰.sets, ∀ V∈𝒰.sets, ∀ σ, IsSubordinate U σ → IsSubordinate V σ → v U σ = v V σ) (hclosed : ∀ U∈𝒰.sets, ∀ σ : singularSimplices X (n+1), IsSubordinate U σ → (∑ i : Fin (n+2), (-1:ℚ)^i.val * v U (AlexanderWhitney.faceSimplex X n i σ)) = 0) (hzero : ∀ σ, IsSubordinate Wᶜ σ → v Wᶜ σ = 0) : ∃ φ : cocycles X n, (∀ U∈𝒰.sets, ∀ σ, IsSubordinate U σ → φ.val.hom (chainGenerator ℚ X n σ) = v U σ) ∧ ∀ c : Ch (TopCat.of ↥Wᶜ) n, φ.val.hom (complementChain X W n c) = 0` (`:14-35`). `cocycles X n := LinearMap.ker (ModuleCat.Hom.hom (dualShortComplex X n).g)` (`GSTNativeSingularDetectorChain.lean:93`); `IsSubordinate S σ := Set.range (mvSimplexMap σ) ⊆ S` (`HamSandwich/…/SubordinateChains.lean:37-38`). **Output: a global singular cocycle with prescribed local reads, annihilating every chain of the complement of W** — a relative cohomology class, i.e. a detector of chains supported near W. Built from `GSTNativeSmallOrientationGlue.actual_glue` (`:42-86`).

### 1.8 Orientation of normal chart changes — `GSTNativeComplexOrientationPath.lean`, `GSTNativeComplexSphereOrientation.lean`
`complex_det_path (P : Polynomial ℂ) (h0 : P.eval 0 ≠ 0) (h1 : P.eval 1 ≠ 0) : ∃ γ : Path (0:ℂ) 1, ∀ t, P.eval (γ t) ≠ 0` (`Path.lean:9-17`); `complex_matrix_path (A : Matrix I I ℂ) (hA : A.det ≠ 0) : ∃ γ : Path (0:ℂ) 1, ∀ t, (1 + (γ t) • (A-1)).det ≠ 0` (`:23-39`); `normalizedLinear A hA : C(Sphere I, Sphere I)` (`Orientation.lean:46-50`); `theorem normalizedLinear_homotopic (A) (hA) : ContinuousMap.Homotopic (ContinuousMap.id (Sphere I)) (normalizedLinear A hA)` (`:54-83`). Consequence `GSTNativeComplexSphereHomology.normalized_linear_homology_identity : (singularHomologyQ n).map (TopCat.ofHom (normalizedLinear A hA)) = 𝟙 _` (`:9-18`). Pure topology: a complex-linear chart change acts trivially on the normal sphere's rational homology, so local normal reads carry no orientation sign ambiguity. Downstream users: none.

## 2. Hypothesis inventory

**(a) Constructed from free data inside the repo (proved, no geometric input).**
- `hn : n+1 < m`, `hm : 0 < m` — the only "geometric" hypothesis. Originates in `GSTNativeFiniteLocalRelativeFill.finite_local_fill (V) (n) (hn:n+1<m) (B) (D) (hB) (hD) (c) (η) (hc) (hη) (hbd) : ∃ b, ∃ l, c = (TD V (n+1)).hom b + (TI _ (n+1)).hom l` (`GSTNativeFiniteLocalRelativeFill.lean:19-26`) — a proved theorem (relative connectivity of ℝ^m∖{0}). Discharged upstream through `GSTNativeActualLocalRelativeVanishing.actual_relative_fill` (`:18-22`), `GSTNativeContainedRelativeVanishing.contained_fill` (`:10`), barycentric subdivision and the signed prism.
- `hh`, `dd`, `hd`, `hex`, `aug_surjective`, `v0`, `vex` (for r ≥ 1) — proved algebraically (`GSTNativeDependentCechLabels.dependent_contracts/dependent_exact`, `:51`, `:64`; `GSTNativeCechAugmentedStaircaseAdapter.aug_surjective`, `:26`; `graded_surj`/`graded_exact` via `global_tuple_fill/zero`).
- `v0` and `vex` at r = 0 — `small_relative_zero` / `small_relative_exact` (`§1.6`), conditional on `NormalBank`.
- Sphere orientation: `hA : A.det ≠ 0` only (`§1.8`).
- Axiom receipts (owner): "All printed theorem axioms were standard only (propext, Classical.choice, Quot.sound), no sorryAx" (`0853-ist.md:395`); "all direct checks printed standard axioms only" (`0953-ist.md:106`); "Named theorem axiom checks standard-only, no sorryAx" (`1123-ist.md:83`). Not re-run here.

**(b) Supplied with no constructor anywhere in the repo.**
- `NormalBank X T m V D` — defined once (`GSTNativeGlobalCechNormalExact.lean:20-22`); all 13 occurrences are as hypothesis `(hN:NormalBank …)` (`git grep NormalBank`). **No constructor exists.** Owner: "Actual chart/row and global relative exactness are Lean-proven under their stated normal-cover hypotheses, not claims of arbitrary analytic chart existence." (`1123-ist.md:83`). Next step named by owner: "actual monogenic dense chart and full finite bad-locus stratification" (`:79`).
- `v : Set X → singularSimplices X n → ℚ` with `hagree`, `hclosed`, `hzero` (`GSTNativeGlobalOrientationCocycle.lean:15-19`) — the strictly coherent local reads. No constructor. Owner: "The geometric PL proof of relative overlap exactness and Čech correction to obtain strict coherence still needs to be formalized" (`0953-ist.md:106`); the paper construction of normalized disks is "paper passages until checked" (`1023-ist.md:69`).
- `𝒰 : OpenCoverData X`, `hW : Wᶜ ∈ 𝒰.sets` — never instantiated for an algebraic `V` in the cone.
- Orientation descent inputs `M, v0, vex, A, aug, dA, haSurj, haComm, haExact, localRead, hLocal, hOverlap` — the theorem is never applied; no instantiation of the augmented complex `A` or of `localRead` exists.
- The instantiation `X := (inp.analytification V).space` for a smooth projective complex scheme — never made. The cone's `X` is an arbitrary `TopCat.{0}`.
- `disk : I → (singularChainsOf X).X n`, `z : cycles X n`, `q`, `hdet` in `GSTNativeRelativeDetectorDecomposition.relative_detector_sum` (`:18-31`) — "Construction of the oriented disks and supported class is separate." (`:14-17`).

**(c) Standard conjecture in disguise.** None inside this cone. The cone asserts no surjectivity of any cycle-class map. The surjectivity lives in the target (§3) and in the G0 inputs G0-B/C/D (`GSTCanonicalGenuineFamily.lean:213-281`, graded "classical-unimplemented"), which the cone neither consumes nor discharges. Owner on the next obligation: "independently prove critical disk decomposition/normalization then true per-atom absolute cycleClass comparison" (`1123-ist.md:79`); "Absolute supported class comparison remains necessary, and canonical original-X q-source for arbitrary genuine Hodge a has NOT been proved." (`:63`).

## 3. The birth question, answered precisely

- **Space of algebraic cycles** in the target: `codimensionCycles V.X p : Submodule ℚ (AlgebraicCycle X ℚ)` with `carrier := {Z | Z.support ⊆ {x | Order.coheight x = p}}` (`GSTGeometricRealizationStage2D.lean:42-44`). **Not present anywhere in the cone.**
- **Hodge piece**: `rationalHodgeSubspace (H.hodgeBigrading p) : Submodule ℚ (RationalSingularCohomology H.analytification (2*p))` (`GSTGeometricRealizationStage2G.lean:103-109`), `RationalSingularCohomology A n := (rationalSingularCochains A).homology n` (`GSTGeometricRealizationStage2F.lean:89-99`). **Not present anywhere in the cone.**
- **Surjectivity statement**: `EveryHodgeClassIsRationalAlgebraic H := ∀ p, ∀ alpha : RationalSingularCohomology H.analytification (2 * p), alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) → ∃ Z : codimensionCycles V.X p, H.cycleClass p Z = alpha` (`GSTClassicalHodgeExactClayStatement.lean:49-54`); subspace form `BigradedBettiHodgeStatement V H := ∀ p, rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)` (`Stage2G.lean:152-157`).
- **In the cone's exact sequences neither term appears.** The complexes are `C r k` (chains of (simplex, label-list)) and `GSTNativeChartRelativeTransfer.C X n := singularChainGroup ℚ X n`. "Exact" is always: a `d`-closed (or `rowBoundary`-closed) chain is a boundary, or a closed augmentation-row chain has a closed lift (§1). This is **neither surjectivity nor injectivity of a cycle-class map**; it is a homology-vanishing statement for relative singular chains below the normal dimension.
- **The only surjectivity in the chain to the target is assumed, not proved.** `exactHodge_of_one_GST_fold_orbit (h : NativeGSTSingleFoldOrbitLaw V H) : EveryHodgeClassIsRationalAlgebraic H` (`GSTHodgeSingleHypothesisOrbitCore.lean:40-45`) via `RealizedCorrespondenceKrylovCertificate.exists_cycle (C) (hcyc : C.IsKrylovCyclic) (alpha) (halpha) : ∃ Z, H.cycleClass p Z = alpha` (`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:140-155`). The cycle Z is obtained from `AlgebraicHodgeSubspace = ⊤` (`:128-136`), which rests on `C.seedCycle : codimensionCycles V.X p` (`:59`) and `nativeOrbit_cycleClass : H.cycleClass p (C.nativeOrbit n) = (C.hodgeOrbit n).1` (`:99-110`). The seed cycle and the realized word are **fields of the hypothesised certificate**; the cone constructs neither.
- **Conclusion.** The Čech / normal-chart machinery only *excites and transports*: it proves relative singular-chain exactness (so that local normal reads glue to global detectors) and produces cocycles. It does **not** construct a native algebraic cycle on the original X for any Hodge class. Owner: "This is still a geometric construction, not proof that the supported class comparison of arbitrary supplied Hodge data is canonical." (`1053-ist.md:31`).

## 4. Dependency chain to `NativeGSTSingleFoldOrbitLaw` and the first missing link

Target: `def NativeGSTSingleFoldOrbitLaw (V) (H) : Prop := ∀ p : Nat, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic` (`GSTHodgeSingleHypothesisOrbitCore.lean:29-34`); `GSTHypothesis data := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)` (`GSTHodgeProofSpine.lean:15-16`); `canonicalGenuineFamilyOf inp := fun V => canonicalGenuineHodgeDataOf inp.analytification inp.hodgeBigrading inp.cycleClass V` (`GSTCanonicalGenuineFamily.lean:296-299`). `IsKrylovCyclic C := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤` (`KrylovFinale.lean:123-125`).

**Import-reachability: there is no chain.** `git grep "^import …"` shows: every cone file is imported only by cone files and by `GSTQuantaFluxNativeResearch.lean`; that file is imported by nothing; `GSTHodgeProofSpine.lean` imports only `GSTHodgeSingleHypothesisOrbitCore`. The one arrow between the two worlds runs the wrong way (`GSTQuantaFluxNativeResearch → GSTGlobalPulseSeparation → GSTHodgeProofSpine`). Its own header: "an import is not a proof of any paper-level geometric obligation" (`GSTQuantaFluxNativeResearch.lean:402-404`).

**Intended mathematical chain (owner's words), with the gaps marked:**
1. [PROVED, conditional on NormalBank] relative singular-chain exactness below normal dimension: `GSTNativeGlobalRelativeVanishing.actual_relative_fill` (`:49-55`), `.actual_zero_fill` (`:92-95`).
2. [PROVED, abstract] staircase lift and critical relations: `GSTNativeCechStaircase.lift_closed` (`:58`), `critical_relations` (`:94`).
3. [PROVED, never applied] `normalized_reads_descend` (`§1.4`).
4. [PROVED from supplied reads] `actual_global_orientation` (`§1.7`).
5. [GAP L1] a `NormalBank` on `(inp.analytification V).space` for the original V — no constructor.
6. [GAP L2] strictly coherent local reads `v` (`hagree`) — "still needs to be formalized" (`0953-ist.md:106`).
7. [GAP L3] "true per-atom absolute cycleClass comparison" (`1123-ist.md:79`) — from a detector read on a normal disk to a native cycle with that class. Not stated as a Lean definition anywhere.
8. [GAP L4] from cycles for each alpha to ONE seed + ONE word with cyclic orbit, before quantifying over targets.

**First missing link, exactly (closest to the cone; L1):**
```
∀ (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme),
  ∃ (T : Type) (_ : NormedAddCommGroup T) (_ : NormedSpace ℝ T) (m : ℕ) (L : Type)
    (𝒰 : L → Set (inp.analytification V).space) (D : Set (inp.analytification V).space),
    (∀ i, IsOpen (𝒰 i)) ∧ (∀ x, ∃ i, x ∈ 𝒰 i) ∧
    GSTNativeGlobalCechNormalExact.NormalBank (inp.analytification V).space 𝒰 D
```
**First missing link touching the target's vocabulary (L3+L4):** for the fixed `V` and fixed `p`, before `∀ alpha`,
```
∃ C : RealizedCorrespondenceKrylovCertificate V (canonicalGenuineFamilyOf inp V) p,
  C.seedCycle ∈ codimensionCycles V.X p ∧ C.word : RealizedCorrespondenceWord V _ p ∧
  Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤
```
where `C` must be *constructed* from `V, p` and the cone's output (charts, cover, reads), not postulated. This is literally `NativeGSTSingleFoldOrbitLaw` at `p`; the cone supplies none of its witnesses. Owner: "The remaining genuinely universal geometry is an actual same-X algebraic cut/degeneration for every nonzero prescribed detector with authenticated nonzero exchange flux, or another independently justified nonzero-class birth." (`1023-ist.md:60`). Contract: "Modus ponens is mandatory … A theorem proving G2 for one model, or a theorem with G2 as a premise, is not a proof of G2." (`target-contract.md:107-110`).

## 5. Places where a wanted cycle, class or separation is supplied under another name

| file:line | name | what it actually is |
|---|---|---|
| `GSTNativeDetectorCyclePairing.lean:79-101` | `every_detector_has_cycle` → `∃ z : LinearMap.ker d` | **singular chain cycle** representing a cohomology functional. Header: "without introducing a Hodge direction or postulating a geometric cycle … this is not yet a cycle-class comparison" (`:6-13`); "No choice of a Hodge or algebraic representative … is claimed" (`:75-78`). |
| `GSTNativeSingularDetectorChain.lean:176-184` | `actual_singular_detector` → `∃ z : cycles X n` | `cycles X n := LinearMap.ker (singular boundary)` (`:89-90`): topological cycle. |
| `GSTNativeCechOrientationDescent.lean:29` | `ψ : A (k+1) →ₗ[ℚ] ℚ` killing `range dA` | a cohomology **detector**; never shown to be evaluation on an algebraic cycle. |
| `GSTNativeGlobalOrientationCocycle.lean:20-22` | `φ : cocycles X n` annihilating `complementChain X W n c` | relative cocycle supported near W; "detector" of support, not a cycle on W. |
| `GSTNativeRelativeDetectorDecomposition.lean:20, 25, 30-31` | `z : cycles X n`, `disk : I → chains`, `hrelative : z.val = ∑ w i • disk i + complement + boundary` | decomposition of a **singular** cycle into "normal disks"; the disks are supplied, "Construction of the oriented disks and supported class is separate." (`:14-17`). |
| `GSTNativeGlobalCechSmallVanishing.lean:9-21` | `small_relative_exact` | named "exact/vanishing" but it is relative chain homology vanishing; no cohomology class, no cycle class. |
| `GSTNativeGlobalCechNormalExact.lean:17-19` docstring | "no compatibility of fictional representatives" | the compatibility replaced is topological (chart homeomorphisms), not algebraic-cycle compatibility. |
| `GSTNativeComplexSphereOrientation.lean:54` | `normalizedLinear_homotopic` | orientation of the *normal sphere* (chart changes), unrelated to orientations of algebraic subvarieties or fundamental classes. |
| `GSTHodgeSingleHypothesisOrbitCore.lean:33-34` | `∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic` | the genuine seed cycle + word; supplied only as hypothesis G1/G2. The cone never produces a `RealizedCorrespondenceKrylovCertificate`. |

No separation in the cone is inferred from a pulse; the cone's "separations" are chain-level kernel/range identities (`project_kernel`, `GSTNativeCechActualRowKernel.lean:77-86`).

## 6. GLM-PROPOSED lemma

`/home/z/projects/draft-2ed48a66-2742-4262-bbd1-6487cd30f1da/glm/lean/GLMPairC.lean` (GLM-PROPOSED, unchecked; imports `GSTHodgeProofSpine`, `GSTGeometricRealizationStage2G/F`, `GSTProjectiveOverC`; no sorry/axiom). Core law: `space_only_premise_forces_trivial_fibre (P : TopCat.{u} → Prop) (H : HodgeBigradedBettiData V) (p : ℕ) (hP : P H.analytification.space) (himp : ∀ Q : HodgeBigradedBettiData V, Q.analytification = H.analytification → P Q.analytification.space → rationalHodgeSubspace (Q.hodgeBigrading p) ≤ LinearMap.range (Q.cycleClass p)) : rationalHodgeSubspace (H.hodgeBigrading p) = ⊥`. Witness: `zeroDatum H := { H with cycleClass := fun p => 0 }`, which has the same analytification and bigrading (`rfl`) and range `⊥`. This is the Lean-exact form of "the cone cannot give birth": any consequence of the bare topological space that forced cycle-class surjectivity uniformly would force a trivial Hodge fibre.
