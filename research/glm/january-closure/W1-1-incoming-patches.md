# W1-1 — Two incoming patch families on a fixed carrier (GLM, January closure, Wave 1, worker 1)

GLM-PROPOSED. Companion Lean file: `GLMProposed/GLMJanW11.lean` (unchecked; header says so). Base: HEAD
4b21d8a4 (merges cf52e068). Astra PR5 read at b846cf3a. Mathlib names checked against the v4.33.0-rc2 tarball.

Result in one paragraph. The two incoming families exist on ANY commutative ring carrying three
pairwise-coprime ideals (GLMJanW11 `coprime_marks_jets`, `coprime_marks_exact_interaction`), which
specialises to the affine chart ring of the honest scheme X (`original_chart_exact_interaction`).
The pinned carrier (`ev : Fin 3 → R →+* K`, one common section `c`) is a special case
(`exact_interaction_via_coprime`). Coprimality of the marks is also NECESSARY
(`marks_coprime_of_jets`): the pinned f = (1,0,1), g = (0,1,1) cannot exist at any positive order at two
marks whose closures meet inside the carrier. That is the precise blocking definition; it is not paid.

## (a) Pinned definitions and signatures

`GSTNativeCenteredPatchBirth.lean` (namespace `GSTNativeCenteredPatchBirth`, `variable {R K : Type*} [CommRing R] [Field K]`, :9):

```lean
def sectionAt (H f g a b : R) : R := H+a*f+b*g+a*b*f*g                      -- :11
def centered (H f g a b : R) : R :=
  sectionAt H f g a b - sectionAt H f g a 0 -
    sectionAt H f g 0 b + sectionAt H f g 0 0                                -- :12-14
theorem centered_eq (H f g a b : R) : centered H f g a b = a*b*f*g           -- :16
theorem incoming_left (P : Ideal R) (m : Nat) (H f g a b : R)
    (hf : f-1 ∈ P^m) (hg : g ∈ P^m) :
    sectionAt H f g a b - (H+a) ∈ P^m                                         -- :20-22
theorem incoming_right (P : Ideal R) (m : Nat) (H f g a b : R)
    (hf : f ∈ P^m) (hg : g-1 ∈ P^m) :
    sectionAt H f g a b - (H+b) ∈ P^m                                         -- :32-34
theorem interior (P : Ideal R) (m : Nat) (H f g a b : R)
    (hf : f-1 ∈ P^m) (hg : g-1 ∈ P^m) :
    sectionAt H f g a b - (H+a+b+a*b) ∈ P^m                                   -- :39-41
theorem exact_interaction (ev : Fin 3 → R →+* K) (c : K →+* R)
    (hc : ∀ i x, ev i (c x)=x)
    (hsep : ∀ i j, i≠j → ∃ v:R, ev i v≠ev j v)
    (m : Nat) :
    ∃ f g:R, ∀ H a b:R,
      sectionAt H f g a b-(H+a) ∈ (RingHom.ker (ev 0))^m ∧
      sectionAt H f g a b-(H+b) ∈ (RingHom.ker (ev 1))^m ∧
      sectionAt H f g a b-(H+a+b+a*b) ∈ (RingHom.ker (ev 2))^m := by        -- :56-63
def sevenReturn (H f g : R) : R := 4*centered H f g 2 1 + 3*centered H f g 1 2  -- :73-74
theorem sevenReturn_eq (H f g : R) : sevenReturn H f g = 14*f*g              -- :76
theorem sevenReturn_jets (ev : Fin 3 → R →+* K) (c : K →+* R)
    (hc : ∀ i x,ev i (c x)=x) (hsep : ∀ i j,i≠j→∃ v:R,ev i v≠ev j v) (m : Nat) :
    ∃ f g:R, ∀ H:R,
      sevenReturn H f g ∈ (RingHom.ker (ev 0))^m ∧
      sevenReturn H f g ∈ (RingHom.ker (ev 1))^m ∧
      sevenReturn H f g - 14 ∈ (RingHom.ker (ev 2))^m                        -- :81-88
```

The marks are built by the two imported files. Marks L, R, C are `ev 0`, `ev 1`, `ev 2`; the ideal at a
mark is `RingHom.ker (ev i)`; the prescribed values are `(fun i=>if i=1 then 0 else 1)` for f (:65, :90)
and `(fun i=>if i=0 then 0 else 1)` for g (:66, :91), i.e. f = (1,0,1), g = (0,1,1) at (L,R,C).

`GSTNativeMarkedFiniteJet.lean`:
```lean
def wave (m:ℕ) (u:R) : R := 1-(1-u^m)^m                                       -- :9
theorem exact_jets (P:I→Ideal R) (m:ℕ) (u f:I→R)
    (hdiag:∀ i,u i-1∈P i) (hcross:∀ i j,i≠j→u i∈P j) :
    ∃ F:R,∀ i,F-f i∈(P i)^m                                                   -- :30-32
theorem exact_evaluated_jets {K:Type*} [Field K] (ev:I→R→+*K) (c:K→+*R)
    (hc:∀ i x,ev i (c x)=x) (hsep:∀ i j,i≠j→∃ v:R,ev i v≠ev j v) (m:ℕ) (f:I→R) :
    ∃ F:R,∀ i,F-f i∈(RingHom.ker (ev i))^m                                    -- :49-52
```
`GSTNativeMarkedFirstJet.lean`:
```lean
theorem normalized_separators (ev:I→R→+*K) (c:K→+*R) (hc:∀ i x,ev i (c x)=x)
    (hsep:∀ i j,i≠j→∃ v:R,ev i v≠ev j v) :
    ∃ u:I→R,(∀ i,ev i (u i)=1)∧(∀ i j,i≠j→ev j (u i)=0)                      -- :53-55
      -- separator: w := (v-c (ev j v))*c ((ev i v-ev j v)⁻¹)                 -- :62
```
`GSTNativeWaveIIExteriorBirth.lean` (`import waves.GSTNCohomology`):
```lean
def W (r t i : Nat) : Int := GSTNCohomology.waveIIAmplitude (4^t*r) (2*i)      -- :6
def mixed (a b t i : Nat) : Int := W (a+9*b) t i - W a t i - W (9*b) t i      -- :7
def exterior (t i : Nat) : Int := 4 * mixed 2 1 t i + 3 * mixed 1 2 t i       -- :8
theorem exterior_birth : (exterior 2 0, exterior 2 1, exterior 2 2) = (0,0,4) -- :13
def exteriorShift (j t i : Nat) : Int :=
    4*(W (3^(2*j)*11) t i - W (3^(2*j)*2) t i - W (3^(2*j)*9) t i) +
    3*(W (3^(2*j)*19) t i - W (3^(2*j)*1) t i - W (3^(2*j)*18) t i)           -- :54-56
theorem translated_exterior_all (j t i : Nat) (ht : t ≤ 2) :
    exteriorShift j t i = if t=2 ∧ i=j+2 then 4 else 0                        -- :81-82
```
with `waveIIAmplitude R p = (R/3^p % 3 : ℤ) - (R/3^(p+1) % 3 : ℤ)` (`waves/GSTNCohomology.lean:104-105`).

## (b) What the "original X" is, and the carrier type

In the three jet files there is NO scheme. The carrier is an abstract ring:

```lean
variable {R K : Type*} [CommRing R] [Field K]      -- GSTNativeCenteredPatchBirth.lean:9
```

`R` is a `CommRing`; the marks are kernels of three ring homomorphisms `ev i : R →+* K` into one field, each
split by ONE common section `c : K →+* R`. `git grep exact_interaction|sevenReturn_jets` finds no use outside
the module itself: the pinned theorem is never instantiated at a scheme anywhere in the tree.

The original projective carrier is defined elsewhere (all at HEAD):

```lean
abbrev embeddedU (X : Scheme.{u}) (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) (a : MvPolynomial σ K) :=
  e ⁻¹ᵁ (Proj.basicOpen (grade (σ:=σ) (K:=K)) a)                              -- GSTNativeEmbeddedLinearAxisPencil.lean:16-17
abbrev embeddedA (X : Scheme.{u}) (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) (a : MvPolynomial σ K) :=
  Γ(X, embeddedU X e a)                                                        -- :18-19
noncomputable def actualChartMap (X : Scheme.{u}) (e : X ⟶ Proj (grade (σ:=σ) (K:=K)))
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) : Chart a →+* embeddedA X e a -- :21-23
def chartPrime (x : U) : Ideal Γ(X,U) := (hU.primeIdealOf x).asIdeal            -- GSTNativeActualPrimeBank.lean:20
```

So on the honest X the carrier ring is `embeddedA X e axis : Type u`, a `CommRing`, and the mark of a point
`x : ↥(embeddedU X e axis)` is `chartPrime hU x`. Astra's masks live on the same ring
(`GSTAstraProjection.lean:100-102`, `:249-250`).

## (c) Patch-to-section maps and what they preserve

| map | statement | preserves |
|---|---|---|
| `actualChartMap X e a ha : Chart a →+* embeddedA X e a`, surjective for closed `e` (`GSTNativeEmbeddedLinearAxisPencil.lean:27-34`) | ring hom from the degree-zero localisation `p/a^N` to `Γ(X,U)` | ring structure; vanishing at a prime (`GSTNativeNormalizedGenerator.lean:50 actual_frac_mem_prime_iff`) |
| `actualFrac X e a ha d g hg := actualChartMap X e a ha (frac a ha d g hg)` (:36-39) | degree-d homogeneous form ↦ chart function | degree `d` (one map per degree); `frac_val`: value `= p * (invAxis a)^d` (`GSTNativeLinearAxisChart.lean:22-24`) |
| `actual_homogeneous_family` (`GSTNativeHomogeneousCutGeneration.lean:24-39`) | `∀ N ≥ N₀ ∃ P : ι → MvPolynomial σ K, (∀ i, (P i).IsHomogeneous N) ∧ ∀ i, actualFrac … N (P i) (hP i) = v i` | any finite family of chart functions lifts to ONE common degree |
| `actual_homogeneous_local_cut` (:49-68) | `J.map (algebraMap _ (Localization.AtPrime P)) = maximalIdeal …`, `Module.length … = 1` | length one of the cut at its generic prime |
| `homogeneous_masks` (Astra branch only, `GSTAstraProjection.lean:255-319`) | `closure {y ∈ globalCut e G ∧ y ∈ embeddedU X e a ∧ (∑ b ∈ T, H b) ∉ (e y).asHomogeneousIdeal} = ⋃ b ∈ T, closure ({x b} : Set X)` | support as CLOSED SETS; no multiplicity, no class |

GLM-PROPOSED derived equation (not yet in Lean). With `ρ := (actualChartMap X e axis haxis).comp (chartEval axis haxis)`,
which is a ring homomorphism `MvPolynomial σ K →+* embeddedA X e axis`, and homogeneous lifts `P_H, P_f, P_g, P_a, P_b`
of degree `N` of `H, f, g, a, b` (from `actual_homogeneous_family`), the single homogeneous form of degree `4*N`

```
P_H * axis^(3*N) + P_a * P_f * axis^(2*N) + P_b * P_g * axis^(2*N) + P_a * P_b * P_f * P_g
```

has `actualFrac … (4*N) = sectionAt H f g a b`, by `frac_val` (`value = p * (invAxis a)^d`) and
`chartEval_homogeneous` (`GSTNativeLinearAxisChart.lean:61-63`). The two incoming families are the two summands
`P_H * axis^(3N) + P_a * P_f * axis^(2N)` and `P_H * axis^(3N) + P_b * P_g * axis^(2N)`. Formalising this needs
`frac (a ha) N p * frac (a ha) N q = frac (a ha) (2*N) (p*q)` (a `HomogeneousLocalization.val_injective` step).
In `GLMJanW11.lean` the homomorphism part is proved: `sectionAt_map`, `centered_map`, `sevenReturn_map`,
`coprime_marks_interaction_map` (images under any `φ : R →+* S` are families for the image marks `(M i).map φ`),
`jets_transport`, `transported_interaction` (localisation / extension of evaluations).

## (d) Arithmetic of the two families at the smallest instance (exact Python, `/tmp/janw11/arith.py`)

Carrier `ℚ[x]`, marks `L = 0, R = 1, C = 2`, `ev i p = p(i)`, `c = const`, separators exactly as in
`normalized_separators` with `v = x`: `u₀ = 1 - 3x/2 + x²/2`, `u₁ = 2x - x²`, `u₂ = -x/2 + x²/2` (values
(1,0,0),(0,1,0),(0,0,1)). `wave m u = 1 - (1-u^m)^m`; `f = wave(u₀) + wave(u₂)`, `g = wave(u₁) + wave(u₂)`.
Membership in `P^m` = divisibility by `x^m`, `(x-1)^m`, `(x-2)^m`. Baseline `H = 1 + 3x` (so `H(L),H(R),H(C) = 1,4,7`).

| m | deg f = deg g | `f-1∈P_L^m`, `f∈P_R^m`, `f-1∈P_C^m` | `g∈P_L^m`, `g-1∈P_R^m`, `g-1∈P_C^m` | (a,b) | values at (L,R,C) | all three jet memberships |
|---|---|---|---|---|---|---|
| 1 | 2 | T,T,T | T,T,T | (2,1) | (3,5,12) | T,T,T |
| 1 | 2 | | | (1,2) | (2,6,12) | T,T,T |
| 1 | 2 | | | (2,0) | (3,4,9) | T,T,T |
| 1 | 2 | | | (0,1) | (1,5,8) | T,T,T |
| 1 | 2 | | | (0,0) | (1,4,7) | T,T,T |
| 1 | 2 | | | (5,7) | (6,11,54) | T,T,T |
| 2 | 8 | T,T,T | T,T,T | all six | same as m = 1 | T,T,T |
| 3 | 18 | T,T,T | T,T,T | all six | same as m = 1 | T,T,T |

These read exactly `H+a`, `H+b`, `H+a+b+ab` at L, R, C (e.g. (2,1): `1+2`, `4+1`, `7+2+1+2`), as `incoming_left`,
`incoming_right`, `interior` claim. Also recomputed: the L-jet is independent of b and the R-jet of a (all
`a,a' ∈ {0,1,3,5}`, `b,b' ∈ {0,1,3}`); `centered(2,1) = 2fg`, `centered(1,2) = 2fg`; `sevenReturn = 14fg`;
`sevenReturn ∈ P_L^m ∩ P_R^m`; `sevenReturn - 14 ∈ P_C^m`; values (0,0,14). The a-jet independence is the
statement `sectionAt H f g a b - sectionAt H f g a b' ∈ P^m` (`left_jet_independent_of_b`).

Mask ledger of the 23:53 note (select L when a>0, R when b>0, C only when both positive):
`4·Δ₂₁ + 3·Δ₁₂` gives coefficients `(L,R,C) = (0,0,7)`; the six-term exterior has coefficient sum `-7`, the
seven-term `0` (`W(0) = 0`). Wave-II side, replicating `W, mixed, exterior, exteriorShift` literally:
`16R` base-9 digits (low-first) `1 ↦ 7,1`, `18 ↦ 0,5,3`, `19 ↦ 7,6,3`, `2 ↦ 5,3`, `9 ↦ 0,7,1`, `11 ↦ 5,1,2`;
`mixed 1 2 2 = (0,-4,0)`, `mixed 2 1 2 = (0,3,1)`; `exterior 0 = exterior 1 = (0,0,0)`, `exterior 2 = (0,0,4)`;
`exteriorShift j t i = 4` iff `t = 2 ∧ i = j+2`, else 0, for all `j ≤ 4, t ≤ 2, i < 12`. Every Lean claim agrees.

## (e) What is missing for a general smooth projective X

| # | missing item (exact type) | repo | Mathlib v4.33.0-rc2 | verdict |
|---|---|---|---|---|
| 1 | three distinct grade-p points `x : Fin 3 → X`, `∀ i, Order.coheight (x i) = p` | INPUT of `finite_branch_bank` (`GSTAstraProjection.lean:338-339`) and of `actual_projection_equation_bank` (`GSTNativeProjectionEquationBank.lean:25-26`); constructed nowhere (`git grep` finds no producer) | no | nowhere |
| 2 | one affine chart containing them | `actual_bank_common_axis` (`GSTNativeEmbeddedLinearAxisPencil.lean:70-78`, needs `[Infinite K] [Finite B]`) | – | repo |
| 3 | pairwise coprimality `∀ i j, i ≠ j → IsCoprime (chartPrime hU (x i)) (chartPrime hU (x j))` | NOT implied: `actual_projective_common_prime_bank` gives only `¬ P j ≤ P i` (`GSTNativeActualPrimeBank.lean:80`) | `Ideal.isCoprime_of_isMaximal` (`RingTheory/Ideal/Operations.lean:725`) covers closed points only | necessary and sufficient (`separators_of_coprime`, `marks_coprime_of_jets`); automatic for p = dim X; nowhere for 0 < p < dim X |
| 4 | `ev : Fin 3 → A →+* K`, `c : K →+* A`, `hc` | never built for a scheme; with `c = nativeAffineScalar f U` (`GSTNativeSchemeLocalUnitPulse.lean:36-37`) `hc` says the marks are K-rational points | – | replaced by #3 (`coprime_marks_exact_interaction`) |
| 5 | homogeneous lifts of H, f, g, a, b at one degree | `actual_homogeneous_family` (`GSTNativeHomogeneousCutGeneration.lean:24-39`) | – | repo; single degree-4N form is GLM-PROPOSED (c) |
| 6 | sections ↦ codim-p cycle with multiplicities and `cl` | `homogeneous_masks` (Astra branch only) gives closed sets | `AlgebraicCycle X R` abbrev only (`AlgebraicGeometry/AlgebraicCycle/Basic.lean:44`); no cycle-class map | nowhere |
| 7 | ticket α and detector q on `cl` of that cycle | only the downstream bridge `actual_q_hit_iff_atom_hit` (`GSTNativeActualQFSL.lean:72`) | – | nowhere (workers 3, 5) |

Precise failed mechanism (checked). (i) Pinned carrier. `hc : ∀ i x, ev i (c x) = x` with a single `c` and
`hsep` force `IsCoprime (ker (ev i)) (ker (ev j))` for `i ≠ j` (`GLMJanW11.eval_kernels_coprime`: the separator
`w = (v - c (ev j v)) * c ((ev i v - ev j v)⁻¹)` has `ev i w = 1`, `ev j w = 0`, so `1 = (1 - w) + w`). An honest
X over K without three K-rational points in one chart admits no such `ev`, `c`. (ii) Marks that meet. If
`f - 1 ∈ P^m` and `f ∈ Q^m` with `m ≠ 0` then `IsCoprime P Q` (`coprime_of_jet_contrast_pow`); so for grade-p
branches L, R with a common specialisation inside the chart the pinned `f` does not exist to any order.
Smallest witness: `R = ℚ[x,y]/(xy)`, `P = (x)`, `Q = (y)`, `P + Q = (x,y) ≠ R`; `f ∈ Q` means `f = y·h`, and
`f ≡ 1 mod P` would give `y·h = 1` in `R/(x) ≅ ℚ[y]`, impossible. For the original X this is exactly item #3:
coprimality of chart primes means the closures of L, R, C are pairwise disjoint inside `embeddedU X e axis`
(they may still meet on `X \ embeddedU X e axis`). The repo supplies incomparability only; the existence of three
such grade-p points on an arbitrary smooth projective X is a genuine geometric input and is not available.

## GLMJanW11.lean (GLM-PROPOSED, unchecked, no sorry)

Imports `GSTNativeCenteredPatchBirth` and `GSTNativeActualPrimeBank` (both at HEAD). Theorems:
`separators_of_coprime`, `coprime_marks_jets` (six exact memberships `f-1∈(M 0)^m, f∈(M 1)^m, f-1∈(M 2)^m`,
`g∈(M 0)^m, g-1∈(M 1)^m, g-1∈(M 2)^m`), `coprime_marks_exact_interaction`, `coprime_marks_sevenReturn_jets`,
`eval_kernels_coprime`, `exact_interaction_via_coprime`, `coprime_of_jet_contrast(_pow)`, `marks_coprime_of_jets`,
`coprime_of_distinct_maximal`, `leftFamily`, `rightFamily`, `sectionAt_left/right/decompose`,
`left_jet_independent_of_b`, `right_jet_independent_of_a`, `interior_interaction`
(`sectionAt H f g a b - (sectionAt H f g a 0 + sectionAt H f g 0 b - H) - a * b ∈ P ^ m`), `sectionAt_congr`,
`sectionAt_map`, `centered_map`, `sevenReturn_map`, `coprime_marks_interaction_map`, `jets_transport`,
`transported_interaction`, `original_chart_exact_interaction` (carrier `embeddedA X e axis`), with
`#print axioms` for each. It is not a root of `GLMProposedLib` (`lakefile.toml:2418-2425`); the lakefile was not
edited. Mathlib facts used and located: `IsCoprime` for ideals is the root `IsCoprime` through
`IdemCommSemiring (Ideal R)` (`Operations.lean:976`); `Ideal.isCoprime_iff_exists` (:732), `Ideal.pow_le_self`
(:358), `Ideal.Quotient.eq_zero_iff_mem` (`Ideal/Quotient/Defs.lean:111`), `Ideal.mem_map_of_mem`,
`Ideal.map_pow`, `Ideal.le_comap_pow` (`Ideal/Maps.lean:70, 669, 693`), `RingHom.mem_ker`, `RingHom.comap_ker`.
