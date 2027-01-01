# W07 (A.7) — q of the full signed push and all residual components (GLM worker 07, 2027-01-01)

Pins: DOT `c928fd72` (0953 §1-3, 0923 §2); owner files byte-identical at HEAD `3be37040` and the DOT pin (line
numbers stable). Mathlib pin `v4.33.0-rc2` (`research/pin/mathlib-51e6992/AlgebraicCycle_Basic.lean`). Arithmetic
checks: `python3 -I /tmp/w07_check/check_w07.py` (checks, not proofs). No Lean was run.
Labels: OWNER (file:line) / GLM-PROVED / GLM-PROPOSED (unchecked) / GLM-INFERENCE (paper) / OPEN.

## 0. Verdict

1. The detector read of any pushed cycle is a signed sum of component reads; this is linearity of `q` and of
   `H.cycleClass p` over the owner's point presentation (`packet_roundtrip`, `linearMap_realizeFiniteCodimensionPresentation`).
   For the full product-phase push the identity is `q(cl π_*M^p) = (−1)^p Σ_W λ_W q(cl [W])`, `W` running over the
   codim-p points of `X` over which `E^p` has a generically finite component, `λ_W = Σ_{V↦W} mult_V(E^p)[C(V):C(W)]`.
2. Mixed law: no uncontrolled residual. The push is `(−1)^{p−1}(2^p[Z] + Σ_{nonshared}[W])`; the non-shared
   components do NOT vanish, they CANCEL against the endpoint coefficients of the shared ones through the ambient
   constraint `q([Y_i]) = d^p∫αH^p = 0`. Bank-blind ⟹ full push blind (Theorem M, no genericity needed).
3. Lower-grade full push: YES, an uncontrolled residual exists — the baseline Segre cycle `s_{p−c}(N_{C/X})∩[C]`,
   whose components are codim-(p−c) subvarieties of the carrier, not bank primes. Examples E1 (p=2, c=1, degenerate)
   and E2 (p=3, c=2, genuine exceptional divisor): full push read 2, every bank read 0.
4. Consequence: an uncontrolled residual is not a failure of the January target — it is itself a residual hit; it only
   breaks range/navigation claims that attribute the read to a prescribed bank.
5. Owner Lean: no blow-up push-forward is constructed anywhere. The cycle push exists for any quasi-compact
   morphism (Mathlib `AlgebraicCycle.map`, used by `shiftedPushforward`); `smoothProjectiveNativePushforward` is for
   endomorphisms only; `proper_blowup_mixed_push` takes `push` as a hypothesis.

## 1. Target statement (owner types)

| data | exact owner type | file:line |
|---|---|---|
| detector law | `def QFSL : Prop := ∀ (p) (q : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ) (a), a ∈ rationalHodgeSubspace (H.hodgeBigrading p) → q a ≠ 0 → ∃ Z ∈ pulseSet V p, q (H.cycleClass p Z) ≠ 0` | GSTNativeActualQFSL.lean:42-46 |
| separator | `separating_read (W : Submodule ℚ M) (x : M) (hx : x ∉ W) : ∃ q : M →ₗ[ℚ] ℚ, (∀ w ∈ W, q w = 0) ∧ q x ≠ 0` | :16-36 |
| atom iff | `actual_q_hit_iff_atom_hit (p) (q) : (∃ Z ∈ pulseSet V p, q (H.cycleClass p Z) ≠ 0) ↔ ∃ x : CodimensionPoint V.X p, q (H.cycleClass p (codimensionPointCycle V.X p x)) ≠ 0` | :72-92 |
| cycle group | `codimensionCycles (X) (p) : Submodule ℚ (AlgebraicCycle X ℚ)`, carrier `{Z | Z.support ⊆ {x | Order.coheight x = p}}` | GSTGeometricRealizationStage2D.lean:42-44 |
| atom / presentation / realization | `codimensionPointCycle X p x : codimensionCycles X p`; `FiniteCodimensionPresentation X p := CodimensionPoint X p →₀ ℚ`; `realizeFiniteCodimensionPresentation X p φ := φ.sum fun x q => q • codimensionPointCycle X p x` | GSTNativeCodimensionCyclePresentation.lean:37-47, 51, 57-61 |
| class of a realized presentation | `linearMap_realizeFiniteCodimensionPresentation (cl : codimensionCycles X p →ₗ[ℚ] Coh) (φ) : cl (realizeFiniteCodimensionPresentation X p φ) = φ.sum (fun x q => q • cl (codimensionPointCycle X p x))` | :135-143 |
| every native cycle is a presentation | `packet_roundtrip (p) (Z) : realizeFiniteCodimensionPresentation V.X p (presentationOfNativeCycle V.X p Z) = Z`; `presentationOfNativeCycle X p Z := Finsupp.ofSupportFinite (fun x => Z.1 x.1) _` | GSTNativeActualPulseRange.lean:35-36; GSTCompactNativeCyclePresentation.lean:35-47 |
| stalk read | `pointRead x : codimensionCycles X p →ₗ[ℚ] ℚ`, `pointRead x Z = Z.1 x.1` | GSTNativeStalkPacket.lean:16-19 |
| cycle push (any qc map) | Mathlib `map [QuasiCompact f] {N} [DecidableEq N] (wx : X → N) (wy : Y → N) (c : AlgebraicCycle X R) : AlgebraicCycle Y R := Function.locallyFinsupp.map f (Nat.cast <| mapCoeff f wx wy ·) f.isSpectralMap c`; `mapCoeff f wx wy x := if wx x = wy (f.base x) then f.residueDegree x else 0` | AlgebraicCycle_Basic.lean:69-71, 55-56 |
| owner wrapper | `shiftedPushforward (f : X ⟶ Y) [QuasiCompact f] (d p) : codimensionCycles X (d + p) → AlgebraicCycle Y ℚ`; `shiftedPushforward_support : … ⊆ {y | (Order.coheight y).toNat = p}` | GSTClassicalHodgeShiftedCyclePushforward.lean:112-117, 128-136 |
| push of a signed bank | `actual_return_eval (f) (hf : IsSpectralMap f) (ω) (x : I × G → X) (hx : Injective x) (w) (y) : locallyFinsupp.map f ω hf (signedBank x w) y = ∑ t, if f (x t) = y then w t * ω (x t) else 0` | GSTNativePhaseReturnCore.lean:54-59 |
| zero-sum rows vanish | `actual_phase_return_zero … (hdest : ∀ i g, f (x (i,g)) = dest i) (hdeg : ∀ i g, ω (x (i,g)) = d i) (hw : ∀ i, ∑ g, w (i,g) = 0) : locallyFinsupp.map f ω hf (signedBank x w) = 0`; Mathlib specialisation with `[QuasiCompact f]`, `q : AlgebraicCycle Y ℚ →+ ℚ` | :89-95; GSTNativePhaseReturnFirewall.lean:26-38, 40-57 |
| endomorphism push | `smoothProjectiveNativePushforward (V) (f : V.X ⟶ V.X) (p) : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X p := (realizePushforwardPresentation f p).comp (presentationOfNativeCycleLinear V.X p)` | GSTClassicalHodgeProjectivePointTransport.lean:188-194 |
| abstract blow-up law | `proper_blowup_mixed_push (pull : A →+* B) (push : B →+ A) (hProjection : ∀ a b, push (pull a * b) = a * push b) (source center sign : A) (exceptional : B) (c) (hExceptional : push (exceptional^c) = sign*center) : push (pull source * exceptional^c) = sign * (source*center)` | GSTUniversalResolvedSupportHodge.lean:2638-2648 |
| blow-up Gysin | `structure SchemeBlowupGysin (B C T) (HB HC HT) (c p)` with fields `native betti readout cycleClass_natural readout_hodge reconstruct` (all supplied) | GSTUniversalChowRetractToTarget.lean:447-480, docstring :418-421 |

**Where is a push-forward of a cycle along a proper map defined?** Not in
`GSTClassicalHodgeAnalytificationFunctoriality.lean`: it defines only `ComplexSchemeEndomorphism`,
`transportedPointMap`, `AnalyticEndomorphism`, `EndomorphismAnalytification` (:36-165); its only match for
"pushforward/Gysin/proper" is the word "property" (:105), and `smoothProjectiveNativePushforward` is not there.
The constructed pushes in owner Lean are Mathlib `map` (via `shiftedPushforward` and `actual_return_eval`) and
`smoothProjectiveNativePushforward` (endomorphisms only); the two blow-up-named items take the push as a hypothesis
(`proper_blowup_mixed_push`) or as supplied fields (`SchemeBlowupGysin`). **No blow-up push-forward exists in
the owner's Lean**: `IsBlowup`/`BlowingUp`/`AffineBlowup` occur in no owner file; `proper_blowup_mixed_push` has
`push` as a hypothesis; `SchemeBlowupGysin.native` is a supplied field and its docstring says the declarations
"do NOT construct the blowup in Mathlib". The next definition that would have to exist (rule 5):
`π : B → V.X` with `[QuasiCompact π]` and a term of `codimensionCycles B p` for `E_J^p` (OPEN, see §5).

## 2. (a) The full signed push identity (GLM-INFERENCE)

Setting (DOT 0923 §2): `X` smooth projective of dim `n ≥ 2p`, `H` ample, `α` a rational (p,p) class with
`α·H = 0`, `q(x) = ∫_X α ∪ x` on `H^{2p}(X)`, so `q(H ∪ β) = 0` for every `β`. `π : B → X` proper birational
(normalized blow-up of an ideal `J`), `E = E_J` its exceptional Cartier divisor, `D = dH`, `M := π*D − E`.

**Theorem A.** With `cl := H.cycleClass p` and all pushes of cycles along `π`:
* (A1) `π_*(M^p∩[B]) = Σ_{k=0}^p C(p,k)(−1)^{p−k} D^k ∩ π_*(E^{p−k}∩[B])` (projection formula, `k=p` term `= D^p∩[X]`).
* (A2) For each `j ≤ p`: `π_*(E^j∩[B]) = Σ_{W ∈ Ξ_j} λ_{j,W}[W]`, `Ξ_j` = points of `X` of coheight `j`,
  `λ_{j,W} = Σ_{V ↦ W} mult_V(E^j)·[C(V):C(W)]` over the components `V` of `E^j∩[B]` of dim `n−j` with
  `π(V)` has generic point `W`; components with `dim π(V) < dim V` contribute `0` (they are contracted).
* (A3) Component list of the full push. (S) strict transform: `D^p∩[X]`, the complete cut `Y_L` of the `p`
  sections cutting a generic `P^p ⊂ P^{2p}`, with all its prime components and multiplicities; it enters only
  through `π_*M^p`, never through `π_*E^p` (which is supported on `V(J)`). (M) mixed: `D^k∩π_*E^{p−k}`,
  `1 ≤ k ≤ p−1`, supported on `V(J)`, codim-p on `X`; each is `q`-blind as a whole (`q(D^k∩β) = 0`), while its
  prime components may be seen. (E) exceptional: `π_*E^p = Σ_W λ_{p,W}[W]`, supported on `V(J)`.
* (A4) `q(cl π_*M^p) = Σ_k C(p,k)(−1)^{p−k} q(D^k ∩ π_*E^{p−k})`, and since `α·H = 0`,
  `Q(J) := q(cl π_*M^p) = (−1)^p · Σ_W λ_{p,W} · q(cl [W])`.
* For a product `J = J₁J₂` on a common principalization `ρ : W → X` (`J_iO_W = O_W(−E_i)`, `E = E₁+E₂`):
  `λ_{p,W} = Σ_{a=0}^p C(p,a) λ^{(a)}_W`, `λ^{(a)}_W` the coefficient of `[W]` in `ρ_*(E₁^aE₂^{p−a})`.

*Proof.* (A1) `M^p = Σ_k C(p,k)(D^p-k pulled) (−E)^{p−k}` and `π_*(π*D^k·β) = D^k∩π_*β` (projection formula).
(A2) definition of the push-forward of cycles along a proper map (generic degree; Fulton 1.4, 4.1). (A3) is the
expansion. (A4): `cl` is a field of `HodgeBigradedBettiData` (GSTGeometricRealizationStage2G.lean:126-137), a
linear map, and `q` is linear; so `q(cl Σ_W λ_W[W]) = Σ_W λ_W q(cl[W])`, and `q(D^k∩γ) = ∫α D^k γ = 0` for `k ≥ 1`. ∎

Lean form of (A2)+(A4). If `γ = realizeFiniteCodimensionPresentation B p (∑ i, w i • single (x i))` with
`x i : CodimensionPoint B p` and `π (x i)` of coheight `p` for the contributing `i`, then OWNER
`actual_return_eval` gives `π_*γ (W) = Σ_{i, π(x i)=W} w i · π.residueDegree (x i)` (contracted `x i` give
`mapCoeff = 0`), and OWNER `packet_roundtrip` + `linearMap_realizeFiniteCodimensionPresentation` give
`q (H.cycleClass p Z) = Σ_W Z(W) • q (H.cycleClass p (codimensionPointCycle V.X p W))` for every native `Z`.
The owner's `actual_phase_return_zero` is the cancellation instance of (A2): a bank whose rows share image and
residue degree with zero row weight pushes to `0`. What is NOT owner Lean: `E_J^p∩[B]` as such a finite bank (the
component decomposition of the exceptional power) and the compatibility `cl_X ∘ π_* = π_* ∘ cl_B` (cohomological
Gysin), which DOT uses to identify `q(π_*M^p)` with the rank-one action `a_*b^*(x) = d_g^p(∫xH^p)·π_*M^p` (0953 §1);
in owner Lean it is only a supplied field (`SchemeBlowupGysin.cycleClass_natural`, `GeometricPushforwardNaturality.naturality`,
GSTClassicalHodgePrimitivePushforwardNaturality.lean:47-58). The read `q(cl π_*γ)` itself needs neither.

## 3. (b) Residual components of the mixed product (GLM-INFERENCE)

`Y_i = V(J_i)`, `i = 1,2`, pure codim `p`, cut by `p` sections of `|D|` (so `cl [Y_i] = D^p` and `q(cl[Y_i]) = 0`).
`ρ : W → X` a common principalization. Shared components `S := {W : W component of both}`; `N_i` = components
of `Y_i` only. Write `e_i(W) := (−1)^{p−1}·coeff_W ρ_*(E_i^p) ≥ 0` (Hilbert–Samuel multiplicity of `J_i` at `η_W`,
DOT 0923 §2) and `e_{12}(W) := (−1)^{p−1}·coeff_W ρ_*((E₁+E₂)^p) = Σ_a C(p,a) μ_a(W)`, `μ_a(W) ≥ 0` mixed
multiplicities.

**Theorem M (component list, no genericity assumption).**
1. `ρ_*(E₁^aE₂^{p−a})` (`1 ≤ a ≤ p−1`) is supported on `S` only.
2. `e_{12}(W) = e_1(W)` for `W ∈ N₁`, `= e_2(W)` for `W ∈ N₂`; `e_{12} − e_1 − e_2 = Σ_{a=1}^{p−1}C(p,a)μ_a ≥ 0` on `S`.
3. Hence `ρ_*((E₁+E₂)^p) = (−1)^{p−1}[ 2^p·Σ_{W∈S}[W] + Σ_{N₁}e_1(W)[W] + Σ_{N₂}e_2(W)[W] ]` in the
   generically reduced case (`e_i = μ_a = 1` on `S`), and
   `Q(J₁J₂) = −[ Σ_S e_{12}(W)q_W + Σ_{N₁}e_1(W)q_W + Σ_{N₂}e_2(W)q_W ]` with `q_W := q(cl[W])`.
4. Ambient constraints: `Σ_S e_1(W)q_W + Σ_{N₁}e_1(W)q_W = q(cl[Y₁]) = 0`, likewise for `Y₂`. Therefore
   `Q(J₁J₂) = Q(J₁J₂) − Q(J₁) − Q(J₂) = − Σ_{W∈S} (e_{12} − e_1 − e_2)(W) · q_W`, and in the reduced case
   `= −(2^p − 2) Σ_{W∈S} q_W` (DOT 0923 §2).

*Proof.* (1) Let `V` be a component of `E₁^aE₂^{p−a}∩[W]` with `dim ρ(V) = dim V = n−p`. Its generic fibre over
`η_{ρ(V)}` is `0`-dimensional, so `V` meets the fibre in a point `v ∈ E₁∩E₂`; then `(J_iO_W)_v ⊆ m_v` forces
`J_i ⊆ m_{η_{ρ(V)}}`, i.e. `ρ(V) ⊆ Y₁∩Y₂`; as `Y_i` is pure of codim `p`, `ρ(V) ∈ S`. A component with
`dim ρ(V) < n−p` pushes to `0`. (2) Over `η_W`, `W ∈ N₁`, `E₂` is trivial, so `ρ_*(E₁^aE₂^{p−a}) = ρ_*(E₁^a)` there,
which is `0` for `a < p` (the cycle `E₁^a∩[W]` has dim `n−a > n−p` and lies over `W` of dim `n−p`). (3), (4)
are (A4) and linearity; `Σ_{a=1}^{p−1}C(p,a) = 2^p − 2` (check 6). ∎ (Check 1: 4000 random banks, 0 violations.)

**Decision for the non-shared components:** their reads are individually free; they do not vanish, they CANCEL:
their contribution `−Σ_{N₁}e_1q_W − Σ_{N₂}e_2q_W` equals `+Σ_S(e_1+e_2)(W)q_W` and is nonzero as soon as
`Σ_S(e_1+e_2)(W)q_W ≠ 0`. Each row `Y_i` is one zero-sum row in the sense of OWNER `actual_phase_return_zero`
only after its shared part is included.

**Exact computation, p = 2, two rows.** `X = (P¹)⁴`, `H = O(1,1,1,1)`, `α = (h₁−h₂)(h₃−h₄)`, `q(h_ih_j) = σ_iσ_j`
(`σ = (−1,1,−1,1)`) for `i ∈ {1,2}, j ∈ {3,4}`, else `0`; `q(H²) = 0`. Let `u` (resp. `v`) be a section of
`O(1)` on `P¹₁` (resp. `P¹₃`) vanishing at `0`, and `Z := {u = v = 0}` (class `h₁h₃`, `q_Z = 1`).
`Y₁ := V(u + v x₄, u x₂ + v)`, `Y₂ := V(u + v x₂, u x₄ + v)` (two members of `|H|` each, so `cl[Y_i] = H²`).
At `η_Z` the Jacobian determinant is `1 − x₂x₄ ≠ 0`, so `Z` is reduced in both; `Y_i = Z + W_i` with
`W_i` the graph `{(x₁, −v/u, x₃, −u/v)}` (resp. with `x₂,x₄` exchanged), and `q(cl[W_i]) = q(H²) − q_Z = −1`.
(`Y₁∩Y₂` has the excess curves `u = ±v`; by Theorem M(1) this is harmless.)

| row | components | coefficients in `ρ_*((E₁+E₂)²) = −[Y₁] − 2[Z] − [Y₂]` | reads |
|---|---|---|---|
| `Y₁` (endpoint `E₁²`) | `Z`, `W₁` | `−1`, `−1` | `1`, `−1` |
| `Y₂` (endpoint `E₂²`) | `Z`, `W₂` | `−1`, `−1` | `1`, `−1` |
| mixed `2E₁E₂` | `Z` | `−2` | `1` |

Total `−4[Z] − [W₁] − [W₂]`; `Q(J₁J₂) = (+1)·(−4·1 − (−1) − (−1)) = −2 = −(2²−2)·q_Z` (check 2).
With a blind shared component (`Z' = {x₃ = x₄ = 0}`, `q = 0`) the constraints force `q(cl[W'_i]) = 0` and `Q = 0`.

## 4. (c) Decisive check and the linear-algebra lemma (GLM-INFERENCE)

**Corollary (mixed law).** If `q_W = 0` for every shared `W` then `Q(J₁J₂) = 0`. A full push with `q ≠ 0` over a
blind bank cannot arise from the mixed law. The bank controls the read through the ambient constraints only in
aggregate; the individual non-shared reads are not determined by `q_W`.

**Lower-grade full push — the residual exists.** For a regular centre `C` of codim `c < p`, `I = I_C`,
`π_*E^p = (−1)^{p−1} s_{p−c}(N_{C/X})∩[C]` (DOT 0923 §2; projective-bundle push, check 5) and
`Q(I) = −q(s_{p−c}(N)∩[C])`. The components of this cycle are codim-(p−c) subvarieties of `C`; a bank
`{W_i} ⊂ C` of codim-p primes (jump locus or symbolic bank) does not span them. The rank-jump law
`Q(J) − Q(I) = −w q([W])` and the symbolic law `Q(J(m)) − Q(I) = −Σ_i m_i^{p−c}q([W_i])` are differences; the
full push `π_*E_J^p = π_*E_I^p + (jump terms)` has read `Q(I) − Σ_i(…)q([W_i])`, whose first term is not a bank read.

**E1 (smallest; degenerate, c = 1).** `X = (P¹)⁴`, `α`, `q` as in §3. `C := {x₂ = 0} + {x₄ = 0}` (Cartier, class
`h₂+h₄`; `π = id`, `E = C`). `π_*E² = C² = 2[{x₂ = x₄ = 0}]`, class `2h₂h₄`, `q = 2`. Bank
`W₁ = {x₁ = x₂ = 0} ⊂ C`, `W₂ = {x₃ = x₄ = 0} ⊂ C`: `q = 0` each. The residual prime `{x₂ = x₄ = 0}` carries the read.

**E2 (genuine exceptional divisor; p = 3, c = 2).** `X = P³×P³`, `H = h₁+h₂`, `α = h₁²h₂ − h₁h₂²` (`α·H = 0`).
`C := P²×Q` (plane × smooth quadric), type (1,2): `[C] = 2h₁h₂`, `N_{C/X} = O(1,0)⊕O(0,2)`, `c₁(N) = h₁+2h₂`.
`π_*E³ = s₁(N)∩[C] = −(h₁+2h₂)∩[C] = −[ℓ×Q] − 2[P²×c₁₁]` (`ℓ` a line, `c₁₁` a (1,1)-curve on `Q`).
Reads: `q([ℓ×Q]) = −2`, `q([P²×c₁₁]) = +2`, `q(π_*E³) = −2`, `Q(I_C) = (−1)³(−2) = 2`.
Bank `W` = a smooth (1,1,1)-divisor on `C` (codim 1 in `C`, codim 3 in `X`): `[W] = [C](h₁+h₂)`, `q([W]) = 0`.
Control: carriers of type `(d,d)` give `Q = 0` (`d = 1,2,3`, check 4), DOT's "normal Chern H-polynomial ⟹ blind".
So `q(full push) = 2 ≠ 0` while the only bank component reads `0`; both residual primes are codim-3 primes of `X`
outside the bank and each is itself a January hit (`actual_q_hit_iff_atom_hit`).

**Lemma L (Mathlib level).** `E C` ℚ-spaces, `cl : C →ₗ[ℚ] E`, `q : E →ₗ[ℚ] ℚ`, `s : Finset ι`, `w : ι → C`,
`λ μ : ι → ℚ`, `ρ γ : C`, `hγ : γ = ∑ i in s, λ i • w i + ρ`.
* L1 (`hρ : q (cl ρ) = 0`): `q (cl γ) = ∑ i in s, λ i * q (cl (w i))`.
* L2 (`hρ`): `q (cl γ) ≠ 0 ↔ ∃ i ∈ s, λ i * q (cl (w i)) ≠ 0`; in particular `(∀ i ∈ s, q (cl (w i)) = 0) → q (cl γ) = 0`.
* L3 (ambient constraint `hμ : q (cl ρ) = ∑ i in s, μ i * q (cl (w i))`): `q (cl γ) = ∑ i in s, (λ i + μ i) * q (cl (w i))`.
  This is Theorem M: for `W ∈ S`, `λ_W = (−1)^{p−1}e_{12}(W)`, `μ_W = (−1)^p(e₁+e₂)(W)`, so `λ+μ = (−1)^{p−1}(e_{12}−e₁−e₂)`
  and `Q = (−1)^p q(cl γ) = −Σ_S(e_{12}−e₁−e₂)(W)q_W`.
* L4 (blind bank, seen push): if `q (cl γ) ≠ 0` and `∀ i ∈ s, q (cl (w i)) = 0`, then `q (cl ρ) ≠ 0`; if moreover
  `ρ = ∑ j in t, ν j • v j` with prime `v j`, then `∃ j ∈ t, ν j ≠ 0 ∧ q (cl (v j)) ≠ 0`.
L2 is W03's `sensitive_iff_visible` contraposed; L4 is the owner's `native_bank_hit_atom` (GSTNativeBankSearch.lean:42-58)
applied to `ρ`. The hypothesis `q(cl ρ) = 0` is implied by nothing about the bank (E1, E2); it is a property of the
carrier's normal bundle, or it is replaced by L3 when the ambient class is `q`-blind (mixed law).

## 5. Paid / assumed / open

* PAID (OWNER): all rows of §1; `native_bank_hit_atom`; `actual_phase_return_zero` and `actual_return_eval`.
* PAID (DOT, paper): the three regimes' coefficients — mixed `(2^p − 2)`, rank-jump `w_{p,c,l}`, symbolic
  `m_i^{p−c}`; positivity of `μ_a`; baseline formula `π_*E^p = (−1)^{p−1}s_{p−c}(N)∩[C]`.
* GLM-INFERENCE (this item): Theorem A, Theorem M, Corollary, E1, E2, Lemma L. Checks 1-6 are not proofs.
* ASSUMED (standard, authenticates only): push-forward of cycles along proper maps is linear with generic-degree
  coefficients; projection formula; `cl ∘ π_* = π_* ∘ cl`; projective-bundle push formula.
* OPEN: (i) `E_J^p∩[B]` as an owner `FiniteCodimensionPresentation B p` with its multiplicities — the whole
  geometric content of (A2); (ii) `cl_X ∘ π_* = π_* ∘ cl_B` in owner Lean (supplied field only);
  (iii) a Mathlib blow-up as a `Scheme` morphism with `QuasiCompact` instance (never instantiated in the repo);
  (iv) landing of `shiftedPushforward π 0 p` in `codimensionCycles V.X p` (the support lemma gives the subset; the
  submodule membership is unwritten glue); (v) whether the baseline is blind for every ample equilateral carrier
  on arbitrary `X` (DOT's criterion; E2 shows it fails for `(1,2)`).

## 6. Failed identity

* "`Σ_{nonshared} q(cl[W]) = 0`" is false: in §3 the sum is `q_{W₁} + q_{W₂} = −1 − 1 = −2 ≠ 0` while the mixed
  read is still `−(2^p−2)q_Z`. The correct statement is the ambient constraint (Theorem M(4)).
* "`q(full push) = Σ_{bank} (…) q([W_i])`" is false for the lower-grade full push: E2 gives `2` with a blind bank.
  The next definition: the residual `ρ` of Lemma L with the proved law `q(cl ρ) = 0` (baseline-blind carrier) or
  `q(cl ρ) = Σ μ_i q_W` (L3), or an enlarged bank containing every component of `π_*E^p`.

## 7. (d) Candidate Lean statements for the integrator (GLM-PROPOSED, unchecked; no file written)

```lean
namespace W07
open GSTNativeCodimensionCyclePresentation GSTCompactNativeCyclePresentation GSTNativeStalkPacket

/-- L0. The read of a signed sum is the signed sum of reads (W03 `read_linear`). -/
theorem read_sum {C E : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup E] [Module ℚ E]
    (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) {ι : Type*} (s : Finset ι) (w : ι → C) (λ : ι → ℚ) :
    q (cl (∑ i in s, λ i • w i)) = ∑ i in s, λ i * q (cl (w i)) := by
  simp [map_sum, map_smul, smul_eq_mul]

/-- L1. Residual-blind decomposition of the full push. -/
theorem fullPush_read {C E : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup E] [Module ℚ E]
    (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) {ι : Type*} (s : Finset ι) (w : ι → C) (λ : ι → ℚ) (ρ γ : C)
    (hγ : γ = ∑ i in s, λ i • w i + ρ) (hρ : q (cl ρ) = 0) :
    q (cl γ) = ∑ i in s, λ i * q (cl (w i)) := by
  rw [hγ, map_add, hρ, add_zero]; exact read_sum q cl s w λ

/-- L2. With a residual-blind decomposition the full push is seen iff a bank term is seen. -/
theorem fullPush_ne_zero_iff {C E : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup E] [Module ℚ E]
    (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) {ι : Type*} (s : Finset ι) (w : ι → C) (λ : ι → ℚ) (ρ γ : C)
    (hγ : γ = ∑ i in s, λ i • w i + ρ) (hρ : q (cl ρ) = 0) :
    q (cl γ) ≠ 0 ↔ ∃ i ∈ s, λ i * q (cl (w i)) ≠ 0 := by
  have hread := fullPush_read q cl s w λ ρ γ hγ hρ
  constructor
  · intro h
    by_contra h0
    push_neg at h0
    apply h
    rw [hread, Finset.sum_eq_zero_iff]
    exact h0
  · rintro ⟨i, hi, hne⟩ h
    exact hne ((Finset.sum_eq_zero_iff.mp (hread.trans h)) i hi)

/-- L3. Mixed-law core: an ambient constraint turns the residual into a bank combination. -/
theorem fullPush_read_of_ambient {C E : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup E] [Module ℚ E]
    (q : E →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] E) {ι : Type*} (s : Finset ι) (w : ι → C) (λ μ : ι → ℚ) (ρ γ : C)
    (hγ : γ = ∑ i in s, λ i • w i + ρ) (hμ : q (cl ρ) = ∑ i in s, μ i * q (cl (w i))) :
    q (cl γ) = ∑ i in s, (λ i + μ i) * q (cl (w i)) := by
  rw [hγ, map_add, hμ, read_sum q cl s w λ, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- L4 (owner types). Blind bank + seen push ⟹ a residual component is seen. -/
theorem residual_hit_of_blind_bank {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) (Z ρ : codimensionCycles V.X p)
    (s : Finset (CodimensionPoint V.X p)) (w : CodimensionPoint V.X p → ℚ)
    (hZ : Z = GSTNativeBankSearch.bank s w + ρ) (hseen : q (H.cycleClass p Z) ≠ 0)
    (hblind : ∀ x ∈ s, q (H.cycleClass p (codimensionPointCycle V.X p x)) = 0) :
    ∃ x ∈ (presentationOfNativeCycle V.X p ρ).support,
      q (H.cycleClass p (codimensionPointCycle V.X p x)) ≠ 0 := by
  classical
  have hbank : q (H.cycleClass p (GSTNativeBankSearch.bank s w)) = 0 := by
    unfold GSTNativeBankSearch.bank
    rw [read_sum q H.cycleClass s (codimensionPointCycle V.X p) w]
    apply Finset.sum_eq_zero; intro x hx; rw [hblind x hx]; ring
  by_contra h0
  push_neg at h0
  rw [hZ, map_add, hbank, add_zero] at hseen
  apply hseen
  rw [← packet_roundtrip V p ρ, linearMap_realizeFiniteCodimensionPresentation, Finsupp.sum_eq_zero_iff]
  exact fun x hx => by rw [h0 x hx]; ring

/-- Theorem A4 (owner types): the read of ANY native pushed cycle is its coefficient-weighted
sum of atom reads. The geometry (which cycle `Z` is) enters only through `Z`. -/
theorem read_of_pushed_cycle {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) (Z : codimensionCycles V.X p) :
    q (H.cycleClass p Z) = ∑ x ∈ (presentationOfNativeCycle V.X p Z).support,
        (presentationOfNativeCycle V.X p Z) x * q (H.cycleClass p (codimensionPointCycle V.X p x)) := by
  classical
  have h1 := map_finsuppSum (q.comp (H.cycleClass p))
    (presentationOfNativeCycle V.X p Z) (codimensionPointCycle V.X p)
  rw [LinearMap.comp_apply] at h1
  rw [← packet_roundtrip V p Z]
  simpa only [realizeFiniteCodimensionPresentation, Finsupp.sum, smul_eq_mul] using h1

/-- Theorem M over one index type (check 1). `e₁₂ = e₁ + e₂` off the shared set `S`;
the two ambient constraints are the only input about the non-shared reads. -/
theorem mixed_read_eq_shared_excess {ι : Type*} [Fintype ι] (qW : ι → ℚ) (S : Finset ι)
    (e₁ e₂ e₁₂ : ι → ℚ) (hout : ∀ i, i ∉ S → e₁₂ i = e₁ i + e₂ i)
    (hY₁ : ∑ i, e₁ i * qW i = 0) (hY₂ : ∑ i, e₂ i * qW i = 0) :
    ∑ i, e₁₂ i * qW i = ∑ i in S, (e₁₂ i - e₁ i - e₂ i) * qW i := by
  have hsplit : ∀ i : ι, e₁₂ i * qW i = (e₁ i + e₂ i) * qW i + (if i ∈ S then (e₁₂ i - e₁ i - e₂ i) * qW i else 0) := by
    intro i; by_cases hi : i ∈ S
    · simp only [hi, if_true]; ring
    · rw [hout i hi]; simp only [hi, if_false, add_zero]
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib,
    Finset.sum_add_distrib, hY₁, hY₂, add_zero, zero_add]
  rw [← Finset.sum_subset S.subset_univ (fun i _ hi => if_neg hi)]
  exact Finset.sum_congr rfl (fun i hi => if_pos hi)
```
Integrator obligations (OPEN §5): (i) a term of `codimensionCycles B p` for `E_J^p∩[B]`; (ii) the pushed cycle
`Z : codimensionCycles V.X p`, with coefficients from OWNER `actual_return_eval` (GSTNativePhaseReturnCore.lean:54-59;
`I := (presentation).support`, `G := Unit`, `ω := mapCoeff π coheight coheight`, contracted components give `0`) and the
landing from `shiftedPushforward_support` (GSTClassicalHodgeShiftedCyclePushforward.lean:128-136) at `d = 0`; (iii)
`cl_X ∘ π_* = π_* ∘ cl_B` if the read is compared with `a_*b^*`. `B`, `π`, `[QuasiCompact π]` and (i) are new input.
