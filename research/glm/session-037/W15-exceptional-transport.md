# W15 — Exceptional class transported to native codimension cycles (GLM session 037)

## Assignment
B.15: transport the exceptional class to native codimension cycles on `X` (DOT
`gst-auto-runs/2027-01-01-0953-ist.md` §1: "V = π_*M^p is actual weighted p-cycle … if Q(IJ) ≠ 0, output V
genuine"). Files: the DOT note, `GSTUniversalChowRetractToTarget.lean`, the cycle-class spine, slice S23.

## Answer in one sentence
At the level of cycles the transport is legitimate only through a SUPPLIED native pushforward `πC` (a field of
`SchemeBlowupGysin`, constructed nowhere — W09), and once supplied, the transported class is (up to sign and weight)
the class of cycles that already exist on `X`; a detector reads a transported class only if it reads an existing
cycle, so transport adds nothing to the native span and is not a source of new witnesses.   Label: `REDUCED`

## Exact statements relied on (file:line, quoted)
* `research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md:13`: "V=π_*M^p is actual weighted p-cycle, primitive
  read equals 0923 Q(I) … if Q(IJ)≠0, output V genuine"; `:19` "Q(I)=(-1)^p q(π_*E_I^p)"; `:28` "Q(J)−Q(I)=−w q([W])".
* Same note `:30` (the pushforward law used below): "σ_*F^k=0 for k<a, else (-1)^(k-1) i_*s_{k-a}(N)".
* `GSTUniversalChowRetractToTarget.lean:420`: "these declarations do NOT construct the blowup in Mathlib."
* `GSTUniversalChowRetractToTarget.lean:447` `structure SchemeBlowupGysin …`; `:453` field
  `native : (i : Option (Fin (c-1))) → codimensionCycles (blowupHodgeSource B C c i).X (blowupSourceCodim p c i) →ₗ[ℚ]
  codimensionCycles T.X p`; `:456` field `betti : (i) → RationalSingularCohomology … →ₗ[ℚ] … (2*p)`;
  `:466` `cycleClass_natural : ∀ i (Z : …), HT.cycleClass p (native i Z) = betti i ((blowupHodgeData HB HC c i).cycleClass
  (blowupSourceCodim p c i) Z)`.
* `GSTClassicalHodgeGeometricCycleClassSpine.lean:69` field `pushforward_naturality : ∀ p : Nat, ∀ f : V.X ⟶ V.X,
  GeometricPushforwardNaturality V H p f`; `GSTClassicalHodgePrimitivePushforwardNaturality.lean:55` field
  `naturality : ∀ Z : codimensionCycles V.X p, H.cycleClass p (smoothProjectiveNativePushforward V f p Z) =
  cohomologyPushforward (H.cycleClass p Z)`.
* `GSTClassicalHodgeProjectivePointTransport.lean:188`: `smoothProjectiveNativePushforward (V) (f : V.X ⟶ V.X) (p)`:
  `codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X p` — endomorphisms of `V.X` only.
* `GSTGeometricRealizationStage2D.lean:42-45`: `codimensionCycles X p` has carrier `{Z | Z.support ⊆ {x | coheight x = p}}`
  in `AlgebraicCycle X ℚ`.
* BRIEF F1 (acceptance target ≡ `ChartHodgeStatement`), W09 (no blow-up of `V.X` in owner Lean).

## Result
**Abstract transport law** (`GLMProposed/GLMS37W15.lean`). ℚ-vector spaces `E` (cohomology on `B`), `F` (cohomology on
`X`), `C` (native codimension-`p` cycles on `X`); `π : E →ₗ[ℚ] F`, `cl : C →ₗ[ℚ] F`, `q : F →ₗ[ℚ] ℚ`.
1. `reading_transport : q (π v) = (q.comp π) v` (rfl); `transport_linear : span ℚ (π '' S) ≤ map π (span ℚ S)`.
2. `transport_of_existing : π v = c • cl Z → q (π v) = c * q (cl Z)`; `transport_visible_of_unit_weight` (c ≠ 0:
   `q (π v) ≠ 0 ↔ q (cl Z) ≠ 0`); `transport_of_weighted` (`π v = ∑ c i • cl (Z i)` ⇒ readings add with weights).
3. Hypothesis `H : ∀ v, ∃ c Z, π v = c • cl Z` ("the pushforward lands in the native image"):
   `transport_range_le : range π ≤ range cl`; `transport_adds_nothing_to_span : span ℚ (range π) ≤ range cl`;
   `transport_visible_to_native : (∃ v, q (π v) ≠ 0) → ∃ Z, q (cl Z) ≠ 0`;
   `transport_killed_by_separator : (∀ Z, q (cl Z) = 0) → ∀ v, q (π v) = 0`.
4. `transport_surjectivity_iff : range cl ≤ range π ↔ ∀ Z, ∃ v, π v = cl Z` (no hypothesis); with `H` and this,
   `transport_visible_iff : (∃ v, q (π v) ≠ 0) ↔ ∃ Z, q (cl Z) ≠ 0`.  The converse of 3 is FALSE in general (take
   `π = 0`), so "surjectivity of transport" is a statement about `cl`, exactly as the task put it.
5. `naturality_square`: with `clB : CB →ₗ[ℚ] E`, `πC : CB →ₗ[ℚ] C` and `hsq : ∀ Z, cl (πC Z) = π (clB Z)`
   (the owner's spine square): `naturality_lands_in_native_image` (`π (clB Z) = 1 • cl (πC Z)`),
   `naturality_adds_nothing_to_span`, `naturality_visible_to_native`.
All proofs are `simp only`, `rw` with `Submodule.span_le.2`, `Submodule.mem_map_of_mem`, `LinearMap.mem_range.mp/mpr`,
`LinearMap.map_smul`, `map_sum`, `mul_eq_zero` — each identifier occurs in owner `.lean` files (call shapes copied from
`GSTFiniteLineGeneralMLaw.lean:439`, `GSTCarrierAlgebraFlatComplex.lean:118-120`, `GSTNativeCoordinateSupport.lean:47`).

**What the transported class is (paper level, not in Lean).** By the projection formula and the pushforward law DOT
quotes (`:30`, with `a = c = codim I`): `π_* E^j = 0` for `1 ≤ j ≤ c−1`, `π_* E^{c+m} = (−1)^{c+m−1} s_m(N_{I/X})`.
Hence, with `M = dπ*H − E`,
  `V = π_*M^p = d^p H^p + Σ_{k=0}^{p−c} binom(p,k) d^k (−1)^{p−k} H^k · π_*(E^{p−k})`,
every nonzero summand being a genuine codimension-`p` cycle on `X` (`H^k · s_{p−k−c}(N_{I/X})` has codimension
`k + (p−k) = p`); the second sum is empty for `p < c`.  So `V` is the ambient seed `d^p H^p` plus a ℚ-combination of
cycles supported on the centre — the shape of `transport_of_weighted`; DOT's "norm identity" is the one-term case
`c = −1`, `Z = [W]`.  The exceptional class is never a NEW class on `X`.

**Reduction of B.15.** "Transport to native codimension-p cycles on X" needs three data, none constructed in the repo:
(1) `M^p ∈ codimensionCycles B.X p` (a cycle on the blow-up); (2) a native pushforward
`πC : codimensionCycles B.X p →ₗ[ℚ] codimensionCycles V.X p` — the only owner object of this cross-scheme type is the
field `SchemeBlowupGysin.native none` (`:453`, `i = none`); the owner's spine law `pushforward_naturality` does NOT
apply because it is stated for endomorphisms `f : V.X ⟶ V.X` and `π : B → V.X` is not one; (3) the square
`cycleClass_natural` (`:466`), also a field.  Given (1)–(3), `V := πC (M^p)` is native and
`q (H.cycleClass p V) = q (betti none (HB.cycleClass p (M^p)))` — the reading computed on `B`.  That is all B.15 can
mean; it is a legitimate map of cycles, and by 3 it yields a `q`-visible native cycle only if one already exists.

**Strength.** If, for arbitrary smooth projective `X` and every detector `q` with `q α ≠ 0`, the transported cycle were
`q`-visible, then by `transport_visible_to_native` some existing cycle would be `q`-visible — the acceptance target —
hence by F1 the chart Hodge statement.  Universal success of B.15 is therefore HODGE-STRENGTH; as a construction it
is `REDUCED` to supplying `πC` and the square.  No obstruction is claimed for a fixed `X`, `p`, `q`: there `V` is a
perfectly good candidate witness.

## Lean file (if any)
`GLMProposed/GLMS37W15.lean` (≤ 160 lines, `import Mathlib`, no repo imports). Theorems: `reading_transport`,
`transport_linear`, `transport_of_existing`, `transport_visible_of_unit_weight`, `transport_of_weighted`,
`transport_range_le`, `transport_adds_nothing_to_span`, `transport_surjectivity_iff`, `transport_visible_to_native`,
`transport_killed_by_separator`, `transport_visible_iff`, `naturality_square`, `naturality_lands_in_native_image`,
`naturality_adds_nothing_to_span`, `naturality_visible_to_native`; `#print axioms` for each (expected
`[propext, Classical.choice, Quot.sound]` or fewer).   Label: ABSTRACT-LEAN-UNCHECKED (never compiled here).

## Places that supply the wanted cycle under another name
* `GSTUniversalChowRetractToTarget.lean:453` — `SchemeBlowupGysin.native`: a SUPPLIED cross-scheme pushforward of cycles
  (a map, not a cycle); `:466` its compatibility with cycle classes.  Nothing instantiates it for `Bl_I X` (W09).
* `GSTClassicalHodgeProjectivePointTransport.lean:188` — `smoothProjectiveNativePushforward V f p`: constructed, but
  only for endomorphisms `f : V.X ⟶ V.X`.
* `GSTClassicalHodgeAtomicSpan.lean:40-48` — `pointCycleClassSet` / `pointCycleClassSpan`: the existing cycles
  (`codimensionPointCycle X p x`, coheight-`p` points) whose classes span `range cl` on a compact `X` (`:118`); the
  centre-supported terms of `V` live in this span.
* DOT `:13` "V = π_*M^p": paper-level only; no Lean object.
* No file constructs, for arbitrary `V`, a native cycle with a prescribed nonzero detector reading (F5).

## Slice audit (S23 — 8 modules, 1811 lines)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---:|---|---|---|
| GSTClassicalHodgePresentationLanding | 193 | `FiberedBasisPresentationBridge` (`:39`): per Hodge basis vector a finite point presentation with that cycle class; `hodge_class_has_cycle_of_finite_presentations` (`:67`) | reformulation only | the structure field `basisPresentation_spec` (`:44-51`) IS the Hodge statement per basis vector — assumed, never constructed |
| GSTClassicalHodgePointNormalForm | 327 | every native cycle on a compact scheme is rebuilt from its point presentation (`realize_presentationOfNativeCycle :80`); Hodge statement ↔ point-class equations (`:156`, `:171`); point cycles detect operators (`:295`, `:312`) | structural: identifies native cycles with finite sums of point cycles | `[CompactSpace X]` (holds for projective); `ClassExact` (`:199`) is HC itself, only `CosmicExact` (`:222`) is unconditional |
| GSTClassicalHodgeAtomicSpan | 200 | `range cl = span (point classes)` on compact `X` (`:118`, `:129`); Hodge statement ↔ `rationalHodgeSubspace ≤ atomic span` (`:142`) | structural: this `range cl` is what transport cannot enlarge | `[CompactSpace X]`; no defect |
| GSTClassicalHodgeExactClayStatement | 245 | the repo target ≡ literal rational Hodge conjecture (`:69`, `:80`, `:113`, `:119`); spectral-kernel forms (`:173`, `:183`, `:214`) | no — confirms HODGE-STRENGTH | `rationalSpectralKernel_eq_rationalHodge :173` needs `hG : ker G = ppComponent` (a Hodge-theory input); `CycleClassHodgeCompatible :206` is an explicit source-semantics hypothesis |
| GSTClassicalHodgeAtomicDefectDuality | 291 | pairing `f.sum (fun s q => q * g s)` on finite-support Hodge addresses (`:44`), nondegeneracy (`:86`, `:99`), defect map = quotient onto atomic span (`:155`); Hodge statement ↔ defect zero (`:199`) | reformulation only | pure linear algebra on the address universe; no defect |
| GSTClassicalHodgeAtomicAnnihilator | 208 | separating functional (`:36`); Hodge statement ↔ no detector annihilating all point classes yet seeing a Hodge class (`:105`, `:141`, `:162`) | no — but it is the detector `q` of `transport_killed_by_separator` | no defect; a separating `q` also kills every transported class |
| GSTClassicalHodgeStage2GSemanticRigidity | 138 | zero cycle-class datum (`:42`), countermodel (`:73`, `:89`), `arbitrary_cycleClass_semantics_cannot_be_final_target :117` | no — the owner's F4 obstruction | any transport claim quantified over arbitrary `H` is false; claims must fix a genuine `H` |
| GSTClassicalHodgeSeparatorProbe | 209 | detector ↔ completed probe pairing on the Hodge fiber (`:78`, `:102`); `AtomicSeparatorProbe` (`:117`); failure ↔ separator probe (`:164`) | reformulation only | no defect |

No S23 module mentions a blow-up, a pushforward along a non-endomorphism, or an exceptional class; none supplies `πC`.

## Repair notes
None assigned.

## What remains
1. Construct, or accept as a field, `πC : codimensionCycles B.X p →ₗ[ℚ] codimensionCycles V.X p` for `π : Bl_I X → V.X`,
   together with `cycleClass_natural` for `i = none` — i.e. an instance of `SchemeBlowupGysin` whose `native none`,
   `betti none` are the geometric `π_*` (Mathlib v4.33.0-rc2 has neither the blow-up nor the pushforward: F5, W09).
2. The paper-level identity `π_*M^p = d^p H^p + Σ_{k≤p−c} binom(p,k) d^k (−1)^{p−k} H^k s_{p−k−c}(N_{I/X})` is not
   formalised; it shows `V` is a combination of existing cycles, so it cannot enlarge `range (H.cycleClass p)`.
3. Surviving statement (exact): for every `V`, `p`, `α ∈ rationalHodgeSubspace (H.hodgeBigrading p)` and every
   `q : RationalSingularCohomology (H.analytification) (2*p) →ₗ[ℚ] ℚ` with `q α ≠ 0`, exhibit `Z : codimensionCycles V.X p`
   with `q (H.cycleClass p Z) ≠ 0`.  Transport alone gives this only when it already holds (`transport_visible_to_native`).
