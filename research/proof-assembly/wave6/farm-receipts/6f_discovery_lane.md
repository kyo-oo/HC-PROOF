# LANE 6-f (wave 6, free-discovery B8 role) — DISCOVERY DOCUMENT

Agent: lane 6-f, "Sigma/D-fold source-birth discovery". Repo read-only:
`/home/z/my-project/hc-repo`, branch `integration/gst-hodge-proof-spine`, HEAD
`06bc960` ("Put the integer-cast induction on the indicator summand outside the
ite to match the decode redex"). Weapons: sympy 1.14.0 + PARI/GP 2.17.2 (cypari2)
— two-method law enforced on every load-bearing number. Tier labels:
[Tier-0] = verified two-method computation; [COMMUTABLE] = Lean glue over
CI-green active-cone pieces, projected feasible, not yet formalized;
[CLASSICAL] = rigorous proof outside current Mathlib-4.33 reach. No repo file
was modified; no direction was declared blocked.

---

## PART 0 — SURVEY RECEIPTS (exact interfaces consumed)

The three strengthened tools (all CI-green at HEAD):

* **ℓ¹ tolerance** `finiteHilbertTolerance_l1` — `GSTHilbertToleranceL1.lean:16`.
  Consumes: ℚ-module `M`, basis `b : Module.Basis (Fin (n+1)) ℚ M`, submodule `U`;
  per basis vector one native packet `v ∈ U` with
  `∑ i, |b.repr (b j − v) i| < 1`. Delivers `U = ⊤`, dimension-free, argmax
  proof (`:23` separator, `:30` `Finset.exists_max_image`, `:43-56` Hölder chain).
* **Cubic CM discharge** `isKrylovCyclic_of_cubic_CM_word` —
  `GSTCMDegreeDKrylovDischarge.lean:237` (rank-3 fiber, `T³ = s₂T² − s₁T + s₀`,
  no rational root of `c³ − s₂c² + s₁c − s₀`, nonzero Hodge seed ⟹ single-letter
  certificate cyclic; the §2 identity at `:24-25`, eigen case `:102`, quadratic
  killer `:155`). Rank-2 twin `isKrylovCyclic_of_rank_two_CM_word` —
  `GSTCMRankTwoKrylovDischarge.lean:163` (CM quadratic `T² − 2aT + (a²+b²)`, `b ≠ 0`).
* **Cross-world kit** — `GSTCrossWorldCertificateTransfer.lean`: F1
  `hodgeAtWeight_of_middle_cyclic_certificate` `:86` (middle cyclic certificate
  ⟹ every rational (p,p) class of the center is a native codim-p cycle class);
  F2: `CenterRecoverPreservesHodge` `:110`, `BettiRecoverPreservesHodge` `:120`,
  `middleRecoverBetti` `:130`, `centerStabilizeBetti` `:147`,
  `middleRecover_centerStabilize` `:164` (recovery is a left inverse of the
  forward transport), `transferredHodgeOrbit` `:178`,
  `transferredHodgeOrbit_hodge` `:195` (needs `hE hS`),
  `transferredHodgeOrbit_cycleClass` `:210` (needs **no** cyclicity: every
  transferred orbit vector IS the class of the actual native center cycle
  `nativeCenterFromRationalMiddleCycle E S (C.nativeOrbit n)`),
  `transferred_orbit_span_eq_center_fiber` `:245`, fiber form `:304`.
  T1 `orbit_law_center_of_middle_cyclic` — `GSTOrbitLawCrossWorldTransfer.lean:144`.
  Records: `SchemeExceptionalCenterRetract` `GSTUniversalChowRetractToTarget.lean:897`
  (fields `exceptionalBetti`, `centerRecoverBetti`, `centerLeftInverseBetti`,
  `exceptionalPreservesHodge`, …), `SchemeProjectiveMiddleStabilization` `:1036`
  (fields `bettiStabilize`, `bettiRecover`, `bettiLeftInverse`, `preserveHodge`, …).

Wave-5 law frontier (B8 receipt + FARM_ROUND.md): mod-3 regular seed
(`GSTMod3RegularSeed.lean:149` `cyclic_of_mod3_regular_frame`,
`:88` `exists_mod3_unit_solve`, `:183` `hodgeOrbit_address`), mixed-modulus
window return (`GSTAdelicWindowReturn.lean:32` `mixed_window_detects`, `:46`
`mem_of_mixed_worldtrace_windows`, `:89` `actual_source_of_mixed_windows`),
fold unitality (det T = −l·v; 4/9 regular-locus), flat constancy, tensor
collision, defect-wall trichotomy.

Arithmetic substrate: `decode` (`GSTNativeWorldtraceSourceReturn.lean:28`),
`decoded_integral_readout` `:33`, `actual_source_of_unit_digit_sources` `:221`,
`actual_source_of_residual_unit_digit_sources` `:251`;
`PreservesCarry`/`SameDigit` (`GSTHodgeNativeWorldtraceOrbit.lean:29,33`),
`cyclic_of_native_worldtrace_unit_orbit` `:123`; capacity:
`proper_capacity` (`GSTCardinalTernaryCapacity.lean:56`), `recurrentLabels`
`:135`, `units_of_recurrent_capacity` `:168`; mixed radix:
`mixedRadixEquiv` (`GSTCardinalMixedRadixCapacity.lean:38`, carrier
`z = 3a+4c` `:74`), `radixRecurrentLabels` `:243`,
`radix_recurrent_card_le` `:274`, `native_top_of_recurrent_prime_capacity`
`:293`, `native_top_of_recurrent_mixed_capacity` `:308`,
`packet_mixed_reconstruct` (6^n = 2^n·3^n) `CardinalWorldsV2.lean:113`.

Source-birth corpus ("permanent Sigma", D-fold): `gst-persistent-d-fold.md`
(§1 Sigma(I)=ℚ^(I), birth `B_d`; §2 `D_d(σ,u,v)` reversible memory + readout
`B_dσ = Z_{n+1} − N_dZ_n − Z_{n−1}`; §13 forced wave span = Krylov span;
§17 `strictPermanent_finrank_iff` — d wave observations decide cyclicity),
`gst-persistent-hilbert-return.md` (§1 Hilbert return; §2 successor synthesis
on dual frames), `gst-fermat-surface-cm-source.md`, `gst-cm-fermat-delsarte-closure.md`,
`k3-endomorphism-field-source.md`, `WAVE1/WAVE2_SYNTHESIS.md`
(source population = operator supply = one frontier; the live frontier is
witness populations + operator supplies at live charts).

Everything below aims at that frontier: **the certificate-side and
witness-side requests at a live chart, made simultaneously weaker
(ℓ¹×transfer), base-free (radix-brittleness), and non-redundant
(capacity domination).**

---

## PART I — LAW 7: THE KERNEL-FREE TOLERANCE TRANSFER (F1′)  [COMMUTABLE]

### I.1 The sharp question the mission asked

Composing the ℓ¹ tolerance with the cross-world transfer naively means:
middle cyclicity (or middle ℓ¹ tolerance) ⟹ center payload. But the middle
fiber is BIGGER than the center fiber: `middleRecoverBetti L` has a kernel
(the blowup + projective-stabilization directions), and middle cyclicity
spends orbit vectors on kernel directions that the center never sees. The
ℓ¹ tolerance is the right tool precisely because it is *pointwise*: it
demands packets near chosen targets, so it can be restricted to the
center-relevant (shadow) directions only.

### I.2 The shadow frame and the norm-transport lemma [CLASSICAL, elementary]

Write `L := middleRecoverBetti E S : middle-cohomology →ₗ center-cohomology`,
`Fwd := centerStabilizeBetti E S`. For a basis `b_X` of the center fiber,
the **shadow frame** is `u_j := Fwd (b_X j)`; both record Hodge laws
(`E.exceptionalPreservesHodge`, `S.preserveHodge`) put every `u_j` in the
middle rational (p+1+r, p+1+r) fiber, and `middleRecover_centerStabilize`
(`GSTCrossWorldCertificateTransfer.lean:164`) gives `L u_j = b_X j` exactly.
Since `L∘Fwd = id`, `L` is surjective, and restricting to the middle fiber
(rank–nullity: `L|(middle fiber)` is onto the center fiber because `Fwd`
maps the center fiber into the middle fiber by the two record Hodge laws):
`middle fiber = span(u_j) ⊕ (ker L ∩ middle fiber)`; therefore
**`b_M := (u_0,…,u_{d−1}) ⊕ (any basis of ker L ∩ middle fiber)` is a basis of
the middle fiber** — the *L-adapted* basis.

**Norm-transport lemma.** For a ℚ-linear `L : (M,b_M) → (N,b_N)` with matrix
`A` (i.e. `b_N`-coords of `L y` are `A·(b_M`-coords of `y)`):
for all `y ∈ M`,
`‖L y‖_{b_N,1} ≤ C_L · ‖y‖_{b_M,1}`, `C_L := max_j ∑_i |A_ij|` (max column
ℓ¹-sum, i.e. the ℓ¹→ℓ¹ operator norm); and in the L-adapted basis
`A = [I_d | 0]`, so `‖L y‖_{b_N,1} = ∑_{j<d} |(b_M`-repr y)_j|` **exactly**:
the transported ℓ¹ norm is the partial (shadow-block) ℓ¹ norm, the kernel
block is invisible, and the transport constant is 1.

*Proof.* Column-wise triangle inequality + Hölder; adapted case by expansion. ∎

### I.3 The transfer theorem (F1′) [COMMUTABLE — full Lean spec in Part V]

**THEOREM (F1′, payload from transported ℓ¹ tolerance — no middle
cyclicity).** With `E`, `S`, `hE`, `hS`, a middle certificate `C`, and a
basis `b` of the center fiber `ClassicalHodgeFiber X HX p` of size `d+1`,
assume only: for every `j` there is `y_j` in the span of the middle
certificate's orbit classes with
`∑ i, |b.repr (b j − L y_j) i| < 1`.
Then every rational (p,p) Hodge class of `X` is the class of an actual
native codimension-p cycle on `X` — the F1 payload.

*Proof (glue).* Each `L((C.hodgeOrbit n).1) = transferredHodgeOrbit E S C n`
is the class of the actual native cycle
`nativeCenterFromRationalMiddleCycle E S (C.nativeOrbit n)`
(`transferredHodgeOrbit_cycleClass`, `:210` — **no cyclicity hypothesis**),
and is a fiber element (`transferredHodgeOrbit_hodge`, `:195`). Since `L` is
linear, `L(span(middle orbit classes)) = span(transferred orbit)`, so each
`L y_j` is a ℚ-combination of actual native cycle classes, hence so is every
element of `U_X := span_fiber(transferred orbit)`. The hypothesis says each
`b j` has an `l1`-packet within distance < 1 inside `U_X`; the green
`finiteHilbertTolerance_l1` (`GSTHilbertToleranceL1.lean:16`) gives
`U_X = ⊤` in the fiber; every fiber element is then a rational combination of
native cycle classes, which is the class of one native cycle by ℚ-linearity
of `cycleClass`. ∎

**F1 is the gap-zero special case.** If `C` is Krylov-cyclic in the middle,
the middle orbit span is the whole middle fiber, so `y_j := u_j` (the shadow)
lies in the span with gap `L(u_j − u_j) = 0 < 1`. Hence F1′ ⊇ F1.

**F1′ is STRICTLY stronger (Tier-0 demo, two-method — `compute/frontA_l1_demo*.py`).**
Middle fiber ℚ³ with adapted basis `(u₁,u₂,k)`,
`u₁=(1,0,17)`, `u₂=(0,1,−5)`, `L=[I₂|0]`; certificate orbit `O={u₁,u₂}` closed
under the word operator `T=swap(u₁,u₂)`:
rank[O] = **2** (PARI `matrank`), rank[u₁|u₂|k] = **3** (kernel direction
outside the orbit plane), det[u₁|u₂|u₁] = **0** — the middle certificate is
NOT Krylov-cyclic (F1 dead, even the full 3×3 orbit frame is degenerate);
transported gaps `L(u₁)`=(1,0) and `L(u₂)`=(0,1): gap **0 < 1** at both
center basis vectors — F1′ fires. The kernel direction (0,0,1) was never paid
for. (sympy `frontA_l1_demo.py` = PARI `frontA_l1_demo_pari.py` on every
number.)

### I.4 Where the middle-side check happens

By the norm-transport lemma, in the shadow-adapted middle basis the F1′
hypothesis is checkable as: *the middle orbit span contains packets whose
first `d` coordinates are ℓ¹-close (< 1) to the unit vectors* — the
shadow-block ℓ¹ tolerance. The kernel-block coordinates are unconstrained.
This is the archimedean twin of the 3-adic statement in Law 11 below; the two
share the same meta-law:

**META-LAW (kernel-free transfer).** *The payload transfer to the center only
ever needs the middle certificate to control the center-relevant (shadow)
directions — measured either archimedeanly (ℓ¹ tolerance, Law 7) or
3-adically (unit digits, Law 11). Middle cyclicity, which also spans
ker(recover), is a strictly stronger hypothesis.* [CLASSICAL + Tier-0]

---

## PART II — LAW 8: THE ℓ¹-WIDENED ADELIC WINDOW RETURN [COMMUTABLE]

Law 2 (mixed-modulus window return, `GSTAdelicWindowReturn.lean:46`) demands
witnesses EXACTLY on the windows `decode(a + q·d) ∈ U`. The ℓ¹-widening asks:
what if the witnesses only land NEAR the windows?

**THEOREM (ℓ¹-approximate mixed windows).** Let `b : Module.Basis ι ℚ M`,
`U : Submodule ℚ M`, `a : ι → ℤ`. Assume: for every `q : ℕ` with `1 < q`
there exist `d_q : ι → ℤ` and `v_q ∈ U` with
`∑ i, |b.repr (v_q − decode b (fun i => a i + q * d_q i)) i| < (1:ℚ)/q`.
Then `decode b a ∈ U`.

*Proof.* Suppose not; take the separator `ℓ` killing `U` with
`ℓ (decode b a) ≠ 0`, clear denominators: `D·ℓ(b i) = c i`, charge
`t := ∑ c i a i ≠ 0`, `s_q := ∑ c i d_q i ∈ ℤ`. From `ℓ(v_q) = 0` and the
Hölder chain of `finiteHilbertTolerance_l1` (`max_i |ℓ(b i)| ≤ (∑ i |c i|)/D`,
verbatim pattern of `GSTHilbertToleranceL1.lean:43-56`),
`|t + q·s_q| = D·|ℓ(decode b (a + q d_q))| ≤ (∑ i, |c i|) · (1/q)`.
Choose the window modulus `q := t.natAbs + (∑ i, |c i|).natAbs + 1`: then
`∑|c i|/q < 1`, while `t + q·s_q` is an integer congruent to `t` mod `q`
with `0 < |t| < q`, hence nonzero, so `|t + q·s_q| ≥ 1` — contradiction. ∎

The same argument works for any tolerance schedule `ε_q → 0` in place of
`1/q` (pick `q` after the separator is fixed). The concrete Lean form uses
`1/q`.

**Sharpness (Tier-0, two-method — `compute/frontA_l1_demo*.py`).**
`M = ℚ²`, `U = span{(1,0)}`, target `a = (0,1) ∉ U`: the minimum ℓ¹-gap of
any window witness over `d ∈ [−8,8]²`, integral `v ∈ U` is **exactly 1**
(sympy and PARI box-search agree; structurally `|1 + q·d₂| ≥ 1`). Hence:
* constant tolerance `ε ≡ 1` windows hold at EVERY `q` (witness `d=0, v=0`)
  while `decode a ∉ U` — the constant-radius version of the law is FALSE;
  a vanishing schedule is NECESSARY;
* with `ε_q = 1/q` the windows fail at every `q ≥ 2` (min gap 1 > 1/q), as
  the law demands. The separator readout on this instance: `t = 1`,
`∑|c i| = 1`, window `q = 3`, bound `|t+3s| ≤ 1/3 < 1` with `t+3s ≡ 1 (mod 3)`.
Positive control: for `a = (3,0) ∈ U` the min gap is 0 at `q ∈ {2,3,5}`
(windows exist, law concludes membership — true). This is the exact
archimedean boundary of the return discipline: window witnesses may now miss
by any vanishing ℓ¹-amount.

**Honesty ledger.** Like Law 2, this is an arithmetic membership law
(reformulation engine): on defect channels the witness request remains
HC-equivalent (B8's F2 Doubter verdict is untouched); the discovery is that
the ARITHMETIC discipline of the witnesses is strictly weaker — windows can
be approximate in the archimedean direction while mixed in the moduli. Lean
spec: Part V (`GSTL1AdelicWindow.lean`).

---

## PART III — LAW 9: RADIX-BRITTLENESS OF THE MOD-3 REGULAR-SEED LAW [Tier-0 + CLASSICAL + COMMUTABLE piece]

### III.1 The mission's question, answered negatively with the exact obstruction

*Does every CM-type cubic spectrum with integral model admit a mod-3-regular
frame?* **NO.** 

**The obstruction family.** For `m` not a perfect cube let
`M_m := companion(x³ − m) = [[0,0,m],[1,0,0],[0,1,0]]` and
`T_m := I + 3 M_m = [[1,0,3m],[3,1,0],[0,3,1]]` (integral, so
`PreservesCarry` is automatic in the standard address basis). Then:

1. `charpoly(T_m) = (x−1)³ − 27m = x³ − 3x² + 3x − (1+27m)` — **no rational
   root** (rational roots would make `m` a cube; PARI `polisirreducible = 1`
   for m ∈ {2,3,4,5,6,7,9,10,12}), so `T_m` satisfies every hypothesis of the
   green cubic CM discharge at a rank-3 chart (Cayley–Hamilton gives the
   operator identity; `s₀ = 1+27m`, `s₁ = 3`, `s₂ = 3`).
2. **Symbolic identity (sympy, `compute/frontB_cm_mod3.py` B2):**
   `det[s, T_m s, T_m² s] = 27 · (a³ + m b³ + m² c³ − 3 m a b c)`
   (column operations `det[s, (I+3M)s, (I+3M)²s] = 27·det[s, Ms, M²s]` and the
   Moore determinant of the companion; both identities verified symbolically
   AND at 50 seeded random seeds by PARI per `m ∈ {2,5,12}`).
   Hence **every** orbit-frame determinant is divisible by 27: the mod-3
   regular-seed locus is **empty** for every integral seed — the mod-3 law of
   `GSTMod3RegularSeed` can never fire on `T_m`.
3. Two-method census (sympy + PARI exhaustive over all 27 seed residues):
   regular seeds mod 3 = **0/27** for `m ∈ {2,5}`. ✔ obstruction confirmed.

So the answer is FALSE, and the exact obstruction is:

**THEOREM (regular-frame criterion).** For `T ∈ M_n(ℤ)` and a prime `q`:
a `q`-regular seed exists (i.e. `det[s, Ts, …, T^{n−1}s] ≢ 0 mod q` for some
integral `s`) **iff `T mod q` is a cyclic matrix over 𝔽_q** (equivalently its
rational canonical form mod q is one companion block; equivalently some seed
is a cyclic vector). Consequently:
(a) if `charpoly(T)` is squarefree mod `q` then regular seeds exist
    (every irreducible factor of the char poly divides the min poly; squarefree
    ⟹ min = char ⟹ cyclic);
(b) if `T mod q` is non-cyclic then `charpoly(T)` has a repeated factor mod
    `q`, hence **`q | disc(charpoly T)`**: the bad radix set is finite and
    computable — *the good radix set is cofinite*. [CLASSICAL]

### III.2 The two cyclicity gates are incomparable — and the union has a gap

Density tables of regular seed residues `det[s,Ts,T²s] ≢ 0 mod q`
(Tier-0, two-method, sympy brute + PARI brute over all `q³` residues):

| fixture | q=2 | q=3 | q=5 | q=7 | q=11 | q=13 |
|---|---|---|---|---|---|---|
| frozen fold (25,−14,−625) | **0**/8 | **12**/27 = 4/9 | **0**/125 | 288/343 | 1200/1331 | 1728/2197 |
| T₂ = I+3·comp(x³−2) | **4**/8 = 1/2 | **0**/27 | 96/125 | 342/343 | — | — |
| T₅ = I+3·comp(x³−5) | 3/8 | **0**/27 | 100/125 = 4/5 | 342/343 | — | — |
| gap fixture I+3·comp(x³−1) | 3/8 | **0**/27 | — | — | — | — |

Reading of the columns:

* **Frozen fold** (the campaign's workhorse): char poly `(x−25)(x²+14x+625)`
  HAS the rational root 25 — the rank-3 cubic discharge hypothesis fails for
  it (its CM pair is a rank-2 discharge matter); mod-3 regularity is 4/9
  (B8's Law-1 locus reproduced as control, two-method). Its orbit-frame
  determinant is `1600·a·(b² − 14bc + 625c²)` (sympy B1 symbolic identity =
  B8's formula), divisible by `2⁶·5²`: mod-2 and mod-5 regularity are **0**
  — the frozen fold is dead at radices 2 and 5, alive at 3, 7, 11, 13.
* **T_m family**: the mirror image — cubic discharge alive, radix-3 dead.
  The two gates are **incomparable**; neither subsumes the other.
* **Bad primes obey the discriminant law**: `disc(frozen) = −2²⁰·3²·5⁴`
  (sympy: −5898240000), non-cyclic reductions {2,5} ⊆ {2,3,5} = primes | disc;
  `disc(T_m) = −3⁹m²` (PARI factor: m=2 → −1·2²·3⁹; m=5 → −3⁹·5²), non-cyclic
  reduction {3} ⊆ {3} ∪ primes(m). Good primes may divide the discriminant
  (T₂ at q=2 is cyclic though 2 | disc) — the bad set is a subset, exactly as
  the criterion says.
* **The gap fixture** `I + 3·comp(x³−1)`: char poly `(x−4)(x²+x+7)` = rational
  root 4 + CM pair `−½ ± 3√3/2·i` (PARI `polroots`) with `disc = −3⁹` and
  `T ≡ I (mod 3)`. At this fixture BOTH green gates die at radix 3: the cubic
  discharge (rational root 4) and the mod-3 regular-seed law (density 0/27);
  cyclicity over ℚ still holds with good seeds (mixed spectrum, min poly =
  char poly over ℚ). **The radix-2 rescue: `T mod 2` is cyclic** (census: T,
  density 3/8) — the regular-seed mechanism revives at another radix.

### III.3 The adelic rescue law [CLASSICAL + Tier-0]

**LAW (base-free regular seeds).** For any integral fold/word operator `T`
with `disc(charpoly T) ≠ 0` (automatic for CM-pair spectra and irreducible
cubics), the regular-seed gate of `GSTMod3RegularSeed` is available at every
prime `q ∤ disc(charpoly T)`, the bad radix set is contained in the finite
divisor set of the discriminant, and the regular-seed density at a good
radix `q` equals `1 − N_q/q^n` where `N_q` counts the 𝔽_q-points of the
Krylov determinant hypersurface (computed above for the fixtures: 4/9 at
q=3, 1/2 at q=2 for T₂, 288/343 at q=7 for the frozen fold, …). *The mod-3
law is base-3-brittle; its adelic closure is the prime-parameter family, and
this composes with the mixed-modulus window discipline of Law 2 (the return
side already allows the radix to vary with the modulus; now the certificate
side may vary the radix with the operator).* The committable piece is
`GSTPrimeRadixRegularSeed` — Part V spec: the corpus's `cyclic_of_mod3_regular_frame`
with `ZMod 3` generalized to `ZMod p`, `p` prime (the solve step
`exists_mod3_unit_solve` becomes unit-mod-p: `det % p ≠ 0` ⟹ `∃ t s, t·det =
1 + p·s` by Euclid; same `decode` arithmetic, same green landing
`cyclic_of_native_worldtrace_unit_orbit`).

---

## PART IV — LAW 10: MIXED-RADIX CAPACITY DOMINATION — NO ENLARGEMENT [COMMUTABLE + CLASSICAL + Tier-0]

### IV.1 The mission's question

*Does the adelic (mixed-modulus) return law enlarge the recurrent label
population — is there a mixed-radix label family bigger than the ternary
one with the same negligibility discipline, discharging more live charts
(`3^n < |recurrentLabels|` vs `6^n < |rec_6|`)?*

**Answer: the population grows, the threshold grows faster, and the mixed
discharge is logically dominated — the composite radix NEVER enlarges the
discharge frontier.** Three precise statements (all with only the corpus's
`mono`+`unions` negligibility discipline):

**LAW 10a (carrier embeddings — the population does grow).**
`|rec_6| ≥ |rec_3|` and `|rec_6| ≥ |rec_2|`.
*Proof.* If the ternary label `w` is realized at world `s` by the integral
packet `c`, then `z := 4c` satisfies `z ≡ 0 (mod 2)`, `z ≡ w (mod 3)`,
`packet(z) = 4·packet(c) ∈ U_s` — so the mixed label `CRT(0,w)` is realized
wherever `w` is; recurrence transfers upward (mono). `w ↦ CRT(0,w)` is
injective (CRT). The same with `z := 3a` embeds `rec_2`. Note the corpus's
carrier `w = 3a + 4c` (`GSTCardinalMixedRadixCapacity.lean:74`) is exactly
this pair of carrier maps; the general coprime carriers are
`L = m·(m⁻¹ mod k)` (kills `m`, is 1 mod `k`) and `L′ = k·(k⁻¹ mod m)`. ∎

**LAW 10b (CRT bound).** `|rec_6| ≤ |rec_2| · |rec_3|`.
*Proof.* A mixed-recurrent label has both components recurrent: the
realization set of the mixed label is a subset of each component's
(`z ≡ mixed label (mod 6)` ⟹ `z ≡ component (mod 2, 3)` — the
`map_intCast` computation of `mixedRadixEquiv`, `:45-53`), and non-smallness
of the subset forces non-smallness of the superset. The component map is
injective by CRT. ∎

**LAW 10c (domination dichotomy — the operative law).**
`6^n < |rec_6|` ⟹ `2^n < |rec_2|` **or** `3^n < |rec_3|`.
*Proof.* If `|rec_2| ≤ 2^n` and `|rec_3| ≤ 3^n` then by 10b
`|rec_6| ≤ 2^n·3^n = 6^n` (`packet_mixed_reconstruct`,
`CardinalWorldsV2.lean:113`, the corpus's own `change 6^n = 2^n*3^n` step at
`GSTCardinalMixedRadixCapacity.lean:184-185`). ∎

**Corollary (no capacity enlargement).** Whenever the corpus's
`native_top_of_recurrent_mixed_capacity` (`:308`) fires
(`6^n < |rec_6|` ⟹ `central = ⊤`), one of its prime siblings
`native_top_of_recurrent_prime_capacity` (`:293`) already fired at radix 2 or
3. The composite radix is a convenient packaging, never a stronger gate.

### IV.2 Honest model instances (Tier-0, two-method — `compute/frontC_capacity*.py`)

Rank-2 chart (`n = 1`), `M = ℚ²`, `S = ℕ` partitioned into infinite classes,
`small = finite`, each class carrying the rank-1 native span of its
direction (the returnLaw forces `central ⊇ span` of the cofinal directions):

| instance | directions | \|rec_2\| (thr > 2) | \|rec_3\| (thr > 3) | \|rec_6\| (thr > 6) | fires |
|---|---|---|---|---|---|
| A | (1,2), (4,5), (1,5) | **4** → binary | 3 → silent | **12** → mixed | mixed **via binary**; ternary silent |
| B | (1,2), (1,4) | 2 → silent | **5** → ternary | **10** → mixed | mixed **via ternary**; binary silent |
| C | (1,2) | 2 → silent | 3 → silent | 6 → silent | nothing fires |

sympy = PARI on every count (12, 3, 4, 10, 5, 2, 6, 6, 3, 2). All three
corners satisfy 10a/10b/10c (`|rec_6| ≤ |rec_2|·|rec_3|` with equality on A
and B; mixed ⟹ prime everywhere; instance C shows the laws correctly stay
silent when `central` is proper). Instance A is the extremal case of my
initial wrong intuition — the mixed law fires while the ternary law is
silent, but the binary law fires, exactly as the dichotomy demands.

### IV.3 The two adelic axes behave OPPOSITELY (the clarifying law)

* **Window axis** (single world, one address, many moduli, existential
  witnesses, separator fires at one well-chosen modulus — Law 2, and Law 8's
  ℓ¹-widening): mixed moduli are a genuine weakening; the moduli may vary
  per witness and the arithmetic still returns exact membership.
* **Capacity axis** (many worlds, one radix, counting threshold —
  `units_of_recurrent_capacity`, `native_top_of_recurrent_*`): mixing radices
  is dominated by the primes; counting can never beat the threshold shift.

**META-STATEMENT.** *Adelic mixing helps exactly where the discipline is
existential (windows) and is void where the discipline is cardinal
(capacity).* This is the sharp answer to the mission's Front C, and it
bounds all future "bigger label family" proposals: any composite-radix
discharge factors through a prime discharge.

---

## PART V — COMMUTABLE MODULE SPECS (exact Lean signatures, green consumers, expected axioms)

### V.1 `GSTToleranceTransferL1.lean` (Law 7, F1′) — ~90–120 lines

```lean
import GSTHilbertToleranceL1
import GSTCrossWorldCertificateTransfer

namespace GSTToleranceTransferL1
open GSTCrossWorldCertificateTransfer

-- (a) the center-side tolerance law: pure glue, tolerance + F2 cycleClass.
theorem payload_of_center_l1_tolerance
    {X Y M : SmoothProjectiveComplexScheme} {HX HY HM : HodgeBigradedBettiData _}
    {p r : ℕ} (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (hE : CenterRecoverPreservesHodge E) (hS : BettiRecoverPreservesHodge S)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r))
    {d : ℕ} (b : Module.Basis (Fin (d+1)) ℚ (ClassicalHodgeFiber X HX p))
    (h : ∀ j : Fin (d+1), ∃ v ∈ Submodule.span ℚ (Set.range fun n : ℕ =>
        (⟨transferredHodgeOrbit E S C n,
           transferredHodgeOrbit_hodge E S hE hS C n⟩ :
          ClassicalHodgeFiber X HX p)),
        ∑ i, |b.repr (b j - v) i| < 1) :
    ∀ alpha : RationalSingularCohomology HX.analytification (2*p),
      alpha ∈ rationalHodgeSubspace (HX.hodgeBigrading p) →
        ∃ Z : codimensionCycles X.X p, HX.cycleClass p Z = alpha

-- (b) the middle-side bridge: packets in the middle orbit span transfer.
-- (span-image lemma: LinearMap.map_span over middleRecoverBetti; the Hodge
--  membership of L y follows summand-wise from transferredHodgeOrbit_hodge
--  plus Submodule closure, since L((C.hodgeOrbit n).1) is definitionally
--  transferredHodgeOrbit E S C n.)
theorem transferred_tolerance_packet
    (E S hE hS C b ...) (y : RationalSingularCohomology HM.analytification (2*(p+1+r)))
    (hy : y ∈ Submodule.span ℚ (Set.range fun n : ℕ => (C.hodgeOrbit n).1)) :
    ⟨middleRecoverBetti E S y, ...hodge...⟩ ∈ Submodule.span ℚ (Set.range fun n : ℕ =>
      (⟨transferredHodgeOrbit E S C n, transferredHodgeOrbit_hodge E S hE hS C n⟩ :
        ClassicalHodgeFiber X HX p))
-- span-image lemma: LinearMap.map_span over middleRecoverBetti; Hodge
-- membership for combinations via transferredHodgeOrbit_hodge + Submodule
-- closure (every summand is the fiber-attached transferred vector).

-- (c) F1′: the composed kernel-free gate. (The fiber-attachment membership
-- for `middleRecoverBetti E S y` is the one produced by (b); the honest
-- statement carries it explicitly.)
theorem hodgePayload_of_transferred_l1_tolerance
    (E S hE hS C b)
    (htol : ∀ j : Fin (d+1), ∃ y ∈ Submodule.span ℚ
        (Set.range fun n : ℕ => (C.hodgeOrbit n).1),
        ∃ hy : middleRecoverBetti E S y ∈ rationalHodgeSubspace (HX.hodgeBigrading p),
        ∑ i, |b.repr (b j - (⟨middleRecoverBetti E S y, hy⟩ :
          ClassicalHodgeFiber X HX p)) i| < 1) :
    ∀ alpha ∈ rationalHodgeSubspace (HX.hodgeBigrading p),
      ∃ Z : codimensionCycles X.X p, HX.cycleClass p Z = alpha

-- (d) F1 as the gap-zero special case: middle cyclicity gives exact shadows.
theorem transferred_tolerance_of_middle_cyclic
    (E S hE hS C hCyc b) :  -- gap-0 packets y_j := centerStabilizeBetti E S (b j)
    htol-with-gap-zero  -- middleRecover_centerStabilize closes each gap to 0
```

Green pieces consumed: `finiteHilbertTolerance_l1`
(GSTHilbertToleranceL1.lean:16), `transferredHodgeOrbit_cycleClass` (:210),
`transferredHodgeOrbit_hodge` (:195), `middleRecover_centerStabilize` (:164),
`centerStabilizeBetti` (:147) + the two record Hodge laws
(GSTUniversalChowRetractToTarget.lean:923, :1064). No new geometry; the
hypothesis of (c) is strictly weaker than `C.IsKrylovCyclic` (Part I.3 demo).
Expected axiom profile: `[propext, Classical.choice, Quot.sound]`.

### V.2 `GSTL1AdelicWindow.lean` (Law 8) — ~80–100 lines

```lean
import GSTAdelicWindowReturn   -- separator route + decode readouts

namespace GSTL1AdelicWindow
open GSTNativeWorldtraceSourceReturn GSTClassicalHodgeAtomicAnnihilator

theorem mem_of_approximate_mixed_windows
    {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
    (b : Module.Basis ι ℚ M) (U : Submodule ℚ M) (a : ι → ℤ)
    (hwindow : ∀ q : ℕ, 1 < q → ∃ d : ι → ℤ, ∃ v ∈ U,
      ∑ i, |b.repr (v - decode b (fun i => a i + (q:ℤ) * d i)) i| < (1:ℚ)/(q:ℚ)) :
    decode b a ∈ U
-- proof: GSTAdelicWindowReturn.lean:46-84 verbatim + the Hölder chain of
-- GSTHilbertToleranceL1.lean:43-56 (argmax bound |ell z| <= max|ell(b i)|*l1(z));
-- window modulus q := t.natAbs + (Finset.univ.sum fun i => |c i|).natAbs + 1;
-- conclude |t + q*s| < 1 while t + q*s ≡ t (mod q), 0 < |t| < q, nonzero integer.

theorem actual_source_of_approximate_mixed_windows
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] M) (b : Module.Basis ι ℚ M) (alpha : M) (D : ℕ) (hD : 0 < D)
    (a : ι → ℤ) (ha : (D : ℚ) • alpha = decode b a)
    (hwindow : ∀ q : ℕ, 1 < q → ∃ (Z : A) (d : ι → ℤ),
      ∑ i, |b.repr (cl Z - decode b (fun i => a i + (q:ℤ) * d i)) i| < (1:ℚ)/(q:ℚ)) :
    ∃ Z : A, cl Z = alpha
-- (a real approximate window witness per modulus; same one-clearing-factor
--  step as GSTAdelicWindowReturn.lean:89-105 over the membership law.)
```

Same-tier as `GSTAdelicWindowReturn` (arithmetic law). Expected axioms:
`[propext, Classical.choice, Quot.sound]`. The general vanishing-schedule
form (any `ε_q → 0`) is a one-line variant — record as a comment, implement
`1/q` for a fixed concrete schedule.

### V.3 `GSTRadixCapacityDomination.lean` (Law 10) — ~70–100 lines

```lean
import GSTCardinalMixedRadixCapacity
import CardinalWorldsV2

namespace GSTRadixCapacityDomination
open GSTCardinalMixedRadixCapacity

-- label-level CRT: component map is injective (ZMod.chineseRemainder coprime 2 3,
-- per coordinate; Equiv.comp of mixedRadixEquiv-style computations :45-103).
theorem radixRecurrentLabels_mixed_inj {S : Type*} {n : ℕ}
    (small : Set S → Prop) (mono : ...) (unions : ...)
    (b : Module.Basis (Fin n) ℚ M) (U : S → Submodule ℚ M) :
    Function.Injective (fun v : radixRecurrentLabels 6 small b U =>
      (⟨(fun i => (e (v.1 i)).1, ...⟩ : radixRecurrentLabels 2 small b U),
       ⟨(fun i => (e (v.1 i)).2, ...⟩ : radixRecurrentLabels 3 small b U))
-- membership: mixed realization set ⊆ each component's realization set
-- (map_intCast computation, GSTCardinalMixedRadixCapacity.lean:47-53 pattern);
-- recurrence transfer by mono.

theorem radixRecurrentLabels_mixed_card_le {S n} (small mono unions b U) :
    Nat.card (radixRecurrentLabels 6 small b U) ≤
      Nat.card (radixRecurrentLabels 2 small b U) *
      Nat.card (radixRecurrentLabels 3 small b U)
-- injection into the product + Nat.card_prod (Fintype.ofFinite pattern of
-- GSTCardinalTernaryCapacity.lean:58-65).

theorem prime_discharge_of_mixed_discharge {S : Type*} {n : ℕ}
    (small mono unions) (b : Module.Basis (Fin (n+1)) ℚ M)
    (U : S → Submodule ℚ M)
    (h : 6^n < Nat.card (radixRecurrentLabels 6 small b U)) :
    2^n < Nat.card (radixRecurrentLabels 2 small b U) ∨
    3^n < Nat.card (radixRecurrentLabels 3 small b U)
-- by_contra + radixRecurrentLabels_mixed_card_le +
-- CardinalWorldsV2.packet_mixed_reconstruct n (change 6^n = 2^n * 3^n,
-- the GSTCardinalMixedRadixCapacity.lean:184-185 step).

theorem central_top_of_mixed_discharge ... (central) (returnLaw)
    (h : 6^n < Nat.card (radixRecurrentLabels 6 small b U)) :
    central = ⊤
-- radixRecurrent dichotomy + native_top_of_recurrent_prime_capacity (2 or 3).

-- positive half (Law 10a): the carrier embeddings give the population growth.
theorem carrier_embedding_ternary {S n} (small mono unions b U) :
    Nat.card (radixRecurrentLabels 3 small b U) ≤
      Nat.card (radixRecurrentLabels 6 small b U)
-- w ↦ CRT(0,w), witness packet z = 4c (4 ≡ 0 mod 2, 4 ≡ 1 mod 3);
-- integerPacket_mul + U.smul_mem, the :74-103 computation pattern.
theorem carrier_embedding_binary ... -- z = 3a (3 ≡ 1 mod 2, 3 ≡ 0 mod 3)
```

Expected axioms: `[propext, Classical.choice, Quot.sound]`. This module turns
the corpus's mixed discharge into a corollary of the prime discharges and
records the exact population sandwich `max(|rec_2|,|rec_3|) ≤ |rec_6| ≤ |rec_2|·|rec_3|`.

### V.4 `GSTPrimeRadixRegularSeed.lean` (Law 9's committable half) — ~90 lines

```lean
import GSTHodgeNativeWorldtraceOrbit
namespace GSTPrimeRadixRegularSeed
-- copy of GSTMod3RegularSeed.lean with (3 : ℤ) → (p : ℤ), [Fact (Nat.Prime p)]:

theorem exists_modp_unit_solve {n : ℕ} [Fact (Nat.Prime p)] (F : Matrix (Fin n) (Fin n) ℤ)
    (hdet : F.det % (p:ℤ) ≠ 0) (j : Fin n) :
    ∃ c d : Fin n → ℤ, ∀ i, (∑ k, F i k * c k) = (if i = j then 1 else 0) + p * d i
-- t := (F.det % p)⁻¹ in {1..p-1} (Euclid), adjugate solve; the mod-3 proof's
-- hu1 branch (GSTMod3RegularSeed.lean:100-104) generalizes.

theorem decode_p_smul (b : Module.Basis ι ℚ M) (d : ι → ℤ) :
    decode b (fun i => p * d i) = (p:ℚ) • decode b d

theorem cyclic_of_modp_regular_frame  -- verbatim cyclic_of_mod3_regular_frame
    (C : RealizedCorrespondenceKrylovCertificate V H p_codim)
    (b : Module.Basis (Fin n) ℚ (ClassicalHodgeFiber V H p_codim))
    (hT : PreservesCarry b C.hodgeOperator) (F : Matrix (Fin n) (Fin n) ℤ)
    (hF : ∀ k, C.hodgeOrbit k.val = decode b (fun i => F i k))
    (hreg : F.det % (p:ℤ) ≠ 0) : C.IsKrylovCyclic
```

Makes the corpus's Law 1 base-free in Lean — the certificate side may vary
the radix with the operator (Part III's adelic closure; the mod-3 law's 4/9
locus is the p=3 fiber of a prime-parameterized density). Expected axioms:
`[propext, Classical.choice, Quot.sound]`.

### V.5 (optional, small) `GSTTransferredMod3Units.lean` (Law 11) — ~50 lines

```lean
theorem hodgePayload_of_transferred_mod3_units
    (E S hE hS C b)   -- b : Basis (Fin (d+1)) ℚ (ClassicalHodgeFiber X HX p)
    (hunit : ∀ j : Fin (d+1), ∃ y ∈ Submodule.span ℚ
        (Set.range fun n : ℕ => (C.hodgeOrbit n).1),
        ∃ e : Fin (d+1) → ℤ,   -- shadows addressed in the center basis:
        middleRecoverBetti E S y = (b j : _) + (3:ℚ) • decode b e) :
    ∀ alpha ∈ rationalHodgeSubspace (HX.hodgeBigrading p),
      ∃ Z : codimensionCycles X.X p, HX.cycleClass p Z = alpha
-- glue: L(span middle orbit) = span(transferred) ⊆ native classes;
-- actual_source_of_unit_digit_sources (GSTNativeWorldtraceSourceReturn:221)
-- applied to U.subtype (the GSTHodgeNativeWorldtraceOrbit.lean:123-140
-- maneuver) closes the fiber; linearity assembles the payload.
```

The 3-adic twin of V.1: shadow-block mod-3 unit digits in the middle orbit
span transfer to center unit-digit witnesses; kernel block free; no middle
cyclicity. Demo (Part I.3 orbit, Tier-0): shadow block of the orbit frame is
the identity — det ≡ 1 (mod 3) — while the middle certificate is non-cyclic.

---

## PART VI — WHAT THIS MEANS FOR SOURCE BIRTH (the live frontier)

1. **Weaker certificate-side requests at live charts.** F1′/Law 11 replace
   "the middle certificate must be Krylov-cyclic" (which pays for the kernel
   of the two-step recovery) by pointwise, kernel-free conditions: ℓ¹
   tolerance (< 1) or mod-3 unit digits, in each case measured only on the
   shadow directions. A middle certificate whose orbit never leaves a proper
   subspace of the middle fiber still delivers the full center payload
   (Tier-0 demo). In D-fold language: the permanent-source wave only needs
   the center-relevant channels of its response.
2. **Weaker witness-side arithmetic.** Law 8 lets the window witnesses of
   the adelic return miss by any vanishing ℓ¹-amount: congruence mod q up to
   archimedean error 1/q, mixed moduli, one (approximate) witness per
   modulus. Sharpness is computed: constant tolerance is vacuous, vanishing
   is exactly right.
3. **Base-free seeds.** Law 9 shows the mod-3 regular-seed law is one fiber
   of a prime-parameterized family; the bad radix set of any integral fold
   divides its characteristic discriminant (cofinite good set); the frozen
   fold itself is dead at radices 2 and 5 and lives at 3 and 7 — radix
   choice is now part of the seed search, and the mixed-modulus window
   discipline already permits the radix to vary.
4. **No cardinal laundering.** Law 10 closes the "bigger label family"
   direction permanently: composite-radix capacity discharges factor through
   prime discharges; adelic mixing helps on the existential (window) axis
   and is void on the cardinal (capacity) axis. Every future capacity
   proposal must be checked against this domination.

None of these touch the HC defect wall (B8 F1/F2b: on defect channels the
witness request IS HC); they shrink the arithmetic and structural overhead
on the supply side of `D = 0 ∧ supply`, which is where the campaign's live
frontier sits.

## PART VII — HONEST LIMITS / NEXT ROUND

* Laws 7/8/11 are transfer/arithmetic laws: witness SUPPLY remains the
  geometric frontier; F1′ needs the middle orbit to genuinely shadow-cover
  the center frame (an HC-grade request on defect channels).
* Law 9's classical criterion (squarefree ⟹ cyclic reduction) is likely
  Mathlib-reachable (`minpoly`/`charpoly` API) but was not formalized here;
  the T_m family and all densities are Tier-0 evidence, the general
  statements are classical.
* The domination law is proved classically here with a Lean spec; the
  model instances are finite-rank, rank-2 charts — the counting statements
  are rank-general (the Lean statements are), the instances are not.
* Suggested next round: (i) implement V.1–V.4 (all are glue; V.3 is the
  cheapest and closes a corpus-level redundancy); (ii) run the F1′ gate on
  the corpus's actual middle-world fixtures (Weil fixture 625/25/−14/−625
  spectrum) to find the first genuinely non-cyclic middle certificate that
  still delivers a center payload; (iii) a radix-search tool for integral
  folds: given T, output the good-radix table + densities (the two-method
  scripts here are the prototype).

The engine never stops; it never lies.
