# W2-D build — division / graph transport / N-hole route

Repo `repos/HC-PROOF`, branch `glm53/universal-gst-word`, HEAD `7b1d690a` over base `ed3f1f9f`.
Read-only; no repository code executed. Import closures were computed by a text scan of
`import` lines (`/tmp/w2d/closure.py`, `python3 -I`). Line numbers refer to HEAD.

## 0. Answer

1. **No file of this route constructs a correspondence word.** `RealizedCorrespondenceWord`,
   `RealizedCorrespondenceKrylovCertificate`, `codimensionCycles`, `cycleClass`,
   `HodgeBigradedBettiData`, `SmoothProjectiveComplexScheme`, `NativeGSTSingleFoldOrbitLaw`
   have zero occurrences in GSTPermanentDivision, GSTNavigationDivisionReadTransport,
   GSTOwnerExoticNHole, GSTHodgeWaveAllNHoleReadout, GSTHZColumnsDivision,
   GSTExoticDefectOperator, GSTOwnerExoticNavigation, GSTOwnerExoticGraphWave,
   GSTOwnerExoticPersistentWave. None of these nine, nor GSTPermanentGeometryReserve, nor
   GSTOwnerExoticGluing/MixedReceipt/Stage2G, is in the 247-module import closure of
   GSTHodgeProofSpine (that closure does contain GSTCanonicalSevenAxisBridge, via
   GSTClassicalHodgeExactClayStatement ← … ← GSTTransferBridge).
2. The only route file typed over the target is GSTPermanentGeometryReserve. Its program
   (:90) folds by the identity; its strict program (:1032) folds by `C.word`, a field of a
   supplied certificate. The exotic branch touches the target only through the supplied
   structure `ChartJet` (GSTOwnerExoticStage2G.lean:23-48), which has no word field.
3. The route's operators (`defectOperator`, `successorFold`, `coefficientFold`, `chartRead`,
   the permanent-division defect `id − C ∘ L`) act on `Fin s.holes → ℚ` or on abstract
   modules, and depend on free variables `(s, κ, C, q, …)`. They are target-independent
   because they are not typed on any target; none is a word on X.
4. **No N-hole discharge produces a cycle on the original X.** The abstract births return an
   element of an abstract module `A0`; the defect operator, the HZ landing and the all-N
   readout conclude on hole coordinates. The only original-X outputs are
   `Fiber H p ≤ LinearMap.range (H.cycleClass p)` (GSTOwnerExoticStage2G.lean:52-55, a cycle
   for each target class with class-dependent witnesses) and the honest native surjectivity
   of the permanent reserve (GSTPermanentGeometryReserve.lean:84,159). Neither is
   `NativeGSTSingleFoldOrbitLaw`.

## 1. Objects and exact statements

### 1.1 The objects (Lean quoted)

- **Shape / hole / channel** — `waves/GSTNCohomology.lean:74-80`
  `structure NShape where holes : Nat | channel : Fin holes → Nat | distinct : ∀ i j : Fin holes, i ≠ j → channel i ≠ channel j`.
  A "hole" is an index `i : Fin s.holes`; its "channel" is the natural `s.channel i`.
- **Hole coordinates** — `waves/GSTNCohomologyV3.lean:27`
  `abbrev HoleCoordinates (s : NShape) := Fin s.holes → ℚ`; `:30`
  `def independentHoleBasis (s) (i) : HoleCoordinates s := fun j => if i = j then 1 else 0`;
  `:65` `def towerHoleCoefficients (R : Nat) (s : NShape) : HoleCoordinates s := fun i => (waveIIAmplitude R (s.channel i) : ℚ)`
  with `waves/GSTNCohomology.lean:104` `waveIIAmplitude R p := ((R / 3 ^ p) % 3 : ℤ) - ((R / 3 ^ (p + 1)) % 3 : ℤ)`;
  `:458` `def navigationGatedHoles (s) (κ : Fin s.holes → ℚ) (v) : HoleCoordinates s := fun i => κ i * v i`.
- **Navigation read** — `GSTOwnerExoticNavigation.lean:17` `def gateMatrix (s) (κ) : Fin s.holes → Fin s.holes → ℚ := fun j i => if i=j then κ j else 0`;
  `GSTOwnerExoticMixedReceipt.lean:20` `def receipt (M : J → I → ℚ) : (I → ℚ) →ₗ[ℚ] (J → ℚ) := ⟨fun c j => ∑ i, M j i * c i, …⟩`;
  `GSTExoticDefectOperator.lean:75` `def navigationRead (s) (κ) : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s := receipt (gateMatrix s κ)`;
  `:80` `navigationRead s κ c i = κ i * c i`. `GSTNavigationDivisionReadTransport.lean:110` and
  `GSTHZColumnsDivision.lean:170` define the identical `chartRead := receipt (gateMatrix s κ)`.
- **Successor fold** — `GSTCardinalDefectTermination.lean:119`
  `def successorFold (k : ℕ) : (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℚ) := ⟨fun x i => if h : (i : ℕ) + 1 < k then x ⟨(i : ℕ) + 1, h⟩ else 0, …⟩`;
  `:134` `def liveCutoff {k} (x : Fin k → ℚ) : ℕ := ((Finset.univ : Finset (Fin k)).filter (fun i => x i ≠ 0)).sup (fun i => (i : ℕ) + 1)`;
  `:68` `structure CardinalWaveDefect (B) where defect : Module.End ℚ B | waveIndex : B → ℕ | annihilation : ∀ x, waveIndex x = 0 → defect x = 0 | recurrence : ∀ x, 0 < waveIndex x → waveIndex (defect x) < waveIndex x`.
- **Defect operator** — `GSTExoticDefectOperator.lean:105`
  `def defectOperator (s) (κ) : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s := (navigationRead s κ).comp ((successorFold s.holes).comp (navigationRead s κ))`;
  `:110` `defectOperator s κ c i = κ i * (if h : (i : ℕ) + 1 < s.holes then κ ⟨(i : ℕ) + 1, h⟩ * c ⟨(i : ℕ) + 1, h⟩ else 0)`.
  `:92` `def navigationReserve (s) (κ) : Submodule ℚ (HoleCoordinates s) := LinearMap.range (navigationRead s κ)`.
  The assignment's "Π = id − δ" is `GSTExoticSpaceConstruction.lean:18` `def satelliteRead (E) := LinearMap.id - E`.
- **"Division" has three unrelated meanings in the route.**
  (i) GSTPermanentDivision.lean:43 divides a probe reading: `extend C q L i d := L + ((q i).comp (defect C L)).smulRight ((q i (C (pulse C L d)))⁻¹ • pulse C L d)`.
  (ii) GSTHZColumnsDivision.lean:187 divides by the gate: `nativeDivisionColumn T j := fun i => if h : κ i ≠ 0 then T i j / κ i else 0`.
  (iii) GSTNavigationDivisionReadTransport.lean:22,25 calls `digit3 R p := R / 3^p % 3` and `carry4 R p := (4 * (R % 3^p)) / 3^p` (GSTCanonicalSevenAxisBridge.lean:22,25) "the owner's division coordinates".
- **Packet / permanent reserve** — `GSTPersistentDFoldCore.lean:31` `abbrev Sigma (I) := GSTCardinalIndexedNativeHodge.FinitePacket I` (= `I →₀ ℚ`, GSTCardinalIndexedNativeHodge.lean:41);
  `:121` `def holePacket (s) (label : Fin s.holes → I) (c : HoleCoordinates s) : Sigma I := ∑ j, Finsupp.single (label j) (c j)`;
  `GSTPermanentGeometryReserve.lean:34` `abbrev Chart := SmoothProjectiveComplexScheme × ℕ`, `:38` `abbrev GeometricAddress := Σ k : Chart, CodimensionPoint k.1.X k.2`, `:42` `abbrev Address := Option GeometricAddress`, `:44` `abbrev PermanentSigma := GSTPersistentDFold.Sigma Address`.

### 1.2 Permanent division — `GSTPermanentDivision.lean` (`variable {D : Type u} {H : Type v} {I : Type w} [AddCommGroup H] [Module ℚ H] (C : Packet D →ₗ[ℚ] H) (q : I → H →ₗ[ℚ] ℚ) (L : H →ₗ[ℚ] Packet D)`; `H` here is an abstract module, not Hodge data)

| line | declaration |
|---|---|
| 32 | `def defect : H →ₗ[ℚ] H := LinearMap.id - C.comp L` |
| 36 | `def pulse (d : D) : Packet D := Finsupp.single d 1 - L (C (Finsupp.single d 1))` |
| 53 | `structure Pinned (T : Finset I) (U : Finset D) : Prop` with `count : U.card ≤ T.card`, `localize : ∀ x d, d ∉ U → L x d = 0`, `pin : ∀ x i, i ∈ T → q i (defect C L x) = 0`, `silent : ∀ x, (∀ i ∈ T, q i x = 0) → L x = 0` |
| 116 | `def Request (C) (q) (S : Finset I) (x : H) (L) (i : I) (d : D) : Prop := i ∈ S ∧ (q i (defect C L x) ≠ 0 ∨ ¬ ∃ j ∈ S, q j (defect C L x) ≠ 0 ∧ ∃ a, q j (C (pulse C L a)) ≠ 0) ∧ q i (C (pulse C L d)) ≠ 0` |
| 129 | `structure Landing (C) (q) (S) (x) (T) (U) (L) : Prop extends Pinned C q L T U` with `inside : T ⊆ S`, `trace : Run C q S x T.card L`, `stopped : ∀ i d, ¬ Request C q S x L i d` |
| 138 | `theorem finish (fuel : ℕ) (h : Pinned C q L T U) (ht : T ⊆ S) (hr : Run C q S x T.card L) (budget : S.card ≤ T.card + fuel) : ∃ T U L, Landing C q S x T U L` |
| 158 | `theorem navigate (C) (q) (S : Finset I) (x : H) : ∃ T U L, Landing C q S x T U L` |
| 225 | `theorem Landing.full (h : Landing C q S x T U L) (sep : ∀ y : H, (∀ i ∈ S, q i y = 0) → y = 0) : (C (L x) = x ↔ ∃ a : Packet D, C a = x) ∧ (∀ n : ℕ, (defect C L)^[n+1] x = 0 ↔ C (L x) = x)` |
| 242 | `theorem integral_packet (a : Packet D) : ∃ m : ℕ, 0 < m ∧ ∃ z : D →₀ ℤ, ∀ d, (z d : ℚ) = (m : ℚ) * a d` |

The controller `L` is indexed by the target point `x` (`Landing … x …`): one controller per target.

### 1.3 Navigation division read transport — `GSTNavigationDivisionReadTransport.lean` (`variable (s : NShape) (κ : Fin s.holes → ℚ) (t : NShape) (μ : Fin t.holes → ℚ)`)

| line | declaration |
|---|---|
| 128 | `def readSpace (s) (κ) : Submodule ℚ (HoleCoordinates s) := LinearMap.range (chartRead s κ)` |
| 139 | `structure DivisionChannelChart` with `ship : Fin s.holes ≃ Fin t.holes`, `hnav : ∀ i, μ (ship i) = κ i`, `hdigit : ∀ i p, digit3 (t.channel (ship i)) p = digit3 (s.channel i) p`, `hcarry : ∀ i p, carry4 (t.channel (ship i)) p = carry4 (s.channel i) p` |
| 159 | `theorem division_match_of_channel_chart (φ : Fin s.holes ≃ Fin t.holes) (hchan : ∀ i, t.channel (φ i) = s.channel i) (hgate : ∀ i, μ (φ i) = κ i) : ∃ D : DivisionChannelChart s κ t μ, D.ship = φ` |
| 275 | `theorem readShip_chartRead_comm (D) (c) : chartRead t μ (readShip s κ t μ D c) = readShip s κ t μ D (chartRead s κ c)` |
| 376 | `theorem read_rank_transport (D) : Module.finrank ℚ (readSpace s κ) = Module.finrank ℚ (readSpace t μ)` |
| 439 | `theorem navigationDivisionReadTransport_exact (D : DivisionChannelChart s κ t μ) : (∀ x ∈ readSpace s κ, readShip s κ t μ D x ∈ readSpace t μ) ∧ (∀ y ∈ readSpace t μ, ∃ x ∈ readSpace s κ, readShip s κ t μ D x = y) ∧ Module.finrank ℚ (readSpace s κ) = Module.finrank ℚ (readSpace t μ) ∧ (∀ (i : Fin s.holes) (p : ℕ), digit3 (t.channel (D.ship i)) p = digit3 (s.channel i) p ∧ carry4 (t.channel (D.ship i)) p = carry4 (s.channel i) p)` |

Header :73-77: "NOT CLAIMED: … the world-level adapter (`GeometricTargetCore V p ell`) between worlds — the B04/B05 seam …; the defect operator's transport (needs a successor-preserving ship)". The adapter `GeometricTargetCore V p ell` (GSTGeometricTargetSpace.lean:94) is a structure indexed by `CodimensionPoint V.X p`; nothing in the route connects it to `HoleCoordinates s`.

### 1.4 Exotic N-hole discharge — `GSTOwnerExoticNHole.lean` (`variable {X Y K A A0 J : Type*}` with `AddCommGroup`/`Module ℚ`; **`X` is an abstract vector space, not a scheme**)

`theorem native_source_of_Nhole_interface (s : GSTNCohomology.NShape) (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X) (letters : J → A) (packet : Y →ₗ[ℚ] GSTCardinalIndexedNativeHodge.FinitePacket J) (e : Fin s.holes → X →ₗ[ℚ] Y) (r : Fin s.holes → Y →ₗ[ℚ] X) (R : Fin s.holes → A →ₗ[ℚ] A0) (hnat : ∀ i a, cl0 (R i a) = r i (cl a)) (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0) (E : Y →ₗ[ℚ] Y) (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K) (hglue : ∀ y, y - E y = cl (Finsupp.linearCombination ℚ letters (packet y)) + B (C y)) (hreturn : Function.Surjective ((LinearMap.id : Y →ₗ[ℚ] Y) - E)) (hwidth : Module.finrank ℚ K < s.holes) (x : X) : ∃ (c : HoleCoordinates s) (i : Fin s.holes) (z : Y), (∑ j, c j * independentHoleBasis s j i) ≠ 0 ∧ C z = 0 ∧ cl0 ((c i)⁻¹ • R i (Finsupp.linearCombination ℚ letters (packet z))) = x` (:19-36).
`:46` `native_source_of_two_Nshape_counts (s b : NShape) … (B : HoleCoordinates b →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] HoleCoordinates b) … (hholes : b.holes < s.holes) (x : X) : ∃ z : A0, cl0 z = x`.

Companions: `GSTOwnerExoticPersistentWave.lean:23` `native_birth_from_exotic_persistent_wave (P : Program J D A Y cl) (schedule : ℕ → D) (n : ℕ) … (hglue : ∀ y, y - E y = cl ((P.response schedule n).2 (packet y)) + B (C y)) … : ∃ c i z, c i ≠ 0 ∧ C z = 0 ∧ (P.nativeRun schedule (packet z, 0, 0) n).1 = packet z ∧ cl0 ((c i)⁻¹ • R i (P.nativeRun schedule (packet z,0,0) n).2.2) = x`;
`GSTOwnerExoticGraphWave.lean:21` `source_birth_at_reachable_exotic_node` (adds `chart : SevenAxes → D`, `rad levels start scale n`, and two `GraphWave.Reachable` conjuncts) and `:58` `native_birth_of_navigation_exotic_graph_jet` (adds `κ`, `tailPacket`, `hnav : ∀ j i x, r j (e i x) = (if i=j then κ j else 0) • x`, `htail : ∀ y, cl ((P.response schedule tailDepth).2 (tailPacket y)) = (E ^ jetDepth) y`, `hwidth : Module.finrank ℚ K < Fintype.card (GSTOwnerExoticNavigation.Active shape κ)`).

Engine: `GSTOwnerExoticGluing.lean:91` `source_birth_of_interface_collision … (x : X) : ∃ (c : I → ℚ) (i : I) (z : Y), c i ≠ 0 ∧ C z = 0 ∧ F z = targetWave e x c ∧ x = (c i)⁻¹ • r i (F z) ∧ x ∈ U`, with `GSTOwnerDefectAmplification.lean:137` `targetWave e x : (I → ℚ) →ₗ[ℚ] Y := ⟨fun c => ∑ i, c i • e i x, …⟩`; `GSTOwnerExoticMixedReceipt.lean:105` `native_source_of_mixed_eventual_jet`.

### 1.5 Defect operator — `GSTExoticDefectOperator.lean` (`variable (s : NShape) (κ : Fin s.holes → ℚ)`)

| line | declaration |
|---|---|
| 211 | `theorem defect_nilpotent (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) (χ : Fin s.holes ≃ {x // x ∈ L}) : IsNilpotent (defectOperator s κ)` |
| 247 | `theorem defect_return_surjective (n) (L) (χ) : Function.Surjective ((LinearMap.id : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) - defectOperator s κ)` |
| 275 | `theorem defect_charges_vanish {T} [AddCommGroup T] (n) (L) (χ) (delta : HoleCoordinates s →+ T) (hcarry : ∀ b, delta (defectOperator s κ b) = delta b) : delta = 0` |
| 370 | `theorem defect_gluing (y) : y - defectOperator s κ y = (activePart s κ y - defectOperator s κ y) + ((LinearMap.ker (navigationRead s κ)).subtype (LinearMap.codRestrict _ (extinguish s κ) _ y))` |
| 388 | `theorem defect_residual_rank_le_extinguished [FiniteDimensional ℚ (HoleCoordinates s)] [FiniteDimensional ℚ ↥(LinearMap.ker (navigationRead s κ))] (n) (L) (χ) : Module.finrank ℚ (HoleCoordinates s ⧸ navigationReserve s κ) ≤ Module.finrank ℚ ↥(LinearMap.ker (navigationRead s κ))` |

Header :45-49: "HONEST INPUTS (named, not discharged here): the label budget `L` with its surplus receipt `3 ^ n < L.card` is the producer's output, consumed as data; the channel–label chart `χ : Fin s.holes ≃ L` is the named population hypothesis (every N-hole channel carries one surplus label). Nothing here asserts that any world supplies them."

### 1.6 All-N-hole readout — `GSTHodgeWaveAllNHoleReadout.lean` (no variables beyond `s : NShape`)

`Signal := WaveSignal := Cell → ℚ`, `Cell := Fin 4 × Fin 3` (GSTGraphV2CMWaveFusion.lean:82, GSTGraphV2InformationRecovery.lean:31); `HoleWaveSignals s := Fin s.holes → WaveSignal` (GSTGraphV2CMWaveFusion.lean:181).

| line | declaration |
|---|---|
| 90 | `def holeReadout (s) : HoleWaveSignals s →ₗ[ℚ] (Fin s.holes → ℚ) := ⟨fun u i => waveReadoutLinear (u i), …⟩` |
| 103 | `def coefficientFold (s) : (Fin s.holes → ℚ) →ₗ[ℚ] (Fin s.holes → ℚ) := ⟨fun v i => (2 + channelShift s i) * v i, …⟩` |
| 120 | `theorem holeReadout_intertwines (s) (u) : holeReadout s (shiftedNShapeFold s u) = coefficientFold s (holeReadout s u)` |
| 151 | `theorem holeReadout_orbit (s) (k : ℕ) (i) : holeReadout s (nShapeOrbit s k) i = (2 + channelShift s i)^k` |
| 169 | `theorem coefficientEigenvalue_injective (s) : Function.Injective (fun i => (2 : ℚ) + channelShift s i)` |
| 190 | `theorem holeReadout_surjective (s) : Function.Surjective (holeReadout s)` |

with `GSTGraphV2WaveNShapeCompiler.lean:37` `channelShift s i := 10 * (s.channel i : ℚ)`. Header :29-30: "These are information and wave theorems, not spatial coordinates or an assertion that unknown Hodge classes already have Chow preimages."

### 1.7 HZ columns division — `GSTHZColumnsDivision.lean` (`variable (s) (κ) (t) (μ)`)

| line | declaration |
|---|---|
| 224 | `theorem native_columns_iff_gate_support (T : Fin s.holes → Fin s.holes → ℚ) : (∃ Z : Fin s.holes → HoleCoordinates s, ∀ i j, chartRead s κ (Z j) i = T i j) ↔ (∀ i j, κ i = 0 → T i j = 0)` |
| 247 | `structure HZDivisionDatum (s) (κ) (H : Type*) [AddCommGroup H] [Module ℚ H]` with `P : H →+ (Fin s.holes → ℤ)`, `b : Fin s.holes → H`, `α : H →ₗ[ℚ] (Fin s.holes → ℚ)`, `hsq : ∀ w i, (P w i : ℚ) = κ i * α w i` |
| 302 | `theorem owner_native_source_landing_of_division {H} (D : HZDivisionDatum s κ H) (ell v : ℕ) [Fact ell.Prime] (x e : Fin s.holes → H) (t ν : Fin s.holes → ℕ) (d : ℤ) (R : Matrix (Fin s.holes) (Fin s.holes) ℤ) (hbudget : ∀ j, t j + v < ν j) (hd : (d : ZMod ell) ≠ 0) (hdiag : ∀ i, (R i i : ZMod ell) = 1) (htri : ∀ i j, j < i → (R i j : ZMod ell) = 0) (hcarry : ∀ j, D.b j = ((ell : ℤ) ^ t j) • x j + ((ell : ℤ) ^ ν j) • e j) (hproj : ∀ i j, D.P (x j) i = (ell : ℤ) ^ v * d * R i j) : Function.Surjective (chartRead s κ)` |
| 491 | `theorem hz_columns_division_transport_exact … : (∀ i j, chartRead s κ (nativeDivisionColumn s κ (chartReceiptTable s κ D) j) i = (D.P (D.b j) i : ℚ)) ∧ (∃ Z, …) ∧ ((∃ Z, …) ↔ (∀ i j, κ i = 0 → (D.P (D.b j) i : ℚ) = 0)) ∧ Function.Surjective (chartRead s κ)` |
| 542 | `structure HZDivisionColumnData (H) (c) extends GSTOwnerNativeSource.OwnerSourceDatum (Fin c → ℚ) H c` with `gate : Fin c → ℚ`, `α`, `hread : ∀ z i, cl z i = gate i * z i`, `hsq` |

Engine: `GSTOwnerNativeSourceConstruction.lean:86` `owner_native_source_landing … (hZ : ∀ i j, D.cl (D.Z j) i = (D.P (D.b j) i : ℚ)) : Function.Surjective D.cl`, which is `GSTOwnerBottSupportLanding.lean:142` `source_of_projected_support_batch`.

### 1.8 Permanent geometry reserve — `GSTPermanentGeometryReserve.lean` (the one route file over the target)

| line | declaration |
|---|---|
| 48 | `def source (k : Chart) (a : Address) : codimensionCycles k.1.X k.2` |
| 58 | `def birth (k : Chart) : PermanentSigma →ₗ[ℚ] codimensionCycles k.1.X k.2 := Finsupp.linearCombination ℚ (source k)` |
| 64 | `def encode (k : Chart) (Z : codimensionCycles k.1.X k.2) : PermanentSigma` (via `presentationOfNativeCycle`) |
| 84 | `theorem every_native_cycle_has_permanent_packet : ∀ k : Chart, Function.Surjective (birth k)` |
| 90 | `def program (k : Chart) (H : HodgeBigradedBettiData k.1) : Program Address Address (codimensionCycles k.1.X k.2) (RationalSingularCohomology H.analytification (2*k.2)) (H.cycleClass k.2) := GatedPulses.program (cl := H.cycleClass k.2) (source k)` |
| 159 | `theorem permanent_class_range (k) (H) : LinearMap.range ((H.cycleClass k.2).comp (birth k)) = LinearMap.range (H.cycleClass k.2)` |
| 579 | `theorem every_packet_has_canonical_holes {I} (s : Sigma I) : ∃ (n : ℕ) (label : Fin n → I) (c : HoleCoordinates (canonicalNShape n)), Function.Injective label ∧ Program.holePacket (canonicalNShape n) label c = s` |
| 770 | `def forcedWave (T : Module.End ℚ M) (z : M) : ℕ → M | 0 => 0 | 1 => z | n+2 => T (forcedWave T z (n+1)) + forcedWave T z n + z` |
| 1032 | `def strictPermanentProgram (C : RealizedCorrespondenceKrylovCertificate V H p) : Program Address Unit (codimensionCycles V.X p) (RationalSingularCohomology H.analytification (2*p)) (H.cycleClass p) := originalXProgram H p (fun _ => C.word) (fun _ => source (V,p))` |
| 1070 | `theorem strictPermanent_cyclic_iff (C) : Submodule.span ℚ (Set.range (forcedWave C.hodgeOperator C.seed)) = ⊤ ↔ C.IsKrylovCyclic` |

Header :16-19: "We prove explicit encode/decode for EVERY already native algebraic cycle … This is universality of the native source domain; it is not a surjectivity statement onto arbitrary rational Hodge data."

## 2. Hypothesis inventory

Classes: (a) constructed from free data in the repo; (b) supplied with no constructor; (c) a standard conjecture in disguise.

| Hypothesis | file:line | class | Evidence |
|---|---|---|---|
| `C`, `q`, `S`, `x` (chart, probes, window, target) | GSTPermanentDivision.lean:29,136 | (a) abstract | free data; `navigate` :158 constructs `L` from them |
| `sep : ∀ y, (∀ i ∈ S, q i y = 0) → y = 0` | :226 | (b) | separating chart, a field-level input; no instance at any Hodge fibre in the route |
| `DivisionChannelChart` (`ship`, `hnav`, `hdigit`, `hcarry`) | GSTNavigationDivisionReadTransport.lean:139 | (a) from `hchan`, `hgate` | :159 manufactures it from a channel-label chart; `hchan`, `hgate` themselves are (b): no two geometric charts are shown to match |
| `letters : J → A`, `packet : Y →ₗ FinitePacket J` | GSTOwnerExoticNHole.lean:22-23 | (b) | "independently supplied genuine cycle letters" (GSTOwnerExoticGluing.lean:141-142) |
| `e`, `r`, `R`, `hnat`, `hδ` | :24-27 | (b) | deposit/read maps with `r i ∘ e j = δ_ij`; owner-exotic-gluing/proof.md:54: "An abstract address is not a genuine geometric cohomology coordinate unless the chart's actual readback is established." |
| `hglue : ∀ y, y − E y = cl (birth (packet y)) + B (C y)` | :29-30 | (c) | GLMPairD §1: with `hr`, `hδ`, `hF`, `hreturn`, `hwidth` it forces `U = ⊤`, the chart Hodge statement |
| `hreturn : Surjective (id − E)`; `htail : cl (terminalRepair y) = (E ^ jetDepth) y` | :31; GraphWave:72 | (b) alone, (c) with the row above | nilpotent `E` with `K = 0` gives `W = ⊤` (GSTOwnerExoticGluing.lean:190 `sources_of_disjoint_cut_returns`); together with `hglue`, `hr`, `hδ`, `hwidth` it forces `U = ⊤` (GLMPairD §1) |
| `hwidth : finrank K < s.holes` | :32 | (b) | arithmetic rank separation, supplied; auto-run 2026-12-30-1123 §1: "No geometric population supplied." |
| `P : Program J D A Y cl`, `chart : SevenAxes → D` | PersistentWave:24; GraphWave:22 | (b) | the abstract program carries `nativeFold` as a field |
| `L : Finset (Fin (n+1) → ZMod 3)` with `3 ^ n < L.card`, `χ : Fin s.holes ≃ {x // x ∈ L}` | GSTExoticDefectOperator.lean:211-212 | (b) | header :45-49 quoted in §1.5; auto-run 1123 §1: "`GSTCardinalWaveArbitraryV` … :480–503 hchart impossible for every label subset exceeding threshold (full ternary set not bijective to n+1 channels) … No universal packet population." |
| `HZDivisionDatum` (`P`, `b`, `α`, `hsq`) | GSTHZColumnsDivision.lean:247-257 | (b) | header :123-127: "the amplitude read `α` with the owner's gate square `hsq` … the world-level adapter between the owner's support world and the chart is the B04/B05 seam" |
| `hbudget`, `hd`, `hdiag`, `htri`, `hcarry`, `hproj` | :307-312, :496-501 | (b) | header :132-134: "exactly the owner's own receipt hypotheses of `source_of_projected_support_batch` — untouched" |
| `OwnerExactnessGap` | GSTOwnerNativeSourceConstruction.lean:109 | (b), open | :106-107: "the integral chart exactness at arbitrary worlds (BRIEF, "named open input 1"). Naming it is bookkeeping, not progress" |
| `GeometricWaveFrame` (`atom`, `nativeDual`, `bettiDual`, `dual_atom`, `dual_class`) | GSTHodgeWaveAllNGeometricLanding.lean:42-47 | (b); spanning it is (c) | header :13-20: "Input: actual rational algebraic cycles atom(i) on the ORIGINAL X … The frame cycles are separate input geometric data and are not constructed on arbitrary X"; GLMPairD §3: a cyclic frame orbit forces the fibre into `range cl` |
| `ChartJet` (`aux`, `auxH`, `q`, `embed`, `read`, `nativeRead`, `repair`, `terminalRepair`, `error`, `boundaryWrite`, `boundaryRead`, `nativeSquare`, `mixedReturn`, `gluing`, `terminal`, `narrow`) | GSTOwnerExoticStage2G.lean:23-48 | (c) | `chart_of_exotic_jet` :52-55 derives `Fiber H p ≤ range (H.cycleClass p)` from it |
| `Z : codimensionCycles k.1.X k.2`, `k`, `H` | GSTPermanentGeometryReserve.lean:48-159 | (a) | `encode`, `birth_encode`, `every_native_cycle_has_permanent_packet`, `permanent_class_range` are constructions from free data |
| `C : RealizedCorrespondenceKrylovCertificate V H p` (hence `C.word`, `C.seedCycle`) | :1032-1173 | (b) | the certificate IS the target's existential; no constructor in the route |

Owner verdicts on this hypothesis family:
- owner-exotic-gluing/proof.md:88: "Geometry must still establish gluing, terminal repair, and the mixed native read identities on the actual charts."
- :118: "For the original universal GST claim the verdict remains incomplete: the existence for each genuine geometric chart of one of these native repair constructions (or another actual source production) is not established."
- :108: "Thus this simple padding symmetry is exactly equivalent to original source existence, not a completed proof of the missing repair."
- auto-run 2026-12-30-1123 §1: "GSTOwnerExoticMixedReceipt:33–60,66–122,124–144 and GSTOwnerExoticNHole:19–68 assume actual returns, repair/gluing and abstract interface C; C is not measured physical D."
- auto-run 2026-12-30-0423 §3: "Integration `GSTPermanentGeometryReserve.lean:35–125` authenticates actual addresses, not arbitrary operators … No new geometrical fold interpretation follows from the repair theorems."; §1: "None of this certifies W=H or realization of the actual fold by a strict geometry event."
- gst-astra-native-corrections.md:34: "Decisive next certificate on the original variety: authenticate one nonzero cycle Z, one genuine native fold N preserving the independently verified class square, and a class read of NZ outside the line of cl Z after subtracting the permanent birth and old memory … For unrestricted GST the verified single orbit must then span the entire prescribed fiber. This audit proves no universal closure."

## 3. Target dependence

Arguments whose type mentions the original scheme, its cohomology, or `p` — complete list for the route:

| definition | file:line | target-typed arguments | what depends on the target | word? |
|---|---|---|---|---|
| `source k a` | Reserve:48 | `k : Chart` (scheme, `p`) | selects addresses with `a.1 = k` | none |
| `birth k`, `encode k` | :58, :64 | `k` | maps between `PermanentSigma` and `codimensionCycles k.1.X k.2` | none |
| `program k H` | :90 | `k`, `H : HodgeBigradedBettiData k.1` | `nativeFold := fun _ => LinearMap.id` (GSTPersistentDFoldGraph.lean:120), `source d i := if d = i then z i else 0` (:122) | identity on every target; not a word |
| `permanent_class_range k H` | :159 | `k`, `H` | `range (H.cycleClass k.2 ∘ birth k) = range (H.cycleClass k.2)` | none |
| `every_packet_has_canonical_holes` | :579 | none (`{I}`) | — | none |
| `strictPermanentProgram C` | :1032 | `C : …Certificate V H p` | `nativeFold d := (realizedWordPair (words d)).cycleOperator` with `words := fun _ => C.word` (GSTPersistentDFold.lean:169-178) | **the word is `C.word`, a field of the supplied certificate** |
| `OriginalXFrame := GeometricWaveFrame s (H.cycleClass p)` | Landing:203 | `V`, `H`, `p`, `s` | `nativeFold := nativeCombination ∘ coefficientFold s ∘ nativeCoordinates` (:126) | a `CycleClassOperatorPair` (:209), not a `RealizedCorrespondenceWord`; eigenvalues `2 + channelShift s i` are target-free, eigenvectors `F.atom i` are supplied |
| `ChartJet` | Stage2G:23 | `V`, `H`, `p` | all fields | no word field |

Everything else in the route (`defect C L`, `pulse`, `extend`, `Landing`, `chartRead`, `readSpace`, `DivisionChannelChart`, `readShip`, `defectOperator s κ`, `navigationReserve`, `nativeDivisionColumn`, `HZDivisionDatum`, `holeReadout`, `coefficientFold`, `native_source_of_Nhole_interface`, `native_birth_from_exotic_persistent_wave`, `source_birth_at_reachable_exotic_node`, `native_birth_of_navigation_exotic_graph_jet`) has no argument of a scheme or cohomology type.

**Hole coordinates from X.** The only constructed passage is `Z ↦ encode (V,p) Z` (Reserve:64, through `presentationOfNativeCycle` from `GSTCompactNativeCyclePresentation.lean:35`) followed by `every_packet_has_canonical_holes (encode (V,p) Z)` (:579), which returns `n`, `label : Fin n → Address` and `c : Fin n → ℚ` with `holePacket (canonicalNShape n) label c = encode (V,p) Z`. So `c` is the rational coefficient vector of the finite point-cycle presentation of `Z`; the enumeration `e : T ≃ Fin n` is chosen by `Fintype.equivFin` (:586). This map starts from a cycle, not from cohomology; it does not touch `hodgeBigrading`. In the defect, transport and HZ files, `s` and `κ` are free variables and no map from X to `HoleCoordinates s` is constructed or assumed — there is none to assume.

## 4. Dependency chain and the first missing link

Target (unchanged): `GSTHodgeSingleHypothesisOrbitCore.lean:29-34`
`def NativeGSTSingleFoldOrbitLaw (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) : Prop := ∀ p : Nat, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic`, where the certificate (GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51-62) has `word : RealizedCorrespondenceWord V H p`, `word_hodge`, `seedCycle : codimensionCycles V.X p`, `seed_hodge`, and `:123` `IsKrylovCyclic C := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤`.

Closest chains the route offers:

1. `GSTOwnerExoticMixedReceipt.native_source_of_mixed_eventual_jet` (:105, abstract) → instantiated at `Fiber auxH q`, `nativeClass H p hclass` in `GSTOwnerExoticStage2G.chart_of_exotic_jet` (:52-55) → `Fiber H p ≤ LinearMap.range (H.cycleClass p)`; `stage2G_of_exotic_jets` (:69-74) → `BigradedBettiHodgeStatement V H` from `G : ∀ p, ChartJet H p (hclass p)`.
2. `stage2G_of_exotic_atlas` → `full_native_orbit_of_exotic_atlas` (:143-156): `∃ (T : Module.End ℚ (codimensionCycles V.X p)) (seed), T ∈ span (range fun zw => nativeRankOne (read.comp nativeClass) zw.1 zw.2) ∧ span ℚ (range fun k => H.cycleClass p ((T^k) seed)) = Fiber H p`, given `read` with `hread`. Its docstring :141-142: "This is the weakened native-linear GST law, not a spurious strict realized-correspondence certificate."
3. Reserve: `every_native_cycle_has_permanent_packet` + `permanent_class_range` (constructed) → `strictPermanentProgram C` → `strictPermanent_cyclic_iff` (:1070) — a statement about a supplied `C`; `forcedWave_span_eq_orbit` (:777) shows the permanent forcing leaves the orbit span unchanged.

None of the three reaches `NativeGSTSingleFoldOrbitLaw`. Target-contract.md:102 states G1 as "Every codimension p, one realized word and native seed whose orbit is cyclic", and :110: "No new definition of GSTHypothesis is permitted in the active proof."

**First missing link (exact statement, quantifier structure).** For the family `data := canonicalGenuineFamilyOf inp`, the route would have to produce, for every chart, ONE word built without reference to the per-chart certificate, and one seed whose orbit under that word spans the fibre:

```
∃ W : (V : SmoothProjectiveComplexScheme) → (p : ℕ) → RealizedCorrespondenceWord V (data V) p,
  ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
    (∀ α : ClassicalHodgeFiber V (data V) p,
        (realizedWordPair (W V p)).cohomologyOperator α.1 ∈
          rationalHodgeSubspace ((data V).hodgeBigrading p)) ∧
    ∃ Z : codimensionCycles V.X p,
      (data V).cycleClass p Z ∈ rationalHodgeSubspace ((data V).hodgeBigrading p) ∧
      Submodule.span ℚ (Set.range fun n : ℕ =>
        ((realizedWordPair (W V p)).cohomologyOperator)^[n] ((data V).cycleClass p Z)) = ⊤
```

The order `∃ W, ∀ V p, ∃ Z` is the "one word before the targets" form. GLMPairD §4 proves that, as a proposition, this is equivalent to `GSTHypothesis data` by choice on the per-chart certificates; therefore the owner's requirement is a constraint on the construction of `W`, which the route does not begin: it has no step that produces a `RealizedCorrespondenceWord` for any target. The construction gap sits before `RealizedCorrespondenceKrylovCertificate.word`; everything upstream in the route either stops at `Fiber H p ≤ range (H.cycleClass p)` (a cycle per target class) or never leaves hole coordinates.

The repo's existing bridge from the Hodge statement to the target needs a second supplied input: `GSTUniversalGenuineClosure.lean:463-472` `CanonicalRealizedLetterSupply` (letters `R i` with `(R i).HodgeCompatible` whose `hodgeOperator`s span `Module.End` of the fibre), consumed at :478-484 by `GSTHypothesisBBHSAssembler.GSTHypothesis_of_bigradedBetti_and_letter_supply`. The route supplies neither letters nor a word.

## 5. Wanted cycle, class or separation supplied under another name

| file:line | name | what is supplied |
|---|---|---|
| Reserve:44 | `PermanentSigma` | coefficient space on all chart addresses ("permanent reserve") |
| Reserve:84 | `every_native_cycle_has_permanent_packet` | surjectivity of `birth k` (constructed; native side only) |
| Reserve:159 | `permanent_class_range` | `range (cl ∘ birth) = range cl` |
| Reserve:225, :319 | `LocallyFiniteSigma`, `GlobalSigma` | "one global coefficient field" |
| Reserve:770 | `forcedWave` | "persistent forcing"; span-neutral by :777 |
| Reserve:1043 | `strictPermanent_run` | run of the program whose fold is `C.word` |
| Defect:92 | `navigationReserve` | `range (navigationRead s κ)`, a subspace of hole coordinates |
| Defect:154 | `defectOperator_cardinalWaveDefect` | `waveIndex := liveCutoff ∘ navigationRead` (measure) |
| Defect:236 | `budget_of_label_surplus` | label budget `L` with `3 ^ n < L.card` |
| Defect:275 | `defect_charges_vanish` | "charge": any additive `delta` with `delta ∘ δ = delta` is `0` |
| Defect:388, :404, :415 | `defect_residual_rank_le/eq_extinguished`, `navigationReserve_rank` | "rank law" on hole coordinates |
| Termination:187, :208 | `reserve`, `reserve_total_of_nilpotent` | `reserve W := W.mkQ`; `W = ⊤` if `x − E x ∈ W` and `E` nilpotent |
| Gluing:145 | `native_cycle_of_packet_interface_collision` | "native cycle" `cl0 ((c i)⁻¹ • R i (birth (packet z)))` from supplied `letters` |
| NHole:22-23, PersistentWave:26, GraphWave:25,62 | `letters`, `packet`, `tailPacket` | supplied cycle letters and packet maps |
| HZ:187 | `nativeDivisionColumn` | "THE NATIVE CYCLE-CLASS COLUMN" is a vector `Fin s.holes → ℚ` |
| HZ:250-257 | `P`, `b`, `α`, `hsq` | "integralized Hodge projection", "landed support basis" |
| HZ:307-312 | `hbudget`, `hd`, `hdiag`, `htri`, `hcarry`, `hproj` | the owner's receipt hypotheses |
| Readout:90, :151 | `holeReadout`, `holeReadout_orbit` | Vandermonde readout `(2 + channelShift s i)^k` on hole coordinates |
| Landing:42-47 | `GeometricWaveFrame.atom`, `nativeDual`, `bettiDual` | frame cycles on X and their dual readings |
| Division:27, :36, :53, :129, :193, :242 | `Packet`, `pulse`, `Pinned`, `Landing`, `Landing.cost`, `integral_packet` | coefficients `D →₀ ℚ`; `pulse d := single d 1 − L (C (single d 1))`; support bound; integral packet |
| Division:226 | `sep` | separating chart (separation of `H` by the probes `q`) |
| Transport:128, :139, :346, :376 | `readSpace`, `DivisionChannelChart`, `activeShip`, `read_rank_transport` | "the navigation reserve"; the "population hypothesis"; rank transport |
| NHole:32, GraphWave:74, Stage2G:48, :97 | `hwidth`, `narrow`, `distinct` | arithmetic rank separations `finrank K < …`, `width < rank (receipt)`, `u ≠ v` |
| Stage2G:37-38, :45-47 | `repair`, `terminalRepair`, `gluing`, `terminal` | the native repair of the auxiliary fibre, supplied as fields |

Every separation listed is a rank or inequality hypothesis; none is inferred from a pulse or from geometry.

## 6. GLM-PROPOSED Lean

`/home/z/projects/draft-2ed48a66-2742-4262-bbd1-6487cd30f1da/glm/lean/GLMPairD.lean` (header: GLM-PROPOSED, unchecked; no forbidden token; target untouched):
`collision_hypotheses_force_top`, `chartRead_surjective_iff`, `frame_fold_pow_apply`, `frame_fold_pow_mem`, `bettiFold_pow_cl`, `le_range_cl_of_cyclic_frame_fold`, `GSTHypothesis_iff_word_function_first`.
