import GSTPersistentDFoldGraph
import GSTClassicalHodgePointNormalForm
import GSTHodgeNativeWorldtraceOrbit
import GSTGraphV2PerfectPowerBlockProbe
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# GST universal permanent geometry reserve

One and the same cardinal source carrier contains every genuine
codimension-p scheme-point address on every bundled smooth projective
complex scheme. Unlike the generic D-fold Program, this reservoir is
constructed from native geometry, not supplied as a family of cycles.

We prove explicit encode/decode for EVERY already native algebraic
cycle, with all finite supports furnished by compactness of the actual
projective schemes. This is universality of the native source domain;
it is not a surjectivity statement onto arbitrary rational Hodge data.
-/

noncomputable section
open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation GSTCompactNativeCyclePresentation
open GSTClassicalHodgePointNormalForm GSTPersistentDFold
open GSTPersistentDFoldGraph

namespace GSTPermanentGeometryReserve

/-- Emergent scheme and codimension, recorded only in the world chart. -/
abbrev Chart := SmoothProjectiveComplexScheme × ℕ

/-- All original projective charts and all genuine codimension points.
The source space is one fixed dependent cardinal sum across the charts. -/
abbrev GeometricAddress := Σ k : Chart, CodimensionPoint k.1.X k.2

/-- Idle is an empty pulse, not an algebraic generator. It permits
a total chronological schedule after the finite nonzero support ends. -/
abbrev Address := Option GeometricAddress

abbrev PermanentSigma := GSTPersistentDFold.Sigma Address

/-- Interpret one global source address in a given actual native world.
No target Hodge datum or arbitrary cycle preimage is needed. -/
def source (k : Chart) (a : Address) : codimensionCycles k.1.X k.2 := by
  classical
  exact match a with
    | none => 0
    | some a => if h : a.1 = k then codimensionPointCycle k.1.X k.2 (h ▸ a.2) else 0

@[simp] theorem source_self (k : Chart) (x : CodimensionPoint k.1.X k.2) :
    source k (some ⟨k,x⟩) = codimensionPointCycle k.1.X k.2 x := by
  simp [source]

def birth (k : Chart) : PermanentSigma →ₗ[ℚ] codimensionCycles k.1.X k.2 :=
  Finsupp.linearCombination ℚ (source k)

/-- Every original native cycle has a canonical finite address packet in
the same global reservoir. Compactness, not an assumed Hodge preimage,
supplies finite support. -/
def encode (k : Chart) (Z : codimensionCycles k.1.X k.2) : PermanentSigma := by
  classical
  letI : CompactSpace k.1.X := smoothProjectiveCompactSpace k.1
  exact (presentationOfNativeCycle k.1.X k.2 Z).sum fun x q =>
    Finsupp.single (some ⟨k,x⟩ : Address) q

theorem birth_encode (k : Chart) (Z : codimensionCycles k.1.X k.2) :
    birth k (encode k Z) = Z := by
  classical
  letI : CompactSpace k.1.X := smoothProjectiveCompactSpace k.1
  let φ := presentationOfNativeCycle k.1.X k.2 Z
  change birth k (φ.sum (fun x q => Finsupp.single (some ⟨k,x⟩ : Address) q)) = Z
  calc
    _ = φ.sum (fun x q => birth k (Finsupp.single (some ⟨k,x⟩ : Address) q)) :=
      map_finsuppSum (birth k) φ (fun x q => Finsupp.single (some ⟨k,x⟩ : Address) q)
    _ = realizeFiniteCodimensionPresentation k.1.X k.2 φ := by
      simp [birth, Finsupp.linearCombination_single, realizeFiniteCodimensionPresentation]
    _ = Z := realize_presentationOfNativeCycle k.1.X k.2 Z

/-- Genuine native-surjectivity, simultaneously on EVERY chart. -/
theorem every_native_cycle_has_permanent_packet :
    ∀ k : Chart, Function.Surjective (birth k) :=
  fun k Z => ⟨encode k Z, birth_encode k Z⟩

/-- Fold program directly on this constructed permanent reservoir.
The geometry letters are the actual codimension-point cycle generators. -/
def program (k : Chart) (H : HodgeBigradedBettiData k.1) :
    Program Address Address (codimensionCycles k.1.X k.2)
      (RationalSingularCohomology H.analytification (2*k.2)) (H.cycleClass k.2) :=
  by
    classical
    exact GatedPulses.program (cl := H.cycleClass k.2) (source k)

/-- If a chart schedule activates the finite support of the canonical
native address packet, its D-fold terminal wave returns the cycle
exactly. Same Sigma for ALL smooth projective schemes and ALL weights. -/
theorem exact_native_wave (k : Chart) (H : HodgeBigradedBettiData k.1)
    (Z : codimensionCycles k.1.X k.2) (schedule : ℕ → Address) (n : ℕ)
    (hcover : ∀ i ∈ (encode k Z).support, ∃ j < n, schedule j = i) :
    ∃ s : PermanentSigma, ((program k H).nativeRun schedule (s, 0, 0) n).2.2 = Z := by
  classical
  obtain ⟨t, ht⟩ := GatedPulses.exact_finite_pulse_synthesis
    (cl := H.cycleClass k.2) (source k) schedule n (encode k Z) hcover
  refine ⟨t, ?_⟩
  rw [Program.response_eval]
  change ((GatedPulses.program (cl := H.cycleClass k.2) (source k)).response schedule n).2 t = Z
  exact ht.trans (birth_encode k Z)

/-- Native cycle generation from the constructed permanent Sigma, at
SOME finite wave depth, universally. The schedule is constructed by
enumerating the finite actual support of the source packet, including
the empty case. No separate scheduling or rank hypothesis is needed. -/
theorem every_native_cycle_is_finite_wave (k : Chart)
    (H : HodgeBigradedBettiData k.1) (Z : codimensionCycles k.1.X k.2) :
    ∃ (schedule : ℕ → Address) (n : ℕ) (s : PermanentSigma),
      ((program k H).nativeRun schedule (s, 0, 0) n).2.2 = Z := by
  classical
  let F := (encode k Z).support
  let T := {i : Address // i ∈ F}
  let n := Fintype.card T
  let e : T ≃ Fin n := Fintype.equivFin T
  let schedule : ℕ → Address := fun j =>
    if h : j < n then (e.symm ⟨j,h⟩).1 else none
  have hcover : ∀ i ∈ (encode k Z).support, ∃ j < n, schedule j = i := by
    intro i hi
    let t : T := ⟨i,hi⟩
    let j := e t
    refine ⟨j.1,j.2,?_⟩
    change (if h : j.1 < n then (e.symm ⟨j.1,h⟩).1 else none) = i
    rw [dif_pos j.2]
    change (e.symm j).1 = i
    simp [j,t]
  obtain ⟨s,hs⟩ := exact_native_wave k H Z schedule n hcover
  exact ⟨schedule,n,s,hs⟩

/-- Exact target-level semantic contract for the NEW D-fold source
mechanism. A claimed Hodge endpoint is a genuine cycle source iff
it is the class of a finite wave in the constructed Sigma. -/
theorem wave_source_iff_native_representative (k : Chart)
    (H : HodgeBigradedBettiData k.1)
    (alpha : RationalSingularCohomology H.analytification (2*k.2)) :
    (∃ (schedule : ℕ → Address) (n : ℕ) (s : PermanentSigma),
      H.cycleClass k.2 ((program k H).nativeRun schedule (s,0,0) n).2.2 = alpha) ↔
      ∃ Z : codimensionCycles k.1.X k.2, H.cycleClass k.2 Z = alpha := by
  constructor
  · rintro ⟨schedule,n,s,hs⟩
    exact ⟨((program k H).nativeRun schedule (s,0,0) n).2.2,hs⟩
  · rintro ⟨Z,hZ⟩
    obtain ⟨schedule,n,s,hs⟩ := every_native_cycle_is_finite_wave k H Z
    exact ⟨schedule,n,s,by rw [hs,hZ]⟩

/-- The permanent reservoir gives exactly the actual algebraic image
when observed in rational cohomology. This identity has no hidden
Hodge surjectivity precondition, and never assigns an abstract
Hodge vector to a fake algebraic source. -/
theorem permanent_class_range (k : Chart) (H : HodgeBigradedBettiData k.1) :
    LinearMap.range ((H.cycleClass k.2).comp (birth k)) =
      LinearMap.range (H.cycleClass k.2) := by
  apply le_antisymm
  · rintro y ⟨s,rfl⟩
    exact ⟨birth k s,rfl⟩
  · rintro y ⟨Z,rfl⟩
    exact ⟨encode k Z, by simp [birth_encode]⟩

/-! ### Permanent sections across every emergent world at once -/

/-- A global section is a product of finite native observations, not
one infinite Chow sum across different total spaces. -/
abbrev PersistentSection := (k : Chart) → PermanentSigma

def encodeSection (Z : (k : Chart) → codimensionCycles k.1.X k.2) :
    PersistentSection := fun k => encode k (Z k)

theorem section_birth_exact
    (Z : (k : Chart) → codimensionCycles k.1.X k.2) (k : Chart) :
    birth k (encodeSection Z k) = Z k :=
  birth_encode k (Z k)

theorem simultaneous_native_sections
    (Z : (k : Chart) → codimensionCycles k.1.X k.2) :
    ∃ s : PersistentSection, ∀ k, birth k (s k) = Z k :=
  ⟨encodeSection Z, section_birth_exact Z⟩

/-- The actual seven-axis canonical forward path can realize ANY
chronological schedule, because its x-axis records start+n exactly.
The native source address is an overlay, not a replacement axis. -/
def realizeGraphSchedule (schedule : ℕ → Address) (start : ℕ) :
    GSTGraphV2NonEuclidean.SevenAxes → Address :=
  fun a => schedule (a.x - start)

theorem realizeGraphSchedule_exact (schedule : ℕ → Address)
    (R N start L : ℕ) :
    GraphWave.schedule (realizeGraphSchedule schedule start) R N start L = schedule := by
  funext n
  unfold GraphWave.schedule realizeGraphSchedule
  change schedule (start+n-start) = schedule n
  congr 1 <;> omega

/-- Every native cycle has an exact finite wave on the OWNER'S genuine
Graph V2 path, via the global permanent geometric reserve. -/
theorem every_native_cycle_is_actual_graph_wave (k : Chart)
    (H : HodgeBigradedBettiData k.1) (Z : codimensionCycles k.1.X k.2)
    (R N start L : ℕ) :
    ∃ (chart : GSTGraphV2NonEuclidean.SevenAxes → Address)
      (n : ℕ) (s : PermanentSigma),
      (GraphWave.node (program k H) chart R N start L (s,0,0) n).2.2.2 = Z := by
  obtain ⟨schedule,n,s,hs⟩ := every_native_cycle_is_finite_wave k H Z
  refine ⟨realizeGraphSchedule schedule start,n,s,?_⟩
  simpa [GraphWave.node,realizeGraphSchedule_exact] using hs

#print axioms section_birth_exact
#print axioms simultaneous_native_sections
#print axioms realizeGraphSchedule_exact
#print axioms every_native_cycle_is_actual_graph_wave

/-! ### One literal global permanent field for all chart observations -/

/-- The constant Sigma is a single coefficient field on the dependent
sum of all chart addresses. Locally finite does not imply globally
finite: every emergent projective observation sees a finite packet,
even when the universe has arbitrarily many distinct charts. -/
structure LocallyFiniteSigma (K : Type*) (I : K → Type*) where
  coeff : (k : K) → I k → ℚ
  finite : ∀ k, (Function.support (coeff k)).Finite

namespace LocallyFiniteSigma

variable {K : Type*} {I : K → Type*}

/-- Native chart observation of the SAME permanent coefficient field. -/
def observe (s : LocallyFiniteSigma K I) (k : K) : I k →₀ ℚ :=
  Finsupp.ofSupportFinite (s.coeff k) (s.finite k)

/-- A family of local finite packets glues into one permanent global
field; no infinite Chow operation occurs at the gluing stage. -/
def ofPackets (f : (k : K) → I k →₀ ℚ) : LocallyFiniteSigma K I where
  coeff k := f k
  finite k := (f k).hasFiniteSupport

@[simp] theorem observe_ofPackets (f : (k : K) → I k →₀ ℚ) (k : K) :
    (ofPackets f).observe k = f k := by
  ext x
  rfl

theorem ofPackets_observe (s : LocallyFiniteSigma K I) :
    ofPackets s.observe = s := by
  cases s
  rfl

end LocallyFiniteSigma

/-- Sigma is literally a rational subspace of the general space's
coefficient observations, with local rather than global finite support.
There is no chosen largest finite dimension. -/
def globalSigmaSubmodule (K : Type*) (I : K → Type*) :
    Submodule ℚ ((k : K) → I k → ℚ) where
  carrier := {s | ∀ k, (Function.support (s k)).Finite}
  zero_mem' := by
    intro k
    simp
  add_mem' := by
    intro s t hs ht k
    let a := Finsupp.ofSupportFinite (s k) (hs k)
    let b := Finsupp.ofSupportFinite (t k) (ht k)
    have h : (Function.support (⇑(a+b))).Finite := (a+b).hasFiniteSupport
    change (Function.support (s k + t k)).Finite
    simpa [a,b,Finsupp.coe_add,Finsupp.ofSupportFinite_coe] using h
  smul_mem' := by
    intro q s hs k
    let a := Finsupp.ofSupportFinite (s k) (hs k)
    have h : (Function.support (⇑(q • a))).Finite := (q • a).hasFiniteSupport
    change (Function.support (q • s k)).Finite
    simpa [a,Finsupp.coe_smul,Finsupp.ofSupportFinite_coe] using h

/-- The original product of finite cardinal packets embeds linearly
and surjectively into the literal permanent subspace. -/
def globalSigmaLinearMap (K : Type*) (I : K → Type*) :
    ((k : K) → I k →₀ ℚ) →ₗ[ℚ] globalSigmaSubmodule K I where
  toFun f := ⟨fun k => f k, fun k => (f k).hasFiniteSupport⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    funext k i
    rfl
  map_smul' := by
    intro q f
    apply Subtype.ext
    funext k i
    rfl

theorem globalSigmaLinearMap_bijective (K : Type*) (I : K → Type*) :
    Function.Bijective (globalSigmaLinearMap K I) := by
  constructor
  · intro a b h
    funext k
    ext i
    exact congrArg (fun v : globalSigmaSubmodule K I => v.val k i) h
  · intro s
    refine ⟨fun k => Finsupp.ofSupportFinite (s.val k) (s.property k),?_⟩
    apply Subtype.ext
    funext k i
    rfl

/-- Exact linear identification of the permanent subspace with the
cardinal product of all locally finite projective source fibers. -/
def globalSigmaLinearEquiv (K : Type*) (I : K → Type*) :
    ((k : K) → I k →₀ ℚ) ≃ₗ[ℚ] globalSigmaSubmodule K I :=
  LinearEquiv.ofBijective (globalSigmaLinearMap K I) (globalSigmaLinearMap_bijective K I)

#print axioms globalSigmaLinearMap_bijective
#print axioms globalSigmaLinearEquiv


/-- The global source has the same genuine geometric address type on
all observations; the chart coordinate distinguishes unrelated worlds. -/
abbrev GlobalSigma := LocallyFiniteSigma Chart (fun _ => Address)

/-- Simultaneous exact wave synthesis across the entire projective
cosmos. There is one global coefficient field, not a separately
consumed source for each dimension or world. -/
theorem simultaneous_actual_graph_waves
    (H : (V : SmoothProjectiveComplexScheme) → HodgeBigradedBettiData V)
    (Z : (k : Chart) → codimensionCycles k.1.X k.2)
    (R N start L : ℕ) :
    ∃ (s : GlobalSigma)
      (chart : Chart → GSTGraphV2NonEuclidean.SevenAxes → Address) (n : Chart → ℕ),
      ∀ k, (GraphWave.node (program k (H k.1)) (chart k) R N start L
        (s.observe k,0,0) (n k)).2.2.2 = Z k := by
  classical
  have h := fun k => every_native_cycle_is_actual_graph_wave k (H k.1) (Z k) R N start L
  choose chart n packet hp using h
  refine ⟨LocallyFiniteSigma.ofPackets packet,chart,n,?_⟩
  intro k
  rw [LocallyFiniteSigma.observe_ofPackets]
  exact hp k

#print axioms LocallyFiniteSigma.observe_ofPackets
#print axioms LocallyFiniteSigma.ofPackets_observe
#print axioms simultaneous_actual_graph_waves

/-! ### Exact independent N-hole realization of the cardinal packet -/

abbrev canonicalNShape (n : ℕ) : GSTNCohomology.NShape where
  holes := n
  channel := fun j => 2*j.val
  distinct := by
    intro i j hne heq
    apply hne
    apply Fin.ext
    omega

/-- The owner's actual ternary lattice has a single occupied digit at
the power's own address, in every dimension. -/
theorem digit3_single_power (k p : ℕ) :
    GSTCanonicalSevenAxisBridge.digit3 (3^k) p = if p = k then 1 else 0 := by
  unfold GSTCanonicalSevenAxisBridge.digit3
  rcases lt_trichotomy p k with h | h | h
  · have hk : k = p + (k-p-1+1) := by omega
    have hpow : (3:ℕ)^k = 3^p * 3^(k-p-1+1) := by
      conv_lhs => rw [hk, pow_add]
    rw [if_neg (ne_of_lt h), hpow, Nat.mul_div_cancel_left _ (by positivity),
      pow_succ, Nat.mul_comm (3^(k-p-1)) 3, Nat.mul_mod_right]
  · subst p
    rw [if_pos rfl, Nat.div_self (by positivity : 0 < (3:ℕ)^k)]
  · rw [if_neg (ne_of_gt h), Nat.div_eq_of_lt
      (Nat.pow_lt_pow_right (by decide : 1 < (3:ℕ)) h)]

/-- Genuine Wave II proposes its own full independent frame. The
one-step gap between holes prevents cross-channel digit derivatives. -/
theorem physical_tower_basis (r : ℕ) (j : Fin r) :
    GSTNCohomologyV3.towerHoleCoefficients (3^(2*j.val)) (canonicalNShape r) =
      GSTNCohomologyV3.independentHoleBasis (canonicalNShape r) j := by
  classical
  funext i
  simp only [GSTNCohomologyV3.towerHoleCoefficients,
    GSTNCohomologyV3.independentHoleBasis, canonicalNShape]
  rw [GSTNCohomology.waveIIAmplitude_eq, digit3_single_power, digit3_single_power]
  have hodd : 2*i.val+1 ≠ 2*j.val := by omega
  rw [if_neg hodd]
  by_cases h : j = i
  · subst j
    simp
  · have heven : 2*i.val ≠ 2*j.val := by
      intro he
      apply h
      apply Fin.ext
      omega
    simp [h,heven]

/-- Every independent rational N-hole vector is an exact finite
superposition of the original, physically read Wave-II profiles. -/
theorem physical_tower_reconstruct (r : ℕ)
    (c : GSTNCohomologyV3.HoleCoordinates (canonicalNShape r)) (i : Fin r) :
    (∑ j : Fin r, c j *
      GSTNCohomologyV3.towerHoleCoefficients (3^(2*j.val)) (canonicalNShape r) i) = c i := by
  simp only [physical_tower_basis]
  exact GSTNCohomologyV3.independentHoleBasis_reconstruct (canonicalNShape r) c i

#print axioms digit3_single_power
#print axioms physical_tower_basis
#print axioms physical_tower_reconstruct


/-- One tower carries the entire finite ternary packet, not merely
its separately superposed unit profiles. The blank odd digits leave
each topological Wave-II hole fully isolated. -/
def encodeEvenTower : (r : ℕ) → (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | r+1, a => a 0 + 9 * encodeEvenTower r (fun i => a i.succ)

theorem waveII_evenTower_head (a R : ℕ) (ha : a < 3) :
    GSTNCohomology.waveIIAmplitude (a+9*R) 0 = (a : ℤ) := by
  rw [GSTNCohomology.waveIIAmplitude_eq]
  unfold GSTCanonicalSevenAxisBridge.digit3
  simp only [pow_zero,Nat.div_one,zero_add,pow_one]
  have h0 : (a+9*R)%3 = a := by omega
  have h1 : (a+9*R)/3 = 3*R := by omega
  rw [h0,h1,Nat.mul_mod_right]
  simp

theorem evenTower_shift_quotient (a R p : ℕ) (ha : a < 3) :
    (a+9*R)/3^(p+2) = R/3^p := by
  have hd : (a+9*R)/9 = R := by omega
  rw [pow_add, show (3:ℕ)^2 = 9 from rfl, Nat.mul_comm (3^p) 9,
    ← Nat.div_div_eq_div_mul,hd]

theorem waveII_evenTower_tail (a R p : ℕ) (ha : a < 3) :
    GSTNCohomology.waveIIAmplitude (a+9*R) (p+2) =
      GSTNCohomology.waveIIAmplitude R p := by
  rw [GSTNCohomology.waveIIAmplitude_eq,GSTNCohomology.waveIIAmplitude_eq]
  unfold GSTCanonicalSevenAxisBridge.digit3
  rw [evenTower_shift_quotient a R p ha,
    show p+2+1 = (p+1)+2 by omega,
    evenTower_shift_quotient a R (p+1) ha]

/-- Exact one-energy realization of ALL finite ternary hole packets,
for the original N-cohomology, at arbitrary emergent rank. -/
theorem single_tower_full_packet (r : ℕ) (a : Fin r → ℕ)
    (ha : ∀ j, a j < 3) (j : Fin r) :
    GSTNCohomology.waveIIAmplitude (encodeEvenTower r a) (2*j.val) = (a j : ℤ) := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · change GSTNCohomology.waveIIAmplitude
        (a 0+9*encodeEvenTower r (fun i => a i.succ)) 0 = (a 0 : ℤ)
      exact waveII_evenTower_head _ _ (ha 0)
    · change GSTNCohomology.waveIIAmplitude
        (a 0+9*encodeEvenTower r (fun j => a j.succ)) (2*(i.val+1)) =
        (a i.succ : ℤ)
      rw [show 2*(i.val+1) = 2*i.val+2 by omega,
        waveII_evenTower_tail _ _ _ (ha 0)]
      exact ih (fun j => a j.succ) (fun j => ha j.succ) i

theorem single_tower_N_coordinates (r : ℕ) (a : Fin r → ℕ)
    (ha : ∀ j, a j < 3) :
    GSTNCohomologyV3.towerHoleCoefficients (encodeEvenTower r a) (canonicalNShape r)
      = fun j => (a j : ℚ) := by
  funext j
  simp only [GSTNCohomologyV3.towerHoleCoefficients,canonicalNShape]
  rw [single_tower_full_packet r a ha j]
  simp

#print axioms waveII_evenTower_head
#print axioms evenTower_shift_quotient
#print axioms waveII_evenTower_tail
#print axioms single_tower_full_packet
#print axioms single_tower_N_coordinates

/-- Wave-II is the signed difference of two consecutive actual
z-axis observations of the original seven-axis graph. -/
theorem graph_waveII_readout (R N L p : ℕ) :
    (((GSTGraphV2NonEuclidean.forwardPath R N 0 L).node p).z : ℤ) -
      (((GSTGraphV2NonEuclidean.forwardPath R N 0 L).node (p+1)).z : ℤ) =
        GSTNCohomology.waveIIAmplitude R p := by
  simp only [GSTGraphV2NonEuclidean.forwardPath, GSTGraphV2NonEuclidean.axes, zero_add]
  exact (GSTNCohomology.waveIIAmplitude_eq R p).symm

/-- One actual seven-axis forward path reads the entire trit plane,
with no replacement graph or freely assigned independent coordinates. -/
theorem single_tower_graph_reads (r : ℕ) (a : Fin r → ℕ)
    (ha : ∀ j, a j < 3) (j : Fin r) (N L : ℕ) :
    (((GSTGraphV2NonEuclidean.forwardPath (encodeEvenTower r a) N 0 L).node
      (2*j.val)).z : ℤ) -
    (((GSTGraphV2NonEuclidean.forwardPath (encodeEvenTower r a) N 0 L).node
      (2*j.val+1)).z : ℤ) = (a j : ℤ) := by
  rw [graph_waveII_readout]
  exact single_tower_full_packet r a ha j

#print axioms graph_waveII_readout
#print axioms single_tower_graph_reads

theorem nat_lt_three_power (n : ℕ) : n < 3^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

/-- Any integral coefficient vector, of either sign and unbounded
magnitude, is an exact finite recursive chain of single-energy
Wave-II profiles. Each profile carries an entire ternary digit plane. -/
theorem integer_tower_chain (r : ℕ) (z : Fin r → ℤ) :
    ∃ (K : ℕ) (positive negative : ℕ → ℕ), ∀ j : Fin r,
      (z j : ℚ) =
        ∑ k ∈ Finset.range K, (3:ℚ)^k *
          (GSTNCohomologyV3.towerHoleCoefficients (positive k) (canonicalNShape r) j -
           GSTNCohomologyV3.towerHoleCoefficients (negative k) (canonicalNShape r) j) := by
  classical
  let K : ℕ := ∑ i : Fin r, ((z i).toNat + (-z i).toNat)
  let dp := fun (k : ℕ) (i : Fin r) =>
    GSTCanonicalSevenAxisBridge.digit3 (z i).toNat k
  let dn := fun (k : ℕ) (i : Fin r) =>
    GSTCanonicalSevenAxisBridge.digit3 (-z i).toNat k
  refine ⟨K,fun k => encodeEvenTower r (dp k),
    fun k => encodeEvenTower r (dn k),?_⟩
  intro j
  have hbound : (z j).toNat + (-z j).toNat ≤ K := by
    exact Finset.single_le_sum (f := fun i : Fin r => (z i).toNat + (-z i).toNat)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  have hp : (z j).toNat < 3^K := by
    have h := nat_lt_three_power K
    omega
  have hn : (-z j).toNat < 3^K := by
    have h := nat_lt_three_power K
    omega
  have hdp : ∀ k i, dp k i < 3 := by
    intro k i
    exact Nat.mod_lt _ (by decide)
  have hdn : ∀ k i, dn k i < 3 := by
    intro k i
    exact Nat.mod_lt _ (by decide)
  have hpos := GSTGraphV2PerfectPowerBlock.digit3_weighted_prefix_nat (z j).toNat K
  have hneg := GSTGraphV2PerfectPowerBlock.digit3_weighted_prefix_nat (-z j).toNat K
  rw [Nat.mod_eq_of_lt hp] at hpos
  rw [Nat.mod_eq_of_lt hn] at hneg
  have hposQ : (∑ k ∈ Finset.range K, (3:ℚ)^k * (dp k j : ℚ)) =
      ((z j).toNat : ℚ) := by
    dsimp [dp]
    exact_mod_cast hpos
  have hnegQ : (∑ k ∈ Finset.range K, (3:ℚ)^k * (dn k j : ℚ)) =
      ((-z j).toNat : ℚ) := by
    dsimp [dn]
    exact_mod_cast hneg
  have hreadP (k : ℕ) : GSTNCohomologyV3.towerHoleCoefficients
      (encodeEvenTower r (dp k)) (canonicalNShape r) j = (dp k j : ℚ) :=
    congrFun (single_tower_N_coordinates r (dp k) (hdp k)) j
  have hreadN (k : ℕ) : GSTNCohomologyV3.towerHoleCoefficients
      (encodeEvenTower r (dn k)) (canonicalNShape r) j = (dn k j : ℚ) :=
    congrFun (single_tower_N_coordinates r (dn k) (hdn k)) j
  simp_rw [hreadP,hreadN]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [hposQ,hnegQ]
  have hz : (z j : ℤ) = ((z j).toNat : ℤ) - ((-z j).toNat : ℤ) := by omega
  exact_mod_cast hz


/-- Every rational N-hole vector (not just integer or three-valued)
is an exact finite tower chain after ONE common denominator. -/
theorem rational_tower_chain (r : ℕ)
    (c : GSTNCohomologyV3.HoleCoordinates (canonicalNShape r)) :
    ∃ (D K : ℕ) (positive negative : ℕ → ℕ), 0 < D ∧ ∀ j : Fin r,
      (D:ℚ) * c j =
        ∑ k ∈ Finset.range K, (3:ℚ)^k *
          (GSTNCohomologyV3.towerHoleCoefficients (positive k) (canonicalNShape r) j -
           GSTNCohomologyV3.towerHoleCoefficients (negative k) (canonicalNShape r) j) := by
  obtain ⟨D,hD,z,hz⟩ :=
    GSTClassicalHodgeIntegralSquareLocalization.finite_rational_clear_denominators c
  obtain ⟨K,pos,neg,h⟩ := integer_tower_chain r z
  exact ⟨D,K,pos,neg,hD,fun j => (hz j).trans (h j)⟩

#print axioms integer_tower_chain
#print axioms rational_tower_chain

/-- Every finite cardinal packet is represented by independent holes
of the owner's N-cohomology V3, regardless of the ambient cardinality.
These are genuine packet coordinates, not assumed native Hodge lifts. -/
theorem every_packet_has_canonical_holes {I : Type*} (s : GSTPersistentDFold.Sigma I) :
    ∃ (n : ℕ) (label : Fin n → I)
      (c : GSTNCohomologyV3.HoleCoordinates (canonicalNShape n)),
      Function.Injective label ∧ Program.holePacket (canonicalNShape n) label c = s := by
  classical
  let T := {i : I // i ∈ s.support}
  let n := Fintype.card T
  let e : T ≃ Fin n := Fintype.equivFin T
  let shape := canonicalNShape n
  let label : Fin shape.holes → I := fun j => (e.symm j).1
  let c : GSTNCohomologyV3.HoleCoordinates shape := fun j => s (label j)
  have hinj : Function.Injective label := by
    intro i j h
    exact e.symm.injective (Subtype.ext h)
  have hmem : ∀ j, label j ∈ s.support := fun j => (e.symm j).2
  refine ⟨n,label,c,hinj,?_⟩
  ext a
  change (Finsupp.lapply a : (I →₀ ℚ) →ₗ[ℚ] ℚ) (∑ j, Finsupp.single (label j) (c j)) = s a
  rw [map_sum]
  change (∑ j, (Finsupp.single (label j) (c j)) a) = s a
  by_cases ha : a ∈ s.support
  · let j : Fin shape.holes := e ⟨a,ha⟩
    have hj : label j = a := by simp [label,j]
    rw [Finset.sum_eq_single j]
    · simp [Finsupp.single_apply,hj,c]
    · intro i _ hne
      have hia : label i ≠ a := fun h => hne (hinj (h.trans hj.symm))
      simp [Finsupp.single_apply,hia]
    · simp
  · rw [Finsupp.notMem_support_iff.mp ha]
    apply Finset.sum_eq_zero
    intro j _
    have hja : label j ≠ a := by
      intro h
      exact ha (h ▸ hmem j)
    simp [Finsupp.single_apply,hja]

theorem every_packet_has_N_hole_coordinates {I : Type*} (s : GSTPersistentDFold.Sigma I) :
    ∃ (shape : GSTNCohomology.NShape)
      (label : Fin shape.holes → I) (c : GSTNCohomologyV3.HoleCoordinates shape),
      Function.Injective label ∧ Program.holePacket shape label c = s := by
  obtain ⟨n,label,c,hinj,h⟩ := every_packet_has_canonical_holes s
  exact ⟨canonicalNShape n,label,c,hinj,h⟩

/-- Every permanent packet is the superposition of independently
read, genuine tower profiles on an even-channel chart. -/
theorem every_packet_has_physical_tower {I : Type*} (s : GSTPersistentDFold.Sigma I) :
    ∃ (r : ℕ) (label : Fin r → I)
      (c : GSTNCohomologyV3.HoleCoordinates (canonicalNShape r)),
      Function.Injective label ∧
      Program.holePacket (canonicalNShape r) label
        (fun i => ∑ j : Fin r, c j *
          GSTNCohomologyV3.towerHoleCoefficients (3^(2*j.val)) (canonicalNShape r) i) = s := by
  obtain ⟨r,label,c,hinj,h⟩ := every_packet_has_canonical_holes s
  refine ⟨r,label,c,hinj,?_⟩
  have hc : (fun i : Fin r => ∑ j : Fin r, c j *
      GSTNCohomologyV3.towerHoleCoefficients (3^(2*j.val)) (canonicalNShape r) i) = c :=
    funext (physical_tower_reconstruct r c)
  rw [hc]
  exact h

/-- The complete recursive cardinal Wave-II chain representation of a
permanent packet, with exact signed rational weights. -/
theorem every_packet_has_recursive_tower_chain {I : Type*}
    (s : GSTPersistentDFold.Sigma I) :
    ∃ (r D K : ℕ) (label : Fin r → I) (positive negative : ℕ → ℕ),
      0 < D ∧ Function.Injective label ∧
      Program.holePacket (canonicalNShape r) label
        (fun j => (D:ℚ)⁻¹ * ∑ k ∈ Finset.range K, (3:ℚ)^k *
          (GSTNCohomologyV3.towerHoleCoefficients (positive k) (canonicalNShape r) j -
           GSTNCohomologyV3.towerHoleCoefficients (negative k) (canonicalNShape r) j)) = s := by
  obtain ⟨r,label,c,hinj,hpacket⟩ := every_packet_has_canonical_holes s
  obtain ⟨D,K,pos,neg,hD,hcoord⟩ := rational_tower_chain r c
  refine ⟨r,D,K,label,pos,neg,hD,hinj,?_⟩
  have hDq : (D:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have hc : (fun j : Fin r => (D:ℚ)⁻¹ * ∑ k ∈ Finset.range K, (3:ℚ)^k *
      (GSTNCohomologyV3.towerHoleCoefficients (pos k) (canonicalNShape r) j -
       GSTNCohomologyV3.towerHoleCoefficients (neg k) (canonicalNShape r) j)) = c := by
    funext j
    rw [← hcoord j, ← mul_assoc, inv_mul_cancel₀ hDq, one_mul]
  rw [hc]
  exact hpacket

#print axioms every_packet_has_recursive_tower_chain

/-- Every genuine native cycle is the terminal wave of the original
Graph V2 driven by genuine N-cohomology tower profiles on one Sigma. -/
theorem every_native_cycle_is_physical_tower_graph_wave (k : Chart)
    (H : HodgeBigradedBettiData k.1) (Z : codimensionCycles k.1.X k.2)
    (R N start L : ℕ) :
    ∃ (chart : GSTGraphV2NonEuclidean.SevenAxes → Address) (n r : ℕ)
      (label : Fin r → Address)
      (c : GSTNCohomologyV3.HoleCoordinates (canonicalNShape r)),
      Function.Injective label ∧
      (GraphWave.node (program k H) chart R N start L
        (Program.holePacket (canonicalNShape r) label
          (fun i => ∑ j : Fin r, c j *
            GSTNCohomologyV3.towerHoleCoefficients (3^(2*j.val)) (canonicalNShape r) i),0,0)
        n).2.2.2 = Z := by
  obtain ⟨chart,n,s,hs⟩ := every_native_cycle_is_actual_graph_wave k H Z R N start L
  obtain ⟨r,label,c,hinj,hpacket⟩ := every_packet_has_physical_tower s
  exact ⟨chart,n,r,label,c,hinj,by rw [hpacket]; exact hs⟩

/-- The full original Graph V2 / permanent Sigma / recursive N-wave
chain, with actual algebraic cycles as terminal geometry. -/
theorem every_native_cycle_is_recursive_tower_graph_wave (k : Chart)
    (H : HodgeBigradedBettiData k.1) (Z : codimensionCycles k.1.X k.2)
    (R N start L : ℕ) :
    ∃ (chart : GSTGraphV2NonEuclidean.SevenAxes → Address)
      (n r D K : ℕ) (label : Fin r → Address) (positive negative : ℕ → ℕ),
      0 < D ∧ Function.Injective label ∧
      (GraphWave.node (program k H) chart R N start L
        (Program.holePacket (canonicalNShape r) label
          (fun j => (D:ℚ)⁻¹ * ∑ t ∈ Finset.range K, (3:ℚ)^t *
            (GSTNCohomologyV3.towerHoleCoefficients (positive t) (canonicalNShape r) j -
             GSTNCohomologyV3.towerHoleCoefficients (negative t) (canonicalNShape r) j)),0,0)
        n).2.2.2 = Z := by
  obtain ⟨chart,n,s,hs⟩ := every_native_cycle_is_actual_graph_wave k H Z R N start L
  obtain ⟨r,D,K,label,pos,neg,hD,hinj,hpacket⟩ := every_packet_has_recursive_tower_chain s
  exact ⟨chart,n,r,D,K,label,pos,neg,hD,hinj,by rw [hpacket]; exact hs⟩

#print axioms every_native_cycle_is_recursive_tower_graph_wave

#print axioms every_packet_has_physical_tower
#print axioms every_native_cycle_is_physical_tower_graph_wave

#print axioms every_packet_has_N_hole_coordinates

/-! ### Arbitrarily large cardinal extensions of the same source ontology -/

universe u

abbrev ExpandedSigma (J : Type u) := GSTPersistentDFold.Sigma (J × Address)

def expandedBirth (J : Type u) (k : Chart) :
    ExpandedSigma J →ₗ[ℚ] codimensionCycles k.1.X k.2 :=
  Finsupp.linearCombination ℚ (fun i : J × Address => source k i.2)

def expandPacket {J : Type u} (j : J) (s : PermanentSigma) : ExpandedSigma J :=
  s.sum fun i q => Finsupp.single (j,i) q

theorem expandedBirth_preserves {J : Type u} (j : J) (k : Chart) (s : PermanentSigma) :
    expandedBirth J k (expandPacket j s) = birth k s := by
  classical
  calc
    _ = s.sum (fun i q => expandedBirth J k (Finsupp.single (j,i) q)) :=
      map_finsuppSum (expandedBirth J k) s (fun i q => Finsupp.single (j,i) q)
    _ = s.sum (fun i q => q • source k i) := by
      have hsingle (i : Address) (q : ℚ) :
          expandedBirth J k (Finsupp.single (j,i) q) = q • source k i := by
        unfold expandedBirth
        rw [Finsupp.linearCombination_single]
      simp only [hsingle]
    _ = birth k s := by rw [birth,Finsupp.linearCombination_apply]

/-- With any nonempty new cardinal index, every original native source
is still represented exactly. Extension adds addresses, not a bound
or a new geometry axiom. -/
theorem expanded_native_surjective {J : Type u} (j : J) (k : Chart) :
    Function.Surjective (expandedBirth J k) := by
  intro Z
  refine ⟨expandPacket j (encode k Z), ?_⟩
  rw [expandedBirth_preserves,birth_encode]

/-- Every cardinal index embeds into its expanded reserve, including
through idle addresses; no largest cardinal is assumed. -/
theorem cardinal_index_embeds (J : Type u) :
    Function.Injective (fun j : J =>
      (Finsupp.single (j,none) (1 : ℚ) : ExpandedSigma J)) := by
  intro j k h
  exact congrArg Prod.fst (GSTPersistentDFold.sigma_address_injective _ h)

#print axioms expandedBirth_preserves
#print axioms expanded_native_surjective
#print axioms cardinal_index_embeds
#print axioms birth_encode
#print axioms every_native_cycle_has_permanent_packet
#print axioms exact_native_wave
#print axioms every_native_cycle_is_finite_wave
#print axioms wave_source_iff_native_representative
#print axioms permanent_class_range


/-! ### Persistent forcing with one and the same strict correspondence -/

section ForcedOrbit

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- Constant birth, two-memory D-fold. Unlike gated synthesis this
keeps the same fold and the same seed at EVERY step. -/
def forcedWave (T : Module.End ℚ M) (z : M) : ℕ → M
  | 0 => 0
  | 1 => z
  | n+2 => T (forcedWave T z (n+1)) + forcedWave T z n + z

/-- This is an exact change of basis of the strict orbit, not the
insertion of extra source directions. -/
theorem forcedWave_span_eq_orbit (T : Module.End ℚ M) (z : M)
    (orbit : ℕ → M) (hzero : orbit 0 = z)
    (hsucc : ∀ n, orbit (n+1) = T (orbit n)) :
    Submodule.span ℚ (Set.range (forcedWave T z)) =
      Submodule.span ℚ (Set.range orbit) := by
  let U := Submodule.span ℚ (Set.range orbit)
  let W := Submodule.span ℚ (Set.range (forcedWave T z))
  have hU (n : ℕ) : orbit n ∈ U := Submodule.subset_span ⟨n,rfl⟩
  have hzU : z ∈ U := hzero ▸ hU 0
  have hTU : ∀ x ∈ U, T x ∈ U := by
    have hm : U.map T ≤ U := by
      change Submodule.map T (Submodule.span ℚ (Set.range orbit)) ≤ U
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
      rw [← hsucc]
      exact hU _
    intro x hx
    exact hm (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  have hW (n : ℕ) : forcedWave T z n ∈ W :=
    Submodule.subset_span ⟨n,rfl⟩
  have hzW : z ∈ W := by simpa [forcedWave] using hW 1
  have hTW : ∀ x ∈ W, T x ∈ W := by
    have hm : W.map T ≤ W := by
      change Submodule.map T (Submodule.span ℚ (Set.range (forcedWave T z))) ≤ W
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
      cases n with
      | zero => simpa [forcedWave] using W.zero_mem
      | succ n =>
        have h : T (forcedWave T z (n+1)) =
            forcedWave T z (n+2) - forcedWave T z n - z := by
          rw [forcedWave]
          abel
        rw [h]
        exact W.sub_mem (W.sub_mem (hW (n+2)) (hW n)) hzW
    intro x hx
    exact hm (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  have hWU : ∀ n, forcedWave T z n ∈ U := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simpa [forcedWave] using U.zero_mem
      | 1 => simpa [forcedWave] using hzU
      | n+2 =>
        rw [forcedWave]
        exact U.add_mem (U.add_mem
          (hTU _ (ih (n+1) (by omega))) (ih n (by omega))) hzU
  have hUW : ∀ n, orbit n ∈ W := by
    intro n
    induction n with
    | zero => rw [hzero]; exact hzW
    | succ n ih => rw [hsucc]; exact hTW _ ih
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact hWU n
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact hUW n


/-- Finite chronological span, with an exclusive upper bound. -/
def wavePrefixSpan (f : ℕ → M) (r : ℕ) : Submodule ℚ M :=
  Submodule.span ℚ {x | ∃ i < r, f i = x}

theorem wavePrefix_mem (f : ℕ → M) {i r : ℕ} (hi : i < r) :
    f i ∈ wavePrefixSpan f r :=
  Submodule.subset_span ⟨i,hi,rfl⟩

theorem wavePrefix_mono (f : ℕ → M) {r s : ℕ} (h : r ≤ s) :
    wavePrefixSpan f r ≤ wavePrefixSpan f s := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact wavePrefix_mem f (lt_of_lt_of_le hi h)

/-- At every finite depth, persistent forcing has exactly the same
span as the original orbit prefix. The single initial zero costs no
rank; there is no need to pass to an infinite completion. -/
theorem forcedWave_prefix_eq_orbit (T : Module.End ℚ M) (z : M)
    (o : ℕ → M) (hzero : o 0 = z) (hsucc : ∀ n, o (n+1) = T (o n))
    (r : ℕ) :
    wavePrefixSpan (forcedWave T z) (r+1) = wavePrefixSpan o r := by
  let w := forcedWave T z
  have hT (n : ℕ) (x : M) (hx : x ∈ wavePrefixSpan o n) :
      T x ∈ wavePrefixSpan o (n+1) := by
    have hm : (wavePrefixSpan o n).map T ≤ wavePrefixSpan o (n+1) := by
      unfold wavePrefixSpan
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
      rw [← hsucc]
      exact wavePrefix_mem o (by omega)
    exact hm (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  have hTw (n : ℕ) (x : M) (hx : x ∈ wavePrefixSpan w (n+2)) :
      T x ∈ wavePrefixSpan w (n+3) := by
    have hm : (wavePrefixSpan w (n+2)).map T ≤ wavePrefixSpan w (n+3) := by
      unfold wavePrefixSpan
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
      cases i with
      | zero => simpa [w,forcedWave] using (wavePrefixSpan w (n+3)).zero_mem
      | succ i =>
        have he : T (w (i+1)) = w (i+2) - w i - z := by
          change T (forcedWave T z (i+1)) = _
          change _ = forcedWave T z (i+2) - forcedWave T z i - z
          rw [forcedWave]
          abel
        have hz : z ∈ wavePrefixSpan w (n+3) := by
          simpa [w,forcedWave] using
            (wavePrefix_mem w (i := 1) (r := n+3) (by omega))
        rw [he]
        exact (wavePrefixSpan w (n+3)).sub_mem
          ((wavePrefixSpan w (n+3)).sub_mem
            (wavePrefix_mem w (by omega)) (wavePrefix_mem w (by omega))) hz
    exact hm (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  have hwo : ∀ n, w n ∈ wavePrefixSpan o n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simpa [w,forcedWave] using (wavePrefixSpan o 0).zero_mem
      | 1 => simpa [w,forcedWave,hzero] using
          (wavePrefix_mem o (i := 0) (r := 1) (by omega))
      | n+2 =>
        change T (w (n+1)) + w n + z ∈ wavePrefixSpan o (n+2)
        exact (wavePrefixSpan o (n+2)).add_mem
          ((wavePrefixSpan o (n+2)).add_mem
            (hT (n+1) _ (ih (n+1) (by omega)))
            (wavePrefix_mono o (by omega) (ih n (by omega))))
          (hzero ▸ wavePrefix_mem o (i := 0) (r := n+2) (by omega))
  have how : ∀ n, o n ∈ wavePrefixSpan w (n+2) := by
    intro n
    induction n with
    | zero =>
      rw [hzero]
      simpa [w,forcedWave] using (wavePrefix_mem w (i := 1) (r := 2) (by omega))
    | succ n ih => rw [hsucc]; exact hTw n _ ih
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i,hi,rfl⟩
    exact wavePrefix_mono o (by omega) (hwo i)
  · rintro _ ⟨i,hi,rfl⟩
    exact wavePrefix_mono w (by omega) (how i)

#print axioms forcedWave_prefix_eq_orbit

/-- Once an actual single-fold orbit prefix stops increasing, it
contains the whole orbit. -/
theorem orbitPrefix_stabilizes (T : Module.End ℚ M) (o : ℕ → M)
    (hsucc : ∀ n, o (n+1) = T (o n)) (n : ℕ)
    (heq : wavePrefixSpan o n = wavePrefixSpan o (n+1)) :
    Submodule.span ℚ (Set.range o) = wavePrefixSpan o n := by
  let U := wavePrefixSpan o n
  have hz : o 0 ∈ U := by
    change o 0 ∈ wavePrefixSpan o n
    rw [heq]
    exact wavePrefix_mem o (by omega)
  have hT : U.map T ≤ U := by
    change (wavePrefixSpan o n).map T ≤ wavePrefixSpan o n
    conv_rhs => rw [heq]
    unfold wavePrefixSpan
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    rw [← hsucc]
    exact wavePrefix_mem o (by omega)
  have hall : ∀ i, o i ∈ U := by
    intro i
    induction i with
    | zero => exact hz
    | succ i ih =>
      rw [hsucc]
      exact hT (Submodule.mem_map.mpr ⟨o i,ih,rfl⟩)
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i,rfl⟩
    exact hall i
  · rintro _ ⟨i,hi,rfl⟩
    exact Submodule.subset_span ⟨i,rfl⟩

/-- Exactly dim(M) noninitial-zero persistent observations suffice
whenever (and only whenever) the original strict orbit is cyclic. -/
theorem forcedWave_finrank_iff (T : Module.End ℚ M) (z : M)
    (o : ℕ → M) (hzero : o 0 = z) (hsucc : ∀ n, o (n+1) = T (o n))
    [FiniteDimensional ℚ M] :
    wavePrefixSpan (forcedWave T z) (Module.finrank ℚ M+1) = ⊤ ↔
      Submodule.span ℚ (Set.range o) = ⊤ := by
  rw [forcedWave_prefix_eq_orbit T z o hzero hsucc]
  constructor
  · intro h
    apply top_unique
    rw [← h]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact Submodule.subset_span ⟨i,rfl⟩
  · intro h
    by_contra hnot
    let d := Module.finrank ℚ M
    have hlt (n : ℕ) (hn : n < d) :
        wavePrefixSpan o n < wavePrefixSpan o (n+1) := by
      refine lt_of_le_of_ne (wavePrefix_mono o (by omega)) ?_
      intro he
      have hnTop : wavePrefixSpan o n = ⊤ :=
        (orbitPrefix_stabilizes T o hsucc n he).symm.trans h
      apply hnot
      apply top_unique
      rw [← hnTop]
      exact wavePrefix_mono o (by omega)
    have hr : ∀ n ≤ d, n ≤ Module.finrank ℚ (wavePrefixSpan o n) := by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        intro hn
        have ha := ih (by omega)
        have hb := Submodule.finrank_lt_finrank_of_lt (hlt n (by omega))
        omega
    apply hnot
    exact Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (hr d le_rfl))

#print axioms orbitPrefix_stabilizes
#print axioms forcedWave_finrank_iff

/-- Every linear commuting square transports the entire persistent wave,
including the constant injection at each depth. -/
theorem forcedWave_map {B : Type*} [AddCommGroup B] [Module ℚ B]
    (f : M →ₗ[ℚ] B) (N : Module.End ℚ M) (T : Module.End ℚ B)
    (z : M) (hn : ∀ x, f (N x) = T (f x)) :
    ∀ n, f (forcedWave N z n) = forcedWave T (f z) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [forcedWave]
    | 1 => simp [forcedWave]
    | n+2 =>
      rw [forcedWave,forcedWave,map_add,map_add,hn,
        ih (n+1) (by omega),ih n (by omega)]

#print axioms forcedWave_map

end ForcedOrbit

open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeFiberedCosmology

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
variable {p : ℕ}

/-- One strict word, with the entire global reserve interpreted on
the original X. Its fixed packet is the encoded actual seed cycle. -/
def strictPermanentProgram (C : RealizedCorrespondenceKrylovCertificate V H p) :
    Program Address Unit (codimensionCycles V.X p)
      (RationalSingularCohomology H.analytification (2*p)) (H.cycleClass p) :=
  originalXProgram H p (fun _ => C.word) (fun _ => source (V,p))

theorem strictPermanent_birth (C : RealizedCorrespondenceKrylovCertificate V H p) :
    (strictPermanentProgram C).birth () (encode (V,p) C.seedCycle) = C.seedCycle :=
  birth_encode (V,p) C.seedCycle

/-- The actual permanent native source is repeated, not consumed.
Each output reads the same strict fold's two-memory recurrence. -/
theorem strictPermanent_run (C : RealizedCorrespondenceKrylovCertificate V H p) :
    ∀ n, (strictPermanentProgram C).nativeRun (fun _ => ())
      (encode (V,p) C.seedCycle,0,0) (n+1) =
      (encode (V,p) C.seedCycle,
        forcedWave (realizedWordPair C.word).cycleOperator C.seedCycle n,
        forcedWave (realizedWordPair C.word).cycleOperator C.seedCycle (n+1)) := by
  intro n
  induction n with
  | zero =>
    change (encode (V,p) C.seedCycle,0,
      (realizedWordPair C.word).cycleOperator 0 + 0 +
        (strictPermanentProgram C).birth () (encode (V,p) C.seedCycle)) = _
    rw [strictPermanent_birth]
    simp [forcedWave]
  | succ n ih =>
    rw [Program.nativeRun,ih]
    change (encode (V,p) C.seedCycle,
      forcedWave (realizedWordPair C.word).cycleOperator C.seedCycle (n+1),
      (realizedWordPair C.word).cycleOperator
        (forcedWave (realizedWordPair C.word).cycleOperator C.seedCycle (n+1)) +
        forcedWave (realizedWordPair C.word).cycleOperator C.seedCycle n +
        (strictPermanentProgram C).birth () (encode (V,p) C.seedCycle)) = _
    rw [strictPermanent_birth]
    simp only [forcedWave]

/-- The permanent forcing does not alter the original GST cyclicity
condition on the actual rational Hodge fiber. -/
theorem strictPermanent_cyclic_iff
    (C : RealizedCorrespondenceKrylovCertificate V H p) :
    Submodule.span ℚ (Set.range (forcedWave C.hodgeOperator C.seed)) = ⊤ ↔
      C.IsKrylovCyclic := by
  change _ = ⊤ ↔ Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤
  rw [forcedWave_span_eq_orbit C.hodgeOperator C.seed C.hodgeOrbit rfl (fun _ => rfl)]

/-- The finite Hodge rank is the exact test depth for the original
single-fold hypothesis, even after introducing permanent Sigma. -/
theorem strictPermanent_finrank_iff
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)] :
    wavePrefixSpan (forcedWave C.hodgeOperator C.seed)
      (Module.finrank ℚ (ClassicalHodgeFiber V H p)+1) = ⊤ ↔
      C.IsKrylovCyclic := by
  change _ ↔ Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤
  exact forcedWave_finrank_iff C.hodgeOperator C.seed C.hodgeOrbit rfl (fun _ => rfl)

#print axioms strictPermanent_finrank_iff

/-- Exact native/Betti comparison for the persistent forcing law. -/
theorem strictPermanent_wave_class
    (C : RealizedCorrespondenceKrylovCertificate V H p) :
    ∀ n, H.cycleClass p
        (forcedWave (realizedWordPair C.word).cycleOperator C.seedCycle n) =
      (forcedWave C.hodgeOperator C.seed n).1 := by
  intro n
  let U := rationalHodgeSubspace (H.hodgeBigrading p)
  have hn := forcedWave_map (H.cycleClass p)
    (realizedWordPair C.word).cycleOperator
    (realizedWordPair C.word).cohomologyOperator C.seedCycle
    (realizedWordPair C.word).cycleClass_cycleOperator n
  have hH := forcedWave_map U.subtype C.hodgeOperator
    (realizedWordPair C.word).cohomologyOperator C.seed (fun _ => rfl) n
  exact hn.trans hH.symm

/-- A true unit-digit readout of the permanent wave suffices for the
ORIGINAL strict orbit hypothesis; no second operator is needed. -/
theorem strictPermanent_cyclic_of_unit_readouts
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ (ClassicalHodgeFiber V H p))
    (hunit : ∀ j : ι, ∃ n : ℕ, ∃ d : ι → ℤ,
      forcedWave C.hodgeOperator C.seed n =
        b j + (3 : ℚ) • GSTNativeWorldtraceSourceReturn.decode b d) :
    C.IsKrylovCyclic := by
  apply GSTHodgeProofSpine.cyclic_of_native_worldtrace_unit_orbit C b
  intro j
  obtain ⟨n,d,hd⟩ := hunit j
  have hm : forcedWave C.hodgeOperator C.seed n ∈
      Submodule.span ℚ (Set.range C.hodgeOrbit) := by
    rw [← forcedWave_span_eq_orbit C.hodgeOperator C.seed C.hodgeOrbit rfl (fun _ => rfl)]
    exact Submodule.subset_span ⟨n,rfl⟩
  exact ⟨_,hm,d,hd⟩

/-- LOCAL physical readout curvature is sufficient: the same
permanent source contributes at each edge. The proof transports
one digit match from the root along the entire recursive wave. -/
theorem forcedWave_digit_chain
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ (ClassicalHodgeFiber V H p))
    (hT : GSTNativeWorldtraceCurvature.PreservesCarry b C.hodgeOperator)
    (v : ℕ → ClassicalHodgeFiber V H p) (r : ℕ)
    (hzero : v 0 = 0)
    (hseed : GSTNativeWorldtraceCurvature.SameDigit b C.seed (v 1))
    (hedge : ∀ n, n+2 ≤ r → GSTNativeWorldtraceCurvature.SameDigit b
      (C.hodgeOperator (v (n+1)) + v n + C.seed) (v (n+2))) :
    ∀ n, n ≤ r → GSTNativeWorldtraceCurvature.SameDigit b
      (forcedWave C.hodgeOperator C.seed n) (v n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hr
    match n with
    | 0 => simpa [forcedWave,hzero] using
        GSTNativeWorldtraceCurvature.sameDigit_refl b (0 : ClassicalHodgeFiber V H p)
    | 1 => simpa [forcedWave] using hseed
    | n+2 =>
      have ha := GSTNativeWorldtraceCurvature.sameDigit_map b C.hodgeOperator hT
        (ih (n+1) (by omega) (by omega))
      have hb := GSTNativeWorldtraceCurvature.sameDigit_add b ha (ih n (by omega) (by omega))
      have hc := GSTNativeWorldtraceCurvature.sameDigit_add b hb
        (GSTNativeWorldtraceCurvature.sameDigit_refl b C.seed)
      simpa only [forcedWave] using
        GSTNativeWorldtraceCurvature.sameDigit_trans b hc (hedge n hr)

/-- One strict geometric word with the owner-native local digit
curvature along a full basis readout yields the original GST
cyclicity. No separate target-cycle assumptions are introduced. -/
theorem strictPermanent_cyclic_of_digit_chain
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ (ClassicalHodgeFiber V H p))
    (hT : GSTNativeWorldtraceCurvature.PreservesCarry b C.hodgeOperator)
    (v : ℕ → ClassicalHodgeFiber V H p) (r : ℕ)
    (hzero : v 0 = 0)
    (hseed : GSTNativeWorldtraceCurvature.SameDigit b C.seed (v 1))
    (hedge : ∀ n, n+2 ≤ r → GSTNativeWorldtraceCurvature.SameDigit b
      (C.hodgeOperator (v (n+1)) + v n + C.seed) (v (n+2)))
    (hcover : ∀ j : ι, ∃ n ≤ r, v n = b j) :
    C.IsKrylovCyclic := by
  apply strictPermanent_cyclic_of_unit_readouts C b
  intro j
  obtain ⟨n,hr,hn⟩ := hcover j
  obtain ⟨d,hd⟩ := forcedWave_digit_chain C b hT v r hzero hseed hedge n hr
  exact ⟨n,d,by rw [← hn]; exact hd⟩

#print axioms forcedWave_digit_chain
#print axioms strictPermanent_cyclic_of_digit_chain

#print axioms strictPermanent_wave_class
#print axioms strictPermanent_cyclic_of_unit_readouts

#print axioms forcedWave_span_eq_orbit
#print axioms strictPermanent_birth
#print axioms strictPermanent_run
#print axioms strictPermanent_cyclic_iff

end GSTPermanentGeometryReserve
