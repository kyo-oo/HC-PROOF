import GSTSUniversalRead
import GSTCanonicalGenuineFamily

/-!
A scalar test for genuine letters on the original scheme. In the canonical
family a failure of the orbit law either gives a source detector or takes
place in a fiber already equal to the entire native range.
-/
noncomputable section
namespace GSTSConstructionField.QuantaFlux.Return
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeAtomicAnnihilator
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTNativeCodimensionCyclePresentation GSTNativeActualPulseRange
open GSTHodgeProofSpine GSTCanonicalGenuineFamily
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTSConstructionField.QuantaFlux.UniversalRead GSTSConstructionField.QuantaFlux.Native
set_option maxHeartbeats 8000000

section
variable {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
local notation "E" => RationalSingularCohomology H.analytification (2*p)
local notation "U" => rationalHodgeSubspace (H.hodgeBigrading p)
local notation "Z" => codimensionCycles V.X p
variable {n : ℕ} (z : Fin n → codimensionCycles V.X p)

/-- The test pays every geometric multiplicity through nativeOperator. -/
def score (q : Fin n → E →ₗ[ℚ] ℚ) (R : RealizedFiniteClosedCorrespondence V H p) : ℚ :=
  ∑ i : Fin n, q i (H.cycleClass p (R.geometry.nativeOperator p (z i)))

theorem score_eq (F : (Fin n → E) →ₗ[ℚ] ℚ) (R : RealizedFiniteClosedCorrespondence V H p) :
    score H p z (fun i => F.comp (slot H p i)) R =
      F (readout H p z R.cohomologyOperator) := by
  rw [split_slots H p F]
  unfold score
  apply Finset.sum_congr rfl
  intro i _
  rw [R.cycleClass_natural]
  rfl

/-- A nonzero response on any finite signed word comes from a single
letter already in that very word. -/
theorem select_letter (q : Fin n → E →ₗ[ℚ] ℚ) (W : RealizedCorrespondenceWord V H p)
    (hit : (∑ i : Fin n, q i ((realizedWordPair W).cohomologyOperator
      (H.cycleClass p (z i)))) ≠ 0) :
    ∃ (a : ℚ) (R : RealizedFiniteClosedCorrespondence V H p),
      (a,R) ∈ W ∧ a ≠ 0 ∧ score H p z q R ≠ 0 := by
  induction W with
  | nil =>
    exfalso
    apply hit
    apply Finset.sum_eq_zero
    intro i _
    exact map_zero (q i)
  | cons a w ih =>
    obtain ⟨t,R⟩ := a
    by_cases first : t * score H p z q R = 0
    · have tail : (∑ i : Fin n, q i ((realizedWordPair w).cohomologyOperator
          (H.cycleClass p (z i)))) ≠ 0 := by
        intro zero
        apply hit
        change (∑ i : Fin n, q i ((t • R.cohomologyOperator +
          (realizedWordPair w).cohomologyOperator) (H.cycleClass p (z i)))) = 0
        simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
          smul_eq_mul,Finset.sum_add_distrib,zero,add_zero,← Finset.mul_sum]
        simpa only [score,R.cycleClass_natural] using first
      obtain ⟨s,S,mem,ne,ok⟩ := ih tail
      exact ⟨s,S,List.mem_cons_of_mem _ mem,ne,ok⟩
    · exact ⟨t,R,by simp,fun eq => first (by rw [eq,zero_mul]),
        fun eq => first (by rw [eq,mul_zero])⟩

/-- Two native classes and a fixed read per pulse. The sum is zero
even when a single correspondence moves every pulse. -/
structure Cancellation (c : Z) (q : Fin n → E →ₗ[ℚ] ℚ) : Prop where
  live : H.cycleClass p c ≠ 0
  independent : H.cycleClass p (∑ i, q i (H.cycleClass p c) • z i) ∉
    Submodule.span ℚ {H.cycleClass p c}
  zero : ∀ R : RealizedFiniteClosedCorrespondence V H p, score H p z q R = 0

theorem cancellation_of_block (b c : Z) (g : E →ₗ[ℚ] ℚ) (F : (Fin n → E) →ₗ[ℚ] ℚ)
    (h : Blocked H p z b c g F) :
    Cancellation H p z c (fun i => F.comp (slot H p i)) := by
  have outside := (extract_cycle H p z b c g F h).outside
  rw [pull_apply] at outside
  refine ⟨h.output.2,outside,?_⟩
  intro R
  rw [score_eq]
  have single := h.silent [(1,R)]
  change F (readout H p z ((1 : ℚ) • R.cohomologyOperator + 0)) = 0 at single
  rwa [one_smul,add_zero] at single

/-- The other alternative has an independently visible Hodge direction
and a detector killing every genuine native cycle. -/
def Missing : Prop :=
  ∃ (α : ClassicalHodgeFiber V H p) (r : E →ₗ[ℚ] ℚ),
    r α.val = 1 ∧ ∀ a : Z, r (H.cycleClass p a) = 0

theorem missing_of_out (α : ClassicalHodgeFiber V H p)
    (out : α.val ∉ LinearMap.range (H.cycleClass p)) : Missing H p := by
  obtain ⟨r,blind,see⟩ := exists_linearFunctional_separating_submodule _ _ out
  refine ⟨α,(r α.val)⁻¹ • r,inv_mul_cancel₀ see,?_⟩
  intro a
  rw [LinearMap.smul_apply,blind _ ⟨a,rfl⟩,smul_zero]
end

section
variable (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p : ℕ)
local notation "H" => canonicalGenuineFamilyOf inp V
local notation "E" => RationalSingularCohomology (inp.analytification V) (2*p)
local notation "U" => ClassicalHodgeFiber V H p
local notation "Z" => codimensionCycles V.X p
local notation "d" => Module.finrank ℚ (ClassicalHodgeFiber V H p)

theorem native_le : LinearMap.range ((H).cycleClass p) ≤ U := by
  rintro _ ⟨a,rfl⟩
  exact canonical_algebraic_is_hodge inp V p a

theorem range_of_no_missing (ok : ¬ Missing H p) :
    LinearMap.range ((H).cycleClass p) = U := by
  refine le_antisymm (native_le inp V p) ?_
  intro x hx
  exact Classical.byContradiction fun h => ok (missing_of_out H p ⟨x,hx⟩ h)

/-- A witness includes the entire determining pulse list. Every actual
endomorphism graph is tested, independently of any extension off range. -/
def Obstruction : Prop :=
  Missing H p ∨
    (LinearMap.range ((H).cycleClass p) = U ∧
    ∃ (z : Fin d → Z) (c : Z) (q : Fin d → E →ₗ[ℚ] ℚ),
      Bank H p z ∧ Cancellation H p z c q ∧
      ∀ f : ComplexSchemeEndomorphism V,
        score H p z q (canonicalGraphLetter inp V f p) = 0)

/-- The chart needs finite dimension only on the independently defined
Hodge fiber. No native dimension or basis cycles are supplied. -/
theorem inspect_chart [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)] :
    (∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic) ∨
    Obstruction inp V p := by
  classical
  by_cases miss : Missing H p
  · exact Or.inr (Or.inl miss)
  have eq := range_of_no_missing inp V p miss
  let _ : FiniteDimensional ℚ (LinearMap.range ((H).cycleClass p)) :=
    Submodule.finiteDimensional_of_le (native_le inp V p)
  have bank : ∃ z : Fin d → Z, Bank H p z := by
    have make := GSTSConstructionField.QuantaFlux.UniversalRead.build H p
    rw [eq] at make
    exact make
  obtain ⟨z,hz⟩ := bank
  rcases chart H p z hz with yes|⟨α,out⟩|⟨b,c,g,F,h⟩
  · exact Or.inl yes
  · exact False.elim (miss (missing_of_out H p α out))
  · have bad := cancellation_of_block H p z b c g F h
    exact Or.inr (Or.inr ⟨eq,z,c,_,hz,bad,fun f =>
      bad.zero (canonicalGraphLetter inp V f p)⟩)

#print axioms select_letter
#print axioms cancellation_of_block
#print axioms inspect_chart
end

/-- The success branch is the repository's original universal statement.
If it fails, the obstruction occurs at a definite original V and grade. -/
theorem family_alternative (inp : ClassicalG0Inputs)
    (finite : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      FiniteDimensional ℚ (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    GSTHypothesis (canonicalGenuineFamilyOf inp) ∨
    ∃ (V : SmoothProjectiveComplexScheme) (p : ℕ), Obstruction inp V p := by
  classical
  by_cases bad : ∃ (V : SmoothProjectiveComplexScheme) (p : ℕ), Obstruction inp V p
  · exact Or.inr bad
  left
  intro V p
  let _ := finite V p
  exact (inspect_chart inp V p).resolve_right (fun h => bad ⟨V,p,h⟩)

#print axioms family_alternative

section TwoPoints

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- If two inputs and their sum keep their own lines, they have the same
multiplier as soon as the first input is nonzero. -/
theorem same_rate (T : Module.End ℚ M) (x y : M) (t : ℚ)
    (hx : x ≠ 0) (ex : T x = t • x)
    (ey : T y ∈ Submodule.span ℚ {y})
    (es : T (x+y) ∈ Submodule.span ℚ {x+y}) : T y = t • y := by
  classical
  by_cases inside : y ∈ Submodule.span ℚ {x}
  · obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp inside
    rw [map_smul,ex,smul_comm]
  obtain ⟨r,blind,see⟩ := exists_linearFunctional_separating_submodule _ _ inside
  have rx : r x = 0 := blind x (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨u,hu⟩ := Submodule.mem_span_singleton.mp ey
  obtain ⟨v,hv⟩ := Submodule.mem_span_singleton.mp es
  rw [map_add,ex,← hu,smul_add] at hv
  have test := congrArg r hv
  simp only [map_add,map_smul,rx,smul_eq_mul,mul_zero,zero_add] at test
  have vu : v = u := mul_right_cancel₀ see test
  subst v
  have ut : u = t := by
    have eq : (u-t) • x = 0 := by
      rw [sub_smul,sub_eq_zero]
      exact add_right_cancel hv
    exact sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_right hx)
  exact hu.symm.trans (by rw [ut])

variable (V : SmoothProjectiveComplexScheme) (p : ℕ)
  (cl : (codimensionCycles V.X p) →ₗ[ℚ] M)

/-- Test one point or the reduced union of two points on X. A word which
moves no such line is necessarily scalar on all native classes. -/
theorem two_point_test (T : Module.End ℚ M) :
    (∃ t : ℚ, ∀ a, T (cl a) = t • cl a) ∨
    ∃ a : codimensionCycles V.X p, a ∈ pulseSet V p ∧ ReducedPair V p a ∧
      T (cl a) ∉ Submodule.span ℚ {cl a} := by
  classical
  by_cases move : ∃ a : codimensionCycles V.X p, a ∈ pulseSet V p ∧ ReducedPair V p a ∧
      T (cl a) ∉ Submodule.span ℚ {cl a}
  · exact Or.inr move
  left
  let e := codimensionPointCycle V.X p
  have stay (a : codimensionCycles V.X p) (ha : a ∈ pulseSet V p) (pair : ReducedPair V p a) :
      T (cl a) ∈ Submodule.span ℚ {cl a} :=
    Classical.byContradiction fun h => move ⟨a,ha,pair,h⟩
  have atom (x : CodimensionPoint V.X p) :
      T (cl (e x)) ∈ Submodule.span ℚ {cl (e x)} :=
    stay _ (genuine_atom_mem V p x) (Or.inr ⟨x,Or.inl rfl⟩)
  by_cases active : ∃ x : CodimensionPoint V.X p, cl (e x) ≠ 0
  · obtain ⟨x,hx⟩ := active
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (atom x)
    have all (y : CodimensionPoint V.X p) : T (cl (e y)) = t • cl (e y) := by
      by_cases h : x = y
      · subst y
        exact ht.symm
      have joint := stay (e x + e y) (pair_pulse V p x y h)
        (Or.inr ⟨x,Or.inr ⟨y,h,rfl⟩⟩)
      rw [map_add] at joint
      exact same_rate T _ _ t hx ht.symm (atom y) joint
    let P := LinearMap.ker (T - t • LinearMap.id)
    have sub : LinearMap.range cl ≤ P := by
      apply atoms_cover V p cl
      intro y
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (all y))
    refine ⟨t,fun a => ?_⟩
    have eq := LinearMap.mem_ker.mp (sub ⟨a,rfl⟩)
    rw [LinearMap.sub_apply] at eq
    exact sub_eq_zero.mp eq
  · have sub : LinearMap.range cl ≤ (⊥ : Submodule ℚ M) := by
      apply atoms_cover V p cl
      intro y
      exact (Submodule.mem_bot ℚ).mpr (Classical.byContradiction fun ne => active ⟨y,ne⟩)
    refine ⟨0,fun a => ?_⟩
    have eq : cl a = 0 := (Submodule.mem_bot ℚ).mp (sub ⟨a,rfl⟩)
    rw [eq,map_zero,smul_zero]

#print axioms two_point_test
end TwoPoints

section Plane
variable {M : Type*} [AddCommGroup M] [Module ℚ M]

theorem plane_fill (U P : Submodule ℚ M) [FiniteDimensional ℚ U]
    (small : Module.finrank ℚ U ≤ 2) (sub : P ≤ U)
    (x y : M) (hx : x ∈ P) (hy : y ∈ P) (nz : x ≠ 0)
    (off : y ∉ Submodule.span ℚ {x}) : P = U := by
  let L := Submodule.span ℚ {x}
  have lp : L ≤ P := by
    apply Submodule.span_le.mpr
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    exact ha.symm ▸ hx
  have step : L < P := lt_of_le_not_ge lp fun back => off (back hy)
  have start : (⊥ : Submodule ℚ M) < L := by
    refine lt_of_le_not_ge bot_le ?_
    intro back
    exact nz ((Submodule.mem_bot ℚ).mp (back (Submodule.subset_span (Set.mem_singleton _))))
  let _ : FiniteDimensional ℚ P := Submodule.finiteDimensional_of_le sub
  let _ : FiniteDimensional ℚ L := Submodule.finiteDimensional_of_le lp
  have h₁ := Submodule.finrank_lt_finrank_of_lt start
  have h₂ := Submodule.finrank_lt_finrank_of_lt step
  exact Submodule.eq_of_le_of_finrank_le sub (by omega)

variable (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p : ℕ)
local notation "H" => canonicalGenuineFamilyOf inp V
local notation "U" => ClassicalHodgeFiber V H p
local notation "d" => Module.finrank ℚ (ClassicalHodgeFiber V H p)

/-- In Hodge dimension at most two, every single realized correspondence
either acts by one scalar on every native class or supplies the actual
cyclic word with a seed of at most two points. -/
theorem one_letter_plane [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)] (small : d ≤ 2)
    (R : RealizedFiniteClosedCorrespondence V H p) :
    (∃ t : ℚ, ∀ a, R.cohomologyOperator ((H).cycleClass p a) = t • (H).cycleClass p a) ∨
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.word = [(1,R)] ∧ C.seedCycle ∈ pulseSet V p ∧
      ReducedPair V p C.seedCycle ∧ C.IsKrylovCyclic := by
  rcases two_point_test V p ((H).cycleClass p) R.cohomologyOperator with scalar|move
  · exact Or.inl scalar
  right
  obtain ⟨a,ha,pair,off⟩ := move
  let x := (H).cycleClass p a
  let y := R.cohomologyOperator x
  have nz : x ≠ 0 := by
    intro e
    apply off
    change R.cohomologyOperator x ∈ Submodule.span ℚ {x}
    rw [e,map_zero]
    exact Submodule.zero_mem _
  have full : LinearMap.range ((H).cycleClass p) = U :=
    plane_fill (U) _ small (native_le inp V p) x y ⟨a,rfl⟩
      ⟨R.geometry.nativeOperator p a,R.cycleClass_natural a⟩ nz off
  let W : RealizedCorrespondenceWord V H p := [(1,R)]
  have act : (realizedWordPair W).cohomologyOperator = R.cohomologyOperator := by
    change (1 : ℚ) • R.cohomologyOperator + 0 = _
    rw [one_smul,add_zero]
  have keep : ∀ α : ClassicalHodgeFiber V H p,
      (realizedWordPair W).cohomologyOperator α.val ∈ U := by
    intro α
    have hα : α.val ∈ LinearMap.range ((H).cycleClass p) := by
      rw [full]
      exact α.property
    exact native_le inp V p (realizedWord_range_stable W _ hα)
  let C : RealizedCorrespondenceKrylovCertificate V H p :=
    ⟨W,keep,a,canonical_algebraic_is_hodge inp V p a⟩
  refine ⟨C,rfl,ha,pair,?_⟩
  let P := Submodule.span ℚ (Set.range C.hodgeOrbit)
  have hp : P.map (U).subtype ≤ U := by
    rintro _ ⟨b,_,rfl⟩
    exact b.property
  have x0 : (C.hodgeOrbit 0).val = x := rfl
  have y1 : (C.hodgeOrbit 1).val = y := by
    change (realizedWordPair W).cohomologyOperator x = R.cohomologyOperator x
    rw [act]
  have eq : P.map (U).subtype = U :=
    plane_fill (U) _ small hp x y
      ⟨C.hodgeOrbit 0,Submodule.subset_span ⟨0,rfl⟩,x0⟩
      ⟨C.hodgeOrbit 1,Submodule.subset_span ⟨1,rfl⟩,y1⟩ nz off
  apply top_unique
  intro α _
  have mem : α.val ∈ P.map (U).subtype := by
    rw [eq]
    exact α.property
  obtain ⟨b,hb,eb⟩ := mem
  exact (show b = α from Subtype.ext eb) ▸ hb

#print axioms one_letter_plane

/-- If the sum leaves a subspace, a letter in the list already leaves it. -/
theorem leave (W : RealizedCorrespondenceWord V H p)
    (x : RationalSingularCohomology (H).analytification (2*p))
    (P : Submodule ℚ (RationalSingularCohomology (H).analytification (2*p)))
    (off : (realizedWordPair W).cohomologyOperator x ∉ P) :
    ∃ (t : ℚ) (R : RealizedFiniteClosedCorrespondence V H p),
      (t,R) ∈ W ∧ R.cohomologyOperator x ∉ P := by
  classical
  induction W with
  | nil => exact False.elim (off (Submodule.zero_mem P))
  | cons a w ih =>
    obtain ⟨q,R⟩ := a
    by_cases h : R.cohomologyOperator x ∈ P
    · have rest : (realizedWordPair w).cohomologyOperator x ∉ P := by
        intro hw
        exact off (Submodule.add_mem P (Submodule.smul_mem P q h) hw)
      obtain ⟨t,S,mem,hit⟩ := ih rest
      exact ⟨t,S,List.mem_cons_of_mem _ mem,hit⟩
    · exact ⟨q,R,by simp,h⟩

/-- At dimension two a cyclic word of arbitrary length compresses to
one of its actual letters, with a whole one- or two-point seed. -/
theorem compress_plane [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)] (two : d = 2)
    (C : RealizedCorrespondenceKrylovCertificate V H p) (cyclic : C.IsKrylovCyclic) :
    ∃ (t : ℚ) (R : RealizedFiniteClosedCorrespondence V H p)
      (D : RealizedCorrespondenceKrylovCertificate V H p),
      (t,R) ∈ C.word ∧ D.word = [(1,R)] ∧ D.seedCycle ∈ pulseSet V p ∧
      ReducedPair V p D.seedCycle ∧ D.IsKrylovCyclic := by
  let x := (H).cycleClass p C.seedCycle
  have off : (realizedWordPair C.word).cohomologyOperator x ∉ Submodule.span ℚ {x} := by
    intro onLine
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp onLine
    have eigen : C.hodgeOperator C.seed = t • C.seed := Subtype.ext ht.symm
    let L := Submodule.span ℚ {C.seed}
    have orbit (j : ℕ) : C.hodgeOrbit j ∈ L := by
      induction j with
      | zero => exact Submodule.subset_span (Set.mem_singleton _)
      | succ j ih =>
        obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp ih
        change C.hodgeOperator (C.hodgeOrbit j) ∈ L
        rw [← hs,map_smul,eigen]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_singleton _)))
    have le : Submodule.span ℚ (Set.range C.hodgeOrbit) ≤ L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact orbit j
    change Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤ at cyclic
    rw [cyclic] at le
    have small : d ≤ 1 := finrank_le_one_iff.mpr
      ⟨C.seed,fun y => Submodule.mem_span_singleton.mp (le (show y ∈ (⊤ : Submodule ℚ (ClassicalHodgeFiber V H p)) from trivial))⟩
    omega
  obtain ⟨t,R,mem,hit⟩ := leave inp V p C.word x _ off
  rcases one_letter_plane inp V p (le_of_eq two) R with ⟨s,scalar⟩|⟨D,word,ha,pair,ok⟩
  · exact False.elim (hit (Submodule.mem_span_singleton.mpr ⟨s,(scalar C.seedCycle).symm⟩))
  · exact ⟨t,R,D,mem,word,ha,pair,ok⟩

#print axioms compress_plane
end Plane

section Termination
variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- A last nonzero tick followed by zero forces a strict loss of one
dimension at each restriction to the remaining kernel. -/
theorem ticks (T : Module.End ℚ M) (n : ℕ) (P : Submodule ℚ M)
    [FiniteDimensional ℚ P] (keep : ∀ x ∈ P, T x ∈ P)
    (x : M) (hx : x ∈ P) (last : (T ^ n) x ≠ 0) (stop : (T ^ (n+1)) x = 0) :
    n+1 ≤ Module.finrank ℚ P := by
  induction n generalizing P x with
  | zero =>
    have lt : (⊥ : Submodule ℚ M) < P := by
      refine lt_of_le_not_ge bot_le ?_
      intro back
      exact last (by simpa using ((Submodule.mem_bot ℚ).mp (back hx) : x = 0))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _)
      (Submodule.finrank_lt_finrank_of_lt lt))
  | succ n ih =>
    let Q := P ⊓ LinearMap.ker (T ^ (n+1))
    have lt : Q < P := by
      refine lt_of_le_not_ge inf_le_left ?_
      intro back
      exact last (LinearMap.mem_ker.mp (back hx).2)
    let _ : FiniteDimensional ℚ Q := Submodule.finiteDimensional_of_le lt.le
    have stable : ∀ a ∈ Q, T a ∈ Q := by
      intro a ha
      refine ⟨keep a ha.1,LinearMap.mem_ker.mpr ?_⟩
      have e := LinearMap.mem_ker.mp ha.2
      calc
        _ = (T ^ (n+1+1)) a := by rw [pow_succ T (n+1),Module.End.mul_apply]
        _ = T ((T ^ (n+1)) a) := by rw [pow_succ' T (n+1),Module.End.mul_apply]
        _ = 0 := by rw [e,map_zero]
    have done : (T ^ (n+1)) (T x) = 0 := by
      rw [pow_succ T (n+1),Module.End.mul_apply] at stop
      exact stop
    have alive : (T ^ n) (T x) ≠ 0 := by
      rw [pow_succ T n,Module.End.mul_apply] at last
      exact last
    have recBound := ih Q stable (T x) ⟨keep x hx,LinearMap.mem_ker.mpr done⟩ alive done
    exact Nat.succ_le_of_lt (lt_of_le_of_lt recBound (Submodule.finrank_lt_finrank_of_lt lt))

end Termination


section Graph
open GSTClassicalHodgeProjectivePointTransport GSTClassicalHodgeFiniteClosedCorrespondence
variable (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p : ℕ)
local notation "H" => canonicalGenuineFamilyOf inp V
local notation "U" => ClassicalHodgeFiber V H p
local notation "d" => Module.finrank ℚ (ClassicalHodgeFiber V H p)

/-- A late nonzero class and one zero tick close the chart if the tick
count meets the independent upper bound. Native range equality and
Hodge compatibility of the word both follow in the proof. -/
theorem last_tick [FiniteDimensional ℚ (U)] (n : ℕ) (bound : d ≤ n+1)
    (R : RealizedFiniteClosedCorrespondence V H p) (a : codimensionCycles V.X p)
    (last : (R.cohomologyOperator ^ n) ((H).cycleClass p a) ≠ 0)
    (stop : (R.cohomologyOperator ^ (n+1)) ((H).cycleClass p a) = 0) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.word = [(1,R)] ∧ C.seedCycle = a ∧ C.IsKrylovCyclic := by
  let A := LinearMap.range ((H).cycleClass p)
  let _ : FiniteDimensional ℚ A := Submodule.finiteDimensional_of_le (native_le inp V p)
  have cap : n+1 ≤ Module.finrank ℚ A :=
    ticks R.cohomologyOperator n A R.cycleClass_range_stable _ ⟨a,rfl⟩ last stop
  have full : A = U := Submodule.eq_of_le_of_finrank_le (native_le inp V p)
    (bound.trans cap)
  let W : RealizedCorrespondenceWord V H p := [(1,R)]
  have act : (realizedWordPair W).cohomologyOperator = R.cohomologyOperator := by
    change (1 : ℚ) • R.cohomologyOperator + 0 = _
    rw [one_smul,add_zero]
  have keep : ∀ α : ClassicalHodgeFiber V H p,
      (realizedWordPair W).cohomologyOperator α.val ∈ U := by
    intro α
    have hα : α.val ∈ A := by rw [full]; exact α.property
    exact native_le inp V p (realizedWord_range_stable W _ hα)
  let C : RealizedCorrespondenceKrylovCertificate V H p :=
    ⟨W,keep,a,canonical_algebraic_is_hodge inp V p a⟩
  refine ⟨C,rfl,rfl,?_⟩
  have sync (j : ℕ) : ((C.hodgeOperator ^ j) C.seed).val =
      (R.cohomologyOperator ^ j) ((H).cycleClass p a) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ' C.hodgeOperator,Module.End.mul_apply,
        pow_succ' R.cohomologyOperator,Module.End.mul_apply,← ih]
      exact DFunLike.congr_fun act _
  let P := Submodule.span ℚ (Set.range C.hodgeOrbit)
  have stable : ∀ x ∈ P, C.hodgeOperator x ∈ P := by
    have sub : P ≤ P.comap C.hodgeOperator := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (show C.hodgeOrbit (j+1) ∈ P from Submodule.subset_span ⟨j+1,rfl⟩)
    exact fun _ hx => sub hx
  have start : C.seed ∈ P := Submodule.subset_span ⟨0,rfl⟩
  have late : (C.hodgeOperator ^ n) C.seed ≠ 0 := by
    intro dead
    apply last
    rw [← sync,dead]
    rfl
  have done : (C.hodgeOperator ^ (n+1)) C.seed = 0 :=
    Subtype.ext ((sync (n+1)).trans stop)
  have size := ticks C.hodgeOperator n P stable C.seed start late done
  change P = ⊤
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top]
  exact bound.trans size

variable (f : ComplexSchemeEndomorphism V)
local notation "R" => canonicalGraphLetter inp V f p

theorem atom_step (x y : CodimensionPoint V.X p) (next : f.hom x.1 = y.1) :
    (R).cohomologyOperator ((H).cycleClass p (codimensionPointCycle V.X p x)) =
      pointResidueWeight f.hom x.1 • (H).cycleClass p (codimensionPointCycle V.X p y) := by
  have grade : Order.coheight (f.hom x.1) = p := by rw [next]; exact y.property
  have eq : (⟨f.hom x.1,grade⟩ : CodimensionPoint V.X p) = y := Subtype.ext next
  rw [← (R).realizes_on_points x]
  change (H).cycleClass p ((FiniteClosedCorrespondence.graphCorrespondence f).nativePointImage p x) = _
  rw [FiniteClosedCorrespondence.graphCorrespondence_nativePointImage_eq,
    nativePointPushforward_eq f.hom p x grade,eq,map_smul]

theorem atom_exit (x : CodimensionPoint V.X p) (exitGrade : Order.coheight (f.hom x.1) ≠ p) :
    (R).cohomologyOperator ((H).cycleClass p (codimensionPointCycle V.X p x)) = 0 := by
  rw [← (R).realizes_on_points x]
  change (H).cycleClass p ((FiniteClosedCorrespondence.graphCorrespondence f).nativePointImage p x) = _
  rw [FiniteClosedCorrespondence.graphCorrespondence_nativePointImage_eq,
    nativePointPushforward,pointPushforwardPresentation_eq_zero f.hom p x exitGrade]
  simp [realizeFiniteCodimensionPresentation]

/-- One actual graph and one atom suffice in any dimension when its point
path keeps its grade for n edges and then exits. Only the final atom is
tested for nonvanishing. No intermediate independence tests are needed. -/
theorem graph_exit [FiniteDimensional ℚ (U)] (n : ℕ) (bound : d ≤ n+1)
    (x : ℕ → CodimensionPoint V.X p)
    (edge : ∀ i < n, f.hom (x i).1 = (x (i+1)).1)
    (weight : ∀ i < n, pointResidueWeight f.hom (x i).1 ≠ 0)
    (live : (H).cycleClass p (codimensionPointCycle V.X p (x n)) ≠ 0)
    (exitGrade : Order.coheight (f.hom (x n).1) ≠ p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.word = [(1,R)] ∧ C.seedCycle = codimensionPointCycle V.X p (x 0) ∧
      C.IsKrylovCyclic := by
  let v := fun i => (H).cycleClass p (codimensionPointCycle V.X p (x i))
  have track (i : ℕ) (hi : i ≤ n) :
      ∃ s : ℚ, s ≠ 0 ∧ ((R).cohomologyOperator ^ i) (v 0) = s • v i := by
    induction i with
    | zero => exact ⟨1,one_ne_zero,(one_smul ℚ (v 0)).symm⟩
    | succ i ih =>
      obtain ⟨s,hs,eq⟩ := ih (Nat.le_of_succ_le hi)
      refine ⟨s * pointResidueWeight f.hom (x i).1,mul_ne_zero hs (weight i hi),?_⟩
      rw [pow_succ',Module.End.mul_apply,eq,map_smul]
      have tick : (R).cohomologyOperator (v i) =
          pointResidueWeight f.hom (x i).1 • v (i+1) :=
        atom_step inp V p f (x i) (x (i+1)) (edge i hi)
      rw [tick,smul_smul]
  obtain ⟨s,hs,eq⟩ := track n le_rfl
  apply last_tick inp V p n bound (R) (codimensionPointCycle V.X p (x 0))
  · change ((R).cohomologyOperator ^ n) (v 0) ≠ 0
    rw [eq]
    exact smul_ne_zero hs live
  · change ((R).cohomologyOperator ^ (n+1)) (v 0) = 0
    have finalTick : (R).cohomologyOperator (v n) = 0 :=
      atom_exit inp V p f (x n) exitGrade
    rw [pow_succ',Module.End.mul_apply,eq,map_smul,finalTick,smul_zero]

#print axioms ticks
#print axioms last_tick
#print axioms graph_exit
end Graph

section Split
open CategoryTheory GSTClassicalHodgeProjectivePointTransport

/-- If the composite has a geometric left inverse, the middle arrow has
residue degree one along this section. No multiplicity premise. -/
theorem split_weight {X Y Z : Scheme} (a : Y ⟶ X) (f : X ⟶ Z) (r : Z ⟶ Y)
    (back : (a ≫ f) ≫ r = 𝟙 Y) (s : Y) :
    pointResidueWeight f (a s) = 1 := by
  have sur : Function.Surjective (((a ≫ f) ≫ r).residueFieldMap s).hom := by
    rw [back,Scheme.residueFieldMap_id]
    exact fun w => ⟨w,rfl⟩
  rw [Scheme.residueFieldMap_comp,Scheme.residueFieldMap_comp] at sur
  have mid : Function.Surjective (f.residueFieldMap (a s)).hom := by
    intro w
    obtain ⟨v,hv⟩ := sur ((a.residueFieldMap s).hom w)
    refine ⟨(r.residueFieldMap ((a ≫ f) s)).hom v,?_⟩
    apply (a.residueFieldMap s).hom.injective
    exact hv
  have deg : f.residueDegree (a s) = 1 := by
    letI := (f.residueFieldMap (a s)).hom.toAlgebra
    change Module.finrank (Z.residueField (f (a s))) (X.residueField (a s)) = 1
    apply (finrank_eq_one_iff_of_nonzero' (1 : X.residueField (a s)) one_ne_zero).mpr
    intro w
    obtain ⟨c,hc⟩ := mid w
    refine ⟨c,?_⟩
    change (f.residueFieldMap (a s)).hom c * 1 = w
    rw [mul_one,hc]
  unfold pointResidueWeight
  rw [deg,Nat.cast_one]

variable (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p : ℕ)
local notation "H" => canonicalGenuineFamilyOf inp V
local notation "U" => ClassicalHodgeFiber V H p

/-- Build the graph from two sections and a projection. The first section
is read through the projection, the second is reset to lower dimension.
The proof computes the right residue coefficient on the live edge. -/
theorem section_reset [FiniteDimensional ℚ (U)] (bound : Module.finrank ℚ (U) ≤ 2)
    {Y : Scheme} (a b : Y ⟶ V.X) (π ρ : V.X ⟶ Y)
    (first : a ≫ π = 𝟙 Y) (second : b ≫ ρ = 𝟙 Y)
    (baseEq : (π ≫ b) ≫ V.structureMap = V.structureMap)
    (s : Y) (ha : Order.coheight (a s) = p) (hb : Order.coheight (b s) = p)
    (drop : Order.coheight (b (π (b s))) ≠ p)
    (live : (H).cycleClass p (codimensionPointCycle V.X p ⟨b s,hb⟩) ≠ 0) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.word = [(1,canonicalGraphLetter inp V ⟨π ≫ b,baseEq⟩ p)] ∧
      C.seedCycle = codimensionPointCycle V.X p ⟨a s,ha⟩ ∧ C.IsKrylovCyclic := by
  let f : ComplexSchemeEndomorphism V := ⟨π ≫ b,baseEq⟩
  have path : a ≫ f.hom = b := by
    change a ≫ π ≫ b = b
    rw [← Category.assoc,first,Category.id_comp]
  have back : (a ≫ f.hom) ≫ ρ = 𝟙 Y := by rw [path,second]
  let x : ℕ → CodimensionPoint V.X p := fun j =>
    if j = 0 then ⟨a s,ha⟩ else ⟨b s,hb⟩
  refine graph_exit inp V p f 1 bound x ?_ ?_ live drop
  · intro i hi
    have : i = 0 := by omega
    subst i
    change (a ≫ f.hom) s = b s
    rw [path]
  · intro i hi
    have : i = 0 := by omega
    subst i
    change pointResidueWeight f.hom (a s) ≠ 0
    rw [split_weight a f.hom ρ back s]
    exact one_ne_zero

#print axioms split_weight
#print axioms section_reset
end Split
end GSTSConstructionField.QuantaFlux.Return
