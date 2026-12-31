import GSTQuantaFluxEscape

/-! Quanta-Flux at the last S pulse. Only a failed whole-word test calls
for a new action. The two readings are taken on the original chart. -/
noncomputable section
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeCycleOperatorNaturality
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale GSTHodgeProofSpine
open GSTPermanentDivision.S GSTClassicalHodgeAtomicAnnihilator

namespace GSTSConstructionField.QuantaFlux

set_option maxHeartbeats 4000000

theorem past_bound {M : Type*} [AddCommGroup M] [Module ℚ M]
    (U : Submodule ℚ M) [FiniteDimensional ℚ U] (x : ℕ → M) (n : ℕ)
    (hin : past x n ≤ U) (fresh : ∀ i < n, x (i+1) ∉ past x i) :
    n ≤ Module.finrank ℚ U := by
  have mono (i j : ℕ) (h : i ≤ j) : past x i ≤ past x j := by
    apply Submodule.span_mono
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨k,hk.trans h,rfl⟩
  have key (i : ℕ) (hi : i ≤ n) : i ≤ Module.finrank ℚ (past x i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : past x i < past x (i+1) :=
        lt_of_le_not_ge (mono i _ (Nat.le_succ _))
          (fun le => fresh i hi (le (Submodule.subset_span ⟨i+1,le_rfl,rfl⟩)))
      letI : FiniteDimensional ℚ (past x (i+1)) :=
        Submodule.finiteDimensional_of_le ((mono _ _ hi).trans hin)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hi))
        (Submodule.finrank_lt_finrank_of_lt hlt))
  exact (key n le_rfl).trans (Submodule.finrank_mono hin)

theorem last_read {M : Type*} [AddCommGroup M] [Module ℚ M]
    (x : ℕ → M) (n : ℕ) (live : x 0 ≠ 0)
    (fresh : ∀ i < n, x (i+1) ∉ past x i) :
    ∃ d : M →ₗ[ℚ] ℚ, (∀ i < n, d (x i) = 0) ∧ d (x n) ≠ 0 := by
  let B := Submodule.span ℚ {v | ∃ i < n, x i = v}
  have last : x n ∉ B := by
    intro he
    cases n with
    | zero =>
      have le : B ≤ ⊥ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,hi,_⟩
        exact False.elim (Nat.not_lt_zero i hi)
      exact live ((Submodule.mem_bot ℚ).mp (le he))
    | succ k =>
      have le : B ≤ past x k := by
        apply Submodule.span_mono
        rintro _ ⟨i,hi,rfl⟩
        exact ⟨i,Nat.le_of_lt_succ hi,rfl⟩
      exact fresh k (Nat.lt_succ_self _) (le he)
  obtain ⟨d,h,e⟩ := exists_linearFunctional_separating_submodule B _ last
  exact ⟨d,fun i hi => h _ (Submodule.subset_span ⟨i,hi,rfl⟩),e⟩

variable {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)

local notation "E" => RationalSingularCohomology H.analytification (2*p)
local notation "U" => rationalHodgeSubspace (H.hodgeBigrading p)

/-- On native Hodge pulses silent to both readings the word may rescale
each pulse. There is no restriction on the rest of the ambient space
beyond the geometric license. -/
def Quiet (q d : E →ₗ[ℚ] ℚ) (A : Module.End ℚ E) : Prop :=
  ∀ z : codimensionCycles V.X p, H.cycleClass p z ∈ U →
    q (H.cycleClass p z) = 0 → d (H.cycleClass p z) = 0 →
    ∃ c : ℚ, A (H.cycleClass p z) = c • H.cycleClass p z

/-- A stopped run supplies its own native pivot and two readings. -/
def Blocked : Prop :=
  ∃ (α : ClassicalHodgeFiber V H p) (q d : E →ₗ[ℚ] ℚ) (z : codimensionCycles V.X p),
    q α.val ≠ 0 ∧ H.cycleClass p z ∈ U ∧ q (H.cycleClass p z) = 0 ∧
    d (H.cycleClass p z) ≠ 0 ∧
    ∀ A, licensed H p A → Quiet H p q d A → q (A (H.cycleClass p z)) = 0

/-- Run S before requesting any repair. A failed cyclicity test produces
an obstruction applying simultaneously to all quiet geometric words. -/
theorem word_or_blocked [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (a : codimensionCycles V.X p) (ha : H.cycleClass p a ∈ U)
    (live : H.cycleClass p a ≠ 0) :
    (∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.seedCycle = a ∧ C.IsKrylovCyclic) ∨ Blocked H p := by
  classical
  obtain ⟨n,x,C,_,hx,seed,_,fresh,inside,native,stopRun⟩ :=
    grow_original H p a ha (Module.finrank ℚ U + 1)
  by_cases ok : C.IsKrylovCyclic
  · exact Or.inl ⟨C,seed,ok⟩
  right
  let R := Submodule.span ℚ (Set.range C.hodgeOrbit)
  let P := Submodule.span ℚ (Set.range (fun j => (C.hodgeOrbit j).val))
  have pin : P ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (C.hodgeOrbit j).property
  have pastP : past x n ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact inside i hi
  have sub : P ≤ R.map (U).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨C.hodgeOrbit j,Submodule.subset_span ⟨j,rfl⟩,rfl⟩
  have miss : ∃ α : ClassicalHodgeFiber V H p, α.val ∉ P := by
    by_contra h
    apply ok
    apply top_unique
    intro α _
    have he : α.val ∈ P := Classical.byContradiction fun hα => h ⟨α,hα⟩
    obtain ⟨y,hy,eq⟩ := sub he
    have e : y = α := Subtype.ext eq
    exact e ▸ hy
  obtain ⟨α,out⟩ := miss
  obtain ⟨q,blind,see⟩ := exists_linearFunctional_separating_submodule P α.val out
  have bound := past_bound U x n (pastP.trans pin) fresh
  have stopped := stopRun.resolve_left (Nat.ne_of_lt (Nat.lt_succ_of_le bound))
  obtain ⟨d,kill,read⟩ := last_read x n (by rw [hx]; exact live) fresh
  obtain ⟨z,ez⟩ := native n le_rfl
  refine ⟨α,q,d,z,see,?_⟩
  rw [ez]
  refine ⟨pin (inside n le_rfl),blind _ (inside n le_rfl),read,?_⟩
  intro A hA quiet
  apply blind
  apply pastP
  apply stopped A hA
  intro i hi
  obtain ⟨w,ew⟩ := native i hi.le
  have t := quiet w
  rw [ew] at t
  obtain ⟨c,ec⟩ := t (pin (inside i hi.le)) (blind _ (inside i hi.le)) (kill i hi)
  refine ⟨0,?_⟩
  rw [zero_smul,sub_zero,ec]
  exact (past x i).smul_mem c (Submodule.subset_span ⟨i,le_rfl,rfl⟩)

/-- The only requested output is a nonzero reading of one actual
word on one native pivot. No matching target column is requested. -/
def FinalPush : Prop :=
  ∀ (α : ClassicalHodgeFiber V H p) (q d : E →ₗ[ℚ] ℚ) (z : codimensionCycles V.X p),
    q α.val ≠ 0 → H.cycleClass p z ∈ U → q (H.cycleClass p z) = 0 →
    d (H.cycleClass p z) ≠ 0 →
    ∃ A, licensed H p A ∧ Quiet H p q d A ∧ q (A (H.cycleClass p z)) ≠ 0

/-- The empty fiber uses the empty word. Else only one live native
pulse is needed to start S. -/
def Start : Prop :=
  (∀ α : ClassicalHodgeFiber V H p, α = 0) ∨
  ∃ a : codimensionCycles V.X p, H.cycleClass p a ∈ U ∧ H.cycleClass p a ≠ 0

theorem close_weight [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (start : Start H p) (push : FinalPush H p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  rcases start with empty | ⟨a,ha,live⟩
  · let C : RealizedCorrespondenceKrylovCertificate V H p :=
      ⟨[],fun _ => Submodule.zero_mem _,0,by rw [map_zero]; exact Submodule.zero_mem _⟩
    refine ⟨C,top_unique ?_⟩
    intro α _
    rw [empty α]
    exact Submodule.zero_mem _
  rcases word_or_blocked H p a ha live with ⟨C,_,h⟩ | ⟨α,q,d,z,see,hz,miss,read,block⟩
  · exact ⟨C,h⟩
  obtain ⟨A,hA,quiet,hit⟩ := push α q d z see hz miss read
  exact False.elim (hit (block A hA quiet))

theorem close_family (data : HodgeDataFamily)
    (fin : ∀ V p, FiniteDimensional ℚ (ClassicalHodgeFiber V (data V) p))
    (start : ∀ V p, Start (data V) p)
    (push : ∀ V p, FinalPush (data V) p) : GSTHypothesis data := by
  apply (totality data).mpr
  intro X r
  letI := fin X r
  obtain ⟨C,h⟩ := close_weight (data X) r (start X r) (push X r)
  refine ⟨C,fun x b => all_addresses C x ?_ b⟩
  unfold RealizedCorrespondenceKrylovCertificate.IsKrylovCyclic at h
  rw [h]
  exact Submodule.mem_top

open GSTNativeCodimensionCyclePresentation GSTClassicalHodgeAtomicSpan

/-- A licensed action that hits on any q-silent native Hodge pulse also
hits on the pivot isolated by d. Subtract the pivot inside native cycles
so that the remainder is silent to both readings. -/
theorem transfer_hit (q d : E →ₗ[ℚ] ℚ) (A : Module.End ℚ E)
    (quiet : Quiet H p q d A) (z w : codimensionCycles V.X p)
    (hz : H.cycleClass p z ∈ U) (qz : q (H.cycleClass p z) = 0)
    (dz : d (H.cycleClass p z) ≠ 0)
    (hw : H.cycleClass p w ∈ U) (qw : q (H.cycleClass p w) = 0)
    (hit : q (A (H.cycleClass p w)) ≠ 0) :
    q (A (H.cycleClass p z)) ≠ 0 := by
  intro dead
  have t := quiet (d (H.cycleClass p z) • w - d (H.cycleClass p w) • z)
  rw [map_sub,map_smul,map_smul] at t
  obtain ⟨c,ec⟩ := t ((U).sub_mem ((U).smul_mem _ hw) ((U).smul_mem _ hz))
    (by simp only [map_sub,map_smul,qw,qz,smul_zero,sub_zero])
    (by rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
  have e := congrArg (fun v => q v) ec
  simp only [map_sub,map_smul,dead,qw,qz,smul_zero,sub_zero,smul_eq_mul,mul_zero] at e
  exact mul_ne_zero dz hit e

def atomRead (x : CodimensionPoint V.X p) : E :=
  H.cycleClass p (codimensionPointCycle V.X p x)

/-- Extraction uses the native support theorem only for the supplied
cycle. No coverage of the Hodge fiber is used. -/
theorem read_atom (f : E →ₗ[ℚ] ℚ) (z : codimensionCycles V.X p)
    (h : f (H.cycleClass p z) ≠ 0) :
    ∃ x : CodimensionPoint V.X p, f (atomRead H p x) ≠ 0 := by
  classical
  by_contra hn
  have sub : pointCycleClassSpan p (H.cycleClass p) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change f (atomRead H p x) = 0
    exact Classical.byContradiction fun he => hn ⟨x,he⟩
  rw [← smoothProjective_cycleClass_range_eq_atomic_span V H p] at sub
  exact h (sub (show H.cycleClass p z ∈ LinearMap.range (H.cycleClass p) from ⟨z,rfl⟩))

/-- Measure the same geometric word on two actual point cycles. Neither
atom is prescribed by the stopped run. -/
def PairSignal (q : E →ₗ[ℚ] ℚ) (A : Module.End ℚ E) : Prop :=
  ∃ x y : CodimensionPoint V.X p,
    q (atomRead H p x) * q (A (atomRead H p y)) ≠
    q (atomRead H p y) * q (A (atomRead H p x))

/-- The first atom comes from the native image of z. Extract the second
from the old z with the first reading cancelled. -/
theorem pair_of_hit (q : E →ₗ[ℚ] ℚ) (A : Module.End ℚ E)
    (lic : licensed H p A) (z : codimensionCycles V.X p)
    (qz : q (H.cycleClass p z) = 0) (hit : q (A (H.cycleClass p z)) ≠ 0) :
    PairSignal H p q A := by
  obtain ⟨⟨W,e⟩,_⟩ := lic
  have im := (realizedWordPair W).cycleClass_cycleOperator z
  rw [e] at im
  obtain ⟨x,hx⟩ := read_atom H p q ((realizedWordPair W).cycleOperator z)
    (by rw [im]; exact hit)
  let f : E →ₗ[ℚ] ℚ := q (atomRead H p x) • (q.comp A) - q (A (atomRead H p x)) • q
  have hf : f (H.cycleClass p z) ≠ 0 := by
    simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      qz,smul_zero,sub_zero,smul_eq_mul,mul_zero]
    exact mul_ne_zero hx hit
  obtain ⟨y,hy⟩ := read_atom H p f z hf
  simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    smul_eq_mul] at hy
  refine ⟨x,y,?_⟩
  rw [mul_comm (q (atomRead H p y))]
  exact sub_ne_zero.mp hy

/-- A two-atom signal returns to the actual S pivot. Purity is required
only for the two observed atoms. -/
theorem hit_of_pair (q d : E →ₗ[ℚ] ℚ) (A : Module.End ℚ E)
    (quiet : Quiet H p q d A) (z : codimensionCycles V.X p)
    (hz : H.cycleClass p z ∈ U) (qz : q (H.cycleClass p z) = 0)
    (dz : d (H.cycleClass p z) ≠ 0)
    (x y : CodimensionPoint V.X p) (hx : atomRead H p x ∈ U) (hy : atomRead H p y ∈ U)
    (signal : q (atomRead H p x) * q (A (atomRead H p y)) ≠
      q (atomRead H p y) * q (A (atomRead H p x))) :
    q (A (H.cycleClass p z)) ≠ 0 := by
  apply transfer_hit H p q d A quiet z
    (q (atomRead H p x) • codimensionPointCycle V.X p y -
      q (atomRead H p y) • codimensionPointCycle V.X p x) hz qz dz
  · rw [map_sub,map_smul,map_smul]
    exact (U).sub_mem ((U).smul_mem _ hy) ((U).smul_mem _ hx)
  · simp only [atomRead,map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (mul_comm _ _)
  · simp only [atomRead,map_sub,map_smul,smul_eq_mul]
    exact sub_ne_zero.mpr signal

/-- On charts with pure atom classes, Quanta-Flux can work wholly with
pairs of native atoms and the same licensed word. -/
theorem hit_iff_pair (q d : E →ₗ[ℚ] ℚ) (A : Module.End ℚ E)
    (lic : licensed H p A) (quiet : Quiet H p q d A)
    (z : codimensionCycles V.X p)
    (hz : H.cycleClass p z ∈ U) (qz : q (H.cycleClass p z) = 0)
    (dz : d (H.cycleClass p z) ≠ 0)
    (pureAtoms : ∀ x, atomRead H p x ∈ U) :
    q (A (H.cycleClass p z)) ≠ 0 ↔ PairSignal H p q A := by
  refine ⟨pair_of_hit H p q A lic z qz,?_⟩
  rintro ⟨x,y,h⟩
  exact hit_of_pair H p q d A quiet z hz qz dz x y (pureAtoms x) (pureAtoms y) h

#print axioms transfer_hit
#print axioms pair_of_hit
#print axioms hit_of_pair
#print axioms hit_iff_pair

#print axioms past_bound
#print axioms last_read
#print axioms word_or_blocked
#print axioms close_weight
#print axioms close_family
end GSTSConstructionField.QuantaFlux
end
