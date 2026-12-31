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
      exact live (Submodule.mem_bot.mp (le he))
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

#print axioms past_bound
#print axioms last_read
#print axioms word_or_blocked
#print axioms close_weight
#print axioms close_family
end GSTSConstructionField.QuantaFlux
end
