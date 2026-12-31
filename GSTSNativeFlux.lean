import GSTSPhysicalFlux
import GSTNativeActualPulseRange
import GSTGeometricRealizationStage2G

/-! Quanta-Flux on the original variety. The two tests are subspaces of
the independently specified class space. The three physical readings
act on one atom, the other atom, or their reduced union. The union is
itself the grade cycle of one homogeneous Jacobian pulse. -/
noncomputable section
namespace GSTSConstructionField.QuantaFlux.Native
open AlgebraicGeometry CategoryTheory GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation GSTCompactNativeCyclePresentation
open GSTNativeActualPulseRange GSTNativeZeroGradePulse GSTNativeGlobalPencilEncoder
open GSTNativeScreenedPencilEncoder GSTNativeGlobalPerturbBank
open GSTNativePulseCycleAssembly GSTNativeComplexGlobalEncoder
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq Classical.propDecidable
set_option maxHeartbeats 4000000

variable (V : SmoothProjectiveComplexScheme)
local instance : IsClosedImmersion V.projective.immersion := V.projective.closedImmersion
local instance : V.X.IsSeparated := by
  constructor
  rw [← CategoryTheory.Limits.terminal.comp_from V.projective.immersion]
  infer_instance
local instance : CompactSpace V.X := smoothProjectiveCompactSpace V

/-- The reduced cycle on any finite same-grade subset is one whole
pulse, including the empty subset and disconnected grade zero. -/
theorem reduced_bank (p : ℕ) (S : Finset V.X)
    (hg : ∀ x ∈ S, Order.coheight x = p) :
    (⟨bankCycle S (fun _ => 1), bankCycle_codimension S p hg _⟩ :
      codimensionCycles V.X p) ∈ pulseSet V p := by
  rcases Nat.eq_zero_or_pos p with h|h
  · subst p
    obtain ⟨a,ha,N,F,hF,hw⟩ := actual_zero_grade_mask V.projective.immersion
      V.structureMap (fun x => x ∈ S)
    refine ⟨a,ha,N,F,hF,S,?_,?_,bankCycle_codimension S 0 hg _⟩
    · intro y hy
      have h0 : Order.coheight y = 0 := by simpa using hy
      rw [hw y h0, bankCycle_apply]
      by_cases he : y ∈ S <;> simp [he]
    · ext y
      unfold pulseCycle
      rw [bankCycle_apply,bankCycle_apply]
      by_cases he : y ∈ S
      · rw [if_pos he,if_pos he,hw y (by simpa using hg y he)]
        simp [he]
      · rw [if_neg he, if_neg he]
  · obtain ⟨c,t,P,θ,_,ht,_,_,measured,_⟩ := actual_original_X_bank_encoder V S p h hg
    obtain ⟨_,reads⟩ := measured t (Set.mem_insert _ _)
    have base := baseline_cycle S c t P θ ht
    rw [base] at reads
    refine ⟨P.ell,P.hell,P.N,
      pencilPolynomial P.F P.G
        (perturb (fun i : P.generators => i.val) P.degrees P.N θ) t,
      pencilPolynomial_hom P.homogeneousF P.homogeneousG
        (perturb_homogeneous _ _ _ P.homogeneous P.large θ) t,
      S,reads,base.symm,bankCycle_codimension S p hg _⟩

variable (p : ℕ)




theorem empty_pulse : (0 : (codimensionCycles V.X p)) ∈ pulseSet V p := by
  have h := reduced_bank V p ∅ (by simp)
  have e : (⟨bankCycle (∅ : Finset V.X) (fun _ => 1),
      bankCycle_codimension ∅ p (by simp) _⟩ : (codimensionCycles V.X p)) = 0 := by
    apply Subtype.ext
    change bankCycle (∅ : Finset V.X) (fun _ => 1) = 0
    simp [bankCycle]
  rwa [e] at h

theorem pair_pulse (x y : (CodimensionPoint V.X p)) (hne : x ≠ y) :
    codimensionPointCycle V.X p x + codimensionPointCycle V.X p y ∈ pulseSet V p := by
  have hv : x.val ≠ y.val := fun e => hne (Subtype.ext e)
  have hg : ∀ z ∈ ({x.val,y.val} : Finset V.X), Order.coheight z = p := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact x.property
    · exact y.property
  have h := reduced_bank V p _ hg
  have e : (⟨bankCycle {x.val,y.val} (fun _ => 1),
      bankCycle_codimension _ p hg _⟩ : (codimensionCycles V.X p)) = codimensionPointCycle V.X p x + codimensionPointCycle V.X p y := by
    apply Subtype.ext
    change bankCycle {x.val,y.val} (fun _ => 1) =
      Function.locallyFinsuppWithin.single x.val (1 : ℚ) +
      Function.locallyFinsuppWithin.single y.val (1 : ℚ)
    simp [bankCycle,hv]
  rwa [e] at h

variable {M : Type*} [AddCommGroup M] [Module ℚ M] (cl : (codimensionCycles V.X p) →ₗ[ℚ] M)

theorem atoms_cover (P : Submodule ℚ M) (h : ∀ x : (CodimensionPoint V.X p), cl (codimensionPointCycle V.X p x) ∈ P) :
    LinearMap.range cl ≤ P := by
  rintro _ ⟨z,rfl⟩
  rw [← packet_roundtrip V p z, linearMap_realizeFiniteCodimensionPresentation]
  unfold Finsupp.sum
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (h x)

def exactRead (P : Submodule ℚ M) (z : (codimensionCycles V.X p)) : Prop :=
  cl z ∈ P ↔ LinearMap.range cl ≤ P

private theorem atom_for (P : Submodule ℚ M) (x₀ : (CodimensionPoint V.X p)) :
    ∃ x : (CodimensionPoint V.X p), exactRead V p cl P (codimensionPointCycle V.X p x) := by
  by_cases h : ∀ x : (CodimensionPoint V.X p), cl (codimensionPointCycle V.X p x) ∈ P
  · exact ⟨x₀,fun _ => atoms_cover V p cl P h,fun _ => h x₀⟩
  obtain ⟨x,hx⟩ := not_forall.mp h
  exact ⟨x,fun hx' => False.elim (hx hx'),fun le => le ⟨_,rfl⟩⟩
/-- The construction needs at most two distinct genuine points. -/
def ReducedPair (z : codimensionCycles V.X p) : Prop :=
  z = 0 ∨ ∃ x : CodimensionPoint V.X p, z = codimensionPointCycle V.X p x ∨
    ∃ y : CodimensionPoint V.X p, x ≠ y ∧
      z = codimensionPointCycle V.X p x + codimensionPointCycle V.X p y

/-- Each branch is authenticated before the physical decision. If one atom
fails each cross-test, the union succeeds because the other summand is
silent for that test. -/
theorem three_branches (P Q : Submodule ℚ M) :
    ∃ z : Pulse → (codimensionCycles V.X p), (∀ s, z s ∈ pulseSet V p ∧ ReducedPair V p (z s)) ∧
      ∃ s, exactRead V p cl P (z s) ∧ exactRead V p cl Q (z s) := by
  by_cases e : Nonempty (CodimensionPoint V.X p)
  · obtain ⟨x,hx⟩ := atom_for V p cl P e.some
    obtain ⟨y,hy⟩ := atom_for V p cl Q e.some
    by_cases he : x = y
    · subst y
      exact ⟨fun _ => codimensionPointCycle V.X p x,fun _ => ⟨genuine_atom_mem V p x,Or.inr ⟨x,Or.inl rfl⟩⟩,.idle,hx,hy⟩
    let z : Pulse → (codimensionCycles V.X p) := fun
      | .minus => codimensionPointCycle V.X p x
      | .idle => codimensionPointCycle V.X p x + codimensionPointCycle V.X p y
      | .plus => codimensionPointCycle V.X p y
    refine ⟨z,?_,?_⟩
    · intro s
      cases s
      · exact ⟨genuine_atom_mem V p x,Or.inr ⟨x,Or.inl rfl⟩⟩
      · exact ⟨pair_pulse V p x y he,Or.inr ⟨x,Or.inr ⟨y,he,rfl⟩⟩⟩
      · exact ⟨genuine_atom_mem V p y,Or.inr ⟨y,Or.inl rfl⟩⟩
    by_cases qx : cl (codimensionPointCycle V.X p x) ∈ Q
    · by_cases py : cl (codimensionPointCycle V.X p y) ∈ P
      · refine ⟨.idle,⟨?_, fun le => le ⟨_,rfl⟩⟩,⟨?_,fun le => le ⟨_,rfl⟩⟩⟩
        · intro h
          apply hx.mp
          change cl (codimensionPointCycle V.X p x + codimensionPointCycle V.X p y) ∈ P at h
          rw [map_add cl] at h
          simpa using P.sub_mem h py
        · intro h
          apply hy.mp
          change cl (codimensionPointCycle V.X p x + codimensionPointCycle V.X p y) ∈ Q at h
          rw [map_add cl] at h
          simpa only [add_sub_cancel_left] using Q.sub_mem h qx
      · exact ⟨.plus,⟨fun h => False.elim (py h),fun le => le ⟨_,rfl⟩⟩,hy⟩
    · exact ⟨.minus,hx,fun h => False.elim (qx h),fun le => le ⟨_,rfl⟩⟩
  · have all (W : Submodule ℚ M) : LinearMap.range cl ≤ W :=
      atoms_cover V p cl W fun x => False.elim (e ⟨x⟩)
    exact ⟨fun _ => 0,fun _ => ⟨empty_pulse V p,Or.inl rfl⟩,.idle,
      ⟨fun _ => all P,fun le => le ⟨_,rfl⟩⟩,⟨fun _ => all Q,fun le => le ⟨_,rfl⟩⟩⟩

def branches (P Q : Submodule ℚ M) : Pulse → (codimensionCycles V.X p) :=
  (three_branches V p cl P Q).choose

theorem whole (P Q : Submodule ℚ M) (s : Pulse) :
    branches V p cl P Q s ∈ pulseSet V p :=
  ((three_branches V p cl P Q).choose_spec.1 s).1

theorem two_points (P Q : Submodule ℚ M) (s : Pulse) :
    ReducedPair V p (branches V p cl P Q s) :=
  ((three_branches V p cl P Q).choose_spec.1 s).2

/-- A failed read is compared only with the other branches on this
same physical step. The test never quantifies over all cycles. -/
def localRead (P : Submodule ℚ M) (z : Pulse → codimensionCycles V.X p)
    (s : Pulse) : Prop :=
  cl (z s) ∈ P → ∀ t, cl (z t) ∈ P

theorem local_iff (P : Submodule ℚ M) (z : Pulse → codimensionCycles V.X p)
    (existsGood : ∃ s, exactRead V p cl P (z s)) (s : Pulse) :
    localRead V p cl P z s ↔ exactRead V p cl P (z s) := by
  obtain ⟨t,ht⟩ := existsGood
  constructor
  · intro h
    exact ⟨fun hs => ht.mp (h hs t), fun le => le ⟨_,rfl⟩⟩
  · intro h hs u
    exact h.mp hs ⟨_,rfl⟩

/-- Keep a successful reading. On failure inspect the other two
physical lifts before changing the exponent. -/
def switchAt (n k : ℕ) (fits : Pulse → Prop) : Pulse :=
  if fits (signal k n) then signal k n
  else if fits (signal (k+3^n) n) then signal (k+3^n) n
  else signal (k+3^n+3^n) n

theorem switch_success (n k : ℕ) (fits : Pulse → Prop) (h : ∃ s, fits s) :
    fits (switchAt n k fits) := by
  obtain ⟨s,hs⟩ := h
  have hit := choice_at k n s
  simp only [← signal_eq] at hit
  unfold switchAt
  split
  · assumption
  · rename_i a
    split
    · assumption
    · rename_i b
      rcases hit with e|e|e
      · exact False.elim (a (by rw [e]; exact hs))
      · exact False.elim (b (by rw [e]; exact hs))
      · rw [e]
        exact hs

/-- Every pair of evolving subspaces on the original chart is handled by
one coherent field. A branch falls in a tested subspace exactly when all
native classes do. No dimension or source-completeness premise. -/
theorem native_field (A B : ℕ → ℕ → Submodule ℚ M) :
    ∃ x : Layer,
      ∀ n, let k := x.k n
           let z := branches V p cl (A n k) (B n k)
           let ok := fun s => exactRead V p cl (A n k) (z s) ∧
                              exactRead V p cl (B n k) (z s)
           (x.k (n+1) = k ↔ ok (signal k n)) ∧
           ∀ m > n, ok (signal (x.k m) n) := by
  classical
  have h (n k : ℕ) := three_branches V p cl (A n k) (B n k)
  let z := fun n k => (h n k).choose
  let ok := fun n k s => exactRead V p cl (A n k) (z n k s) ∧
                         exactRead V p cl (B n k) (z n k s)
  have avail (n k : ℕ) : ∃ s, ok n k s := (h n k).choose_spec.2
  let fits := fun n k s => localRead V p cl (A n k) (z n k) s ∧
                           localRead V p cl (B n k) (z n k) s
  have test (n k : ℕ) (s : Pulse) : fits n k s ↔ ok n k s := by
    obtain ⟨u,hu,hv⟩ := avail n k
    exact and_congr (local_iff V p cl (A n k) (z n k) ⟨u,hu⟩ s)
      (local_iff V p cl (B n k) (z n k) ⟨u,hv⟩ s)
  let R := fun n k => switchAt n k (fits n k)
  have success (n k : ℕ) : ok n k (R n k) := by
    obtain ⟨s,hs⟩ := avail n k
    exact (test n k _).mp (switch_success n k (fits n k) ⟨s,(test n k s).mpr hs⟩)
  refine ⟨response R,?_⟩
  intro n
  let k := (response R).k n
  refine ⟨(last_resort R n).trans ?_,?_⟩
  · change signal k n = R n k ↔ ok n k (signal k n)
    constructor
    · intro he
      rw [he]
      exact success n k
    · intro good
      unfold R switchAt
      rw [if_pos ((test n k _).mpr good)]
  · intro m hm
    rw [follows_response R n m hm]
    exact success n k

#print axioms reduced_bank
#print axioms three_branches
#print axioms native_field


/-- The retained exponent recovers the entire reserve at the preceding
height. Each new class comes from the selected genuine branch there. -/
def reserve (B : ℕ → ℕ → Submodule ℚ M) : ℕ → ℕ → Submodule ℚ M
  | 0, _ => ⊥
  | n+1, k =>
    let j := k % 3^n
    let W := reserve B n j
    W ⊔ Submodule.span ℚ {cl (branches V p cl W (B n j) (signal k n))}

/-- The selected cycle at each height. -/
def birth (B : ℕ → ℕ → Submodule ℚ M) (x : Layer) (n : ℕ) : (codimensionCycles V.X p) :=
  branches V p cl (reserve V p cl B n (x.k n)) (B n (x.k n))
    (signal (x.k (n+1)) n)

def past (B : ℕ → ℕ → Submodule ℚ M) (x : Layer) (n : ℕ) :=
  reserve V p cl B n (x.k n)

theorem past_succ (B : ℕ → ℕ → Submodule ℚ M) (x : Layer) (n : ℕ) :
    past V p cl B x (n+1) = past V p cl B x n ⊔
      Submodule.span ℚ {cl (birth V p cl B x n)} := by
  unfold past birth
  rw [reserve, x.keep n (n+1) (Nat.le_succ _)]

theorem past_native (B : ℕ → ℕ → Submodule ℚ M) (x : Layer) (n : ℕ) :
    past V p cl B x n ≤ LinearMap.range cl := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [past_succ]
    refine sup_le ih (Submodule.span_le.mpr ?_)
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact ⟨_,rfl⟩

/-- One run on the original variety at all heights. Its first stall
certifies equality with the complete native image, even in infinite
dimension. A second adaptive test is paid on the very same cycle. -/
theorem run (B : ℕ → ℕ → Submodule ℚ M) :
    ∃ x : Layer, ∀ n,
      birth V p cl B x n ∈ pulseSet V p ∧
      (cl (birth V p cl B x n) ∈ past V p cl B x n ↔
        past V p cl B x n = LinearMap.range cl) ∧
      exactRead V p cl (B n (x.k n)) (birth V p cl B x n) := by
  obtain ⟨x,hx⟩ := native_field V p cl (reserve V p cl B) B
  refine ⟨x,fun n => ?_⟩
  obtain ⟨h₁,h₂⟩ := (hx n).2 (n+1) (Nat.lt_succ_self _)
  refine ⟨whole V p cl _ _ _,?_,h₂⟩
  exact ⟨fun h => le_antisymm (past_native V p cl B x n) (h₁.mp h),
    fun h => h₁.mpr (le_of_eq h.symm)⟩

/-- The stopping bound uses only the dimension of the image. -/
theorem saturate [FiniteDimensional ℚ (LinearMap.range cl)]
    (B : ℕ → ℕ → Submodule ℚ M) :
    ∃ x : Layer,
      (∀ n, birth V p cl B x n ∈ pulseSet V p ∧
        exactRead V p cl (B n (x.k n)) (birth V p cl B x n)) ∧
      ∀ n ≥ Module.finrank ℚ (LinearMap.range cl),
        past V p cl B x n = LinearMap.range cl := by
  obtain ⟨x,hx⟩ := run V p cl B
  refine ⟨x,fun n => ⟨(hx n).1,(hx n).2.2⟩,?_⟩
  let W := past V p cl B x
  have sub (n : ℕ) : W n ≤ LinearMap.range cl := past_native V p cl B x n
  have rank (n : ℕ) : W n ≠ LinearMap.range cl → n ≤ Module.finrank ℚ (W n) := by
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro h
      have eq : W (n+1) = W n ⊔ Submodule.span ℚ {cl (birth V p cl B x n)} :=
        past_succ V p cl B x n
      have mono : W n ≤ W (n+1) := by
        rw [eq]
        exact le_sup_left
      have old : W n ≠ LinearMap.range cl :=
        fun e => h (le_antisymm (sub _) (le_trans (le_of_eq e.symm) mono))
      have inc : W n < W (n+1) := by
        refine lt_of_le_not_ge mono fun back => old ((hx n).2.1.mp (back ?_))
        rw [eq]
        exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      letI : FiniteDimensional ℚ (W (n+1)) :=
        Submodule.finiteDimensional_of_le (sub _)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih old)
        (Submodule.finrank_lt_finrank_of_lt inc))
  intro n hn
  by_contra miss
  exact miss (Submodule.eq_of_le_of_finrank_le (sub n) (hn.trans (rank n miss)))

#print axioms run
#print axioms saturate

theorem birth_two_points (B : ℕ → ℕ → Submodule ℚ M) (x : Layer) (n : ℕ) :
    ReducedPair V p (birth V p cl B x n) :=
  two_points V p cl _ _ _

#print axioms birth_two_points

/-- Actual class test on X. The independent detector can change after
each prefix. Silence for this selected pulse proves silence on every
native cycle, even if the detector sees a nonzero Hodge class. -/
theorem class_run (H : HodgeBigradedBettiData V)
    (q : ℕ → ℕ → GSTGeometricRealizationStage2F.RationalSingularCohomology
      H.analytification (2*p) →ₗ[ℚ] ℚ) :
    let L := H.cycleClass p
    let B := fun n k => LinearMap.ker (q n k)
    ∃ x : Layer, ∀ n,
      let z := birth V p L B x n
      z ∈ pulseSet V p ∧
      (L z ∈ past V p L B x n ↔ past V p L B x n = LinearMap.range L) ∧
      (q n (x.k n) (L z) = 0 ↔ ∀ w : (codimensionCycles V.X p), q n (x.k n) (L w) = 0) := by
  intro L B
  obtain ⟨x,h⟩ := run V p L B
  refine ⟨x,fun n => ⟨(h n).1,(h n).2.1,?_⟩⟩
  constructor
  · intro hz w
    exact (h n).2.2.mp hz ⟨w,rfl⟩
  · intro hzero
    exact hzero _

#print axioms class_run
end GSTSConstructionField.QuantaFlux.Native
