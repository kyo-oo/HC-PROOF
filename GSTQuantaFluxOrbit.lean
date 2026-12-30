import GSTQuantaFlux
import GSTSPhysicalWord
import GSTClassicalHodgeAtomicAnnihilator

/-! One fixed tape for all actual words on all original charts.
The tape depends on no target, seed, dimension, chart or correspondence.
Each window of the tower is read independently using the declared slots. -/
noncomputable section
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeCycleOperatorNaturality
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale GSTHodgeProofSpine

namespace GSTSConstructionField.QuantaFlux
open Wave

abbrev Score := List (ℕ × ℚ)
def score (n : ℕ) : Score :=
  (Encodable.decode (Nat.unpair n).1 : Option Score).getD []

theorem late (l : Score) (b : ℕ) : ∃ n ≥ b, score n = l := by
  refine ⟨Nat.pair (Encodable.encode l) b,Nat.right_le_pair _ _,?_⟩
  simp [score,Encodable.encodek]

def power (q : ℚ) : ℕ → Term ℚ Unit
  | 0 => .seed q
  | n+1 => .act () (power q n)

def script : Score → Term ℚ Unit
  | [] => .seed 0
  | (n,q)::l => .add (power q n) (script l)

def lines (n : ℕ) := code (script (score n)) false true
def signs (n i : ℕ) := if h : i < (lines n).length then (lines n)[i].2 else Pulse.idle
def block (n : ℕ) :=
  Nat.pair (exponent (signs n) (lines n).length) (Nat.pair n (lines n).length)
def start (n : ℕ) := block n * block n
def stop (n : ℕ) := start n + (lines n).length

theorem width (n : ℕ) : (lines n).length ≤ block n :=
  (Nat.right_le_pair n _).trans (Nat.right_le_pair _ _)

theorem disjoint {n k : ℕ} (h : n ≠ k) :
    stop n ≤ start k ∨ stop k ≤ start n := by
  have id (i : ℕ) : (Nat.unpair (Nat.unpair (block i)).2).1 = i := by simp [block]
  have ne : block n ≠ block k := fun e => h (by rw [← id n,e,id k])
  have step (i j : ℕ) (lt : block i < block j) : stop i ≤ start j := by
    have le := Nat.mul_le_mul (show block i + 1 ≤ block j from lt) (show block i + 1 ≤ block j from lt)
    unfold stop start
    have w := width i
    nlinarith
  exact (lt_or_gt_of_ne ne).imp (step n k) (step k n)

theorem pulse_at (n m : ℕ) (hm : stop n ≤ m) (i : ℕ) (hi : i < (lines n).length) :
    row (S m) (start n+i) = (lines n)[i].2 := by
  unfold stop at hm
  rw [S,(tower flux m).2 _ (by omega)]
  have label : (Nat.unpair (block n)).1 = exponent (signs n) (lines n).length := by
    simp [block]
  have small : i ≤ block n + block n := by have h := width n; omega
  simp only [flux,start,Nat.sqrt_add_eq _ small,label,Nat.add_sub_cancel_left]
  exact ((tower (signs n) (lines n).length).2 i hi).trans (dif_pos hi)

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
  (C : RealizedCorrespondenceKrylovCertificate V H p)

def raw (q : ℚ) := q • C.seedCycle
def fold (_ : Unit) := (realizedWordPair C.word).cycleOperator.toAddMonoidHom

def sample (n m : ℕ) :=
  (drive (raw C) (fold C) ((lines n).map Prod.fst)
    (fun i => row (S m) (start n+i)) (0,0)).2

def mix {A : Type*} [AddCommGroup A] [Module ℚ A] (z : ℕ → A) (l : Score) : A :=
  (l.map fun e => e.2 • z e.1).sum

theorem power_value (q : ℚ) (n : ℕ) :
    value (raw C) (fold C) (power q n) = q • C.nativeOrbit n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power,value,ih]
    exact map_smul (realizedWordPair C.word).cycleOperator q (C.nativeOrbit n)

theorem script_value (l : Score) :
    value (raw C) (fold C) (script l) = mix C.nativeOrbit l := by
  induction l with
  | nil => simp [script,value,raw,mix]
  | cons e l ih =>
    obtain ⟨n,q⟩ := e
    rw [script,value,power_value,ih]
    simp [mix]

theorem sample_exact (n m : ℕ) (hm : stop n ≤ m) :
    sample C n m = mix C.nativeOrbit (score n) := by
  unfold sample
  rw [replay (raw C) (fold C) (lines n) _ (pulse_at n m hm)]
  unfold lines
  rw [Wave.translate,script_value]
  simp [move,pol]

theorem sample_class (n m : ℕ) (hm : stop n ≤ m) :
    H.cycleClass p (sample C n m) = (mix C.hodgeOrbit (score n)).1 := by
  rw [sample_exact C n m hm]
  generalize score n = l
  induction l with
  | nil => simp [mix]
  | cons e l ih =>
    simp only [mix,List.map_cons,List.sum_cons] at ih ⊢
    rw [map_add,map_smul,C.nativeOrbit_cycleClass,ih]
    rfl

theorem sample_closed {K : Type*} [AddCommGroup K] [Module ℚ K]
    (B : codimensionCycles V.X p →ₗ[ℚ] K) (hc : ∀ i, B (C.nativeOrbit i) = 0)
    (n m : ℕ) (hm : stop n ≤ m) : B (sample C n m) = 0 := by
  rw [sample_exact C n m hm]
  simp [mix,map_list_sum,List.map_map,Function.comp_def,hc]

theorem mix_span {A : Type*} [AddCommGroup A] [Module ℚ A] (z : ℕ → A)
    (x : A) (hx : x ∈ Submodule.span ℚ (Set.range z)) :
    ∃ l : Score, mix z l = x := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact ⟨[(i,1)],by simp [mix]⟩
  | zero => exact ⟨[],by simp [mix]⟩
  | add x y _ _ ix iy =>
    obtain ⟨l,rfl⟩ := ix
    obtain ⟨k,rfl⟩ := iy
    exact ⟨l++k,by simp [mix]⟩
  | smul q x old ix =>
    clear old
    obtain ⟨l,rfl⟩ := ix
    refine ⟨l.map (fun e => (e.1,q*e.2)),?_⟩
    induction l with
    | nil => simp [mix]
    | cons e l ih =>
      simp only [mix,List.map_cons,List.sum_cons,smul_add,smul_smul] at ih ⊢
      rw [ih]

/-- Independent of finite dimensionality. The block is fixed before
the precision m and works at every later precision on the same S. -/
theorem all_addresses (x : ClassicalHodgeFiber V H p)
    (hx : x ∈ Submodule.span ℚ (Set.range C.hodgeOrbit)) (b : ℕ) :
    ∃ n ≥ b, ∀ m ≥ stop n, H.cycleClass p (sample C n m) = x.val := by
  obtain ⟨l,hl⟩ := mix_span C.hodgeOrbit x hx
  obtain ⟨n,hn,e⟩ := late l b
  exact ⟨n,hn,fun m hm => by rw [sample_class C n m hm,e,hl]⟩

theorem mix_inside {A : Type*} [AddCommGroup A] [Module ℚ A] (z : ℕ → A) (l : Score) :
    mix z l ∈ Submodule.span ℚ (Set.range z) := by
  let P := Submodule.span ℚ (Set.range z)
  apply P.list_sum_mem
  intro a ha
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
  exact P.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩)

def MatchAt (x : ClassicalHodgeFiber V H p) (n : ℕ) :=
  ∀ m ≥ stop n, H.cycleClass p (sample C n m) = x.val

theorem match_mem (x : ClassicalHodgeFiber V H p) (n : ℕ) (h : MatchAt C x n) :
    x ∈ Submodule.span ℚ (Set.range C.hodgeOrbit) := by
  have e : mix C.hodgeOrbit (score n) = x := Subtype.ext
    ((sample_class C n (stop n) le_rfl).symm.trans (h _ le_rfl))
  rw [← e]
  exact mix_inside _ _

/-- The target chooses the earliest successful block above any threshold.
If it has none, one probe misses every power and every later window. -/
theorem first_or_blind (x : ClassicalHodgeFiber V H p) (b : ℕ) :
    (∃ n ≥ b, MatchAt C x n ∧ ∀ j ≥ b, j < n → ¬ MatchAt C x j) ∨
    (∃ q : ClassicalHodgeFiber V H p →ₗ[ℚ] ℚ,
      q x ≠ 0 ∧ (∀ i, q (C.hodgeOrbit i) = 0) ∧
      (∀ n, q (mix C.hodgeOrbit (score n)) = 0) ∧
      ∀ n, ¬ MatchAt C x n) := by
  classical
  let P := Submodule.span ℚ (Set.range C.hodgeOrbit)
  by_cases hx : x ∈ P
  · have hits : ∃ n, b ≤ n ∧ MatchAt C x n := all_addresses C x hx b
    exact Or.inl ⟨Nat.find hits,(Nat.find_spec hits).1,(Nat.find_spec hits).2,
      fun j hj lt h => Nat.find_min hits lt ⟨hj,h⟩⟩
  obtain ⟨q,zero,live⟩ :=
    GSTClassicalHodgeAtomicAnnihilator.exists_linearFunctional_separating_submodule P x hx
  exact Or.inr ⟨q,live,fun i => zero _ (Submodule.subset_span ⟨i,rfl⟩),
    fun n => zero _ (mix_inside _ _), fun n h => hx (match_mem C x n h)⟩

/-- Keep the original quantifier order. Each chart uses the same
certificate for all targets. The tape itself is global. -/
theorem totality (data : HodgeDataFamily) :
    GSTHypothesis data ↔
      ∀ (X : SmoothProjectiveComplexScheme) (r : ℕ),
        ∃ W : RealizedCorrespondenceKrylovCertificate X (data X) r,
          ∀ x : ClassicalHodgeFiber X (data X) r, ∀ b : ℕ, ∃ n ≥ b, MatchAt W x n := by
  constructor
  · intro gst X r
    obtain ⟨W,hw⟩ := gst X r
    refine ⟨W,fun x b => all_addresses W x ?_ b⟩
    unfold RealizedCorrespondenceKrylovCertificate.IsKrylovCyclic at hw
    rw [hw]
    exact Submodule.mem_top
  · intro launch X r
    obtain ⟨W,h⟩ := launch X r
    refine ⟨W,top_unique ?_⟩
    intro x _
    obtain ⟨n,_,e⟩ := h x 0
    exact match_mem W x n e

#print axioms first_or_blind
#print axioms totality
#print axioms disjoint
#print axioms sample_exact
#print axioms sample_class
#print axioms sample_closed
#print axioms all_addresses
end GSTSConstructionField.QuantaFlux
end
