import GSTGeneralSpace
import GSTCardinalIndexedNativeHodge
import GSTCardinalConnectedNavigation
import GSTCardinalGradedIncidenceBirth
import waves.GSTNCohomologyV3
import GSTNativeCurvaturePath
import GSTNativeWorldtraceSourceReturn
import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

/-!
# GST persistent source space and D-fold wave calculus

Owner proposal, 2026-12-08. The permanent source space Sigma is the
finite-support rational packet space on an arbitrary cardinal index.
Its dimension is not the geometric dimension of a projective chart.

The D-fold graph uses the owner's two-state curvature memory, with
a persistent source term. D is an arbitrary cardinal choice of folds.
The target module is the native cycle module of the selected chart;
cross-world births must first have a genuine native landing there.
Every term of the recursion is an actual native cycle when the program
is instantiated on the original scheme. No target preimage is a field.
-/

noncomputable section
open scoped BigOperators

namespace GSTPersistentDFold

open GSTGeneralSpace

universe u v w x

/-- Permanent source packet carrier: arbitrarily many addresses, but
each actual cycle computation uses finite support. -/
abbrev Sigma (I : Type u) := GSTCardinalIndexedNativeHodge.FinitePacket I

theorem sigma_address_injective (I : Type u) :
    Function.Injective (fun i : I => (Finsupp.single i (1 : ℚ) : Sigma I)) := by
  classical
  intro i j h
  by_contra hn
  have h' := congrArg (fun s : Sigma I => s i) h
  simp [Finsupp.single_apply, Ne.symm hn] at h'

/-- An arbitrary cardinal family of D-folds with actual source letters.
The Betti birth is derived from the native letter, not freely assigned. -/
structure Program (I : Type u) (D : Type v)
    (A : Type w) (B : Type x)
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (cl : A →ₗ[ℚ] B) where
  nativeFold : D → Module.End ℚ A
  bettiFold : D → Module.End ℚ B
  source : D → I → A
  naturality : ∀ d z, cl (nativeFold d z) = bettiFold d (cl z)

variable {I : Type u} {D : Type v} {A : Type w} {B : Type x}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  {cl : A →ₗ[ℚ] B}

namespace Program

variable (P : Program I D A B cl)

/-- A source address is interpreted via the actual native cycle family. -/
def birth (d : D) : Sigma I →ₗ[ℚ] A :=
  Finsupp.linearCombination ℚ (P.source d)

def bettiBirth (d : D) : Sigma I →ₗ[ℚ] B :=
  cl.comp (P.birth d)

/-- Reserve, previous wave, current wave. The reserve is not consumed. -/
abbrev State (I : Type u) (M : Type w) := Sigma I × (M × M)

def nativeStep (d : D) (x : State I A) : State I A :=
  (x.1, x.2.2, P.nativeFold d x.2.2 + x.2.1 + P.birth d x.1)

def bettiStep (d : D) (x : State I B) : State I B :=
  (x.1, x.2.2, P.bettiFold d x.2.2 + x.2.1 + P.bettiBirth d x.1)

def classState (_P : Program I D A B cl) (x : State I A) : State I B :=
  (x.1, cl x.2.1, cl x.2.2)

theorem step_square (d : D) (x : State I A) :
    P.classState (P.nativeStep d x) = P.bettiStep d (P.classState x) := by
  simp [classState, nativeStep, bettiStep, bettiBirth, P.naturality]

@[simp] theorem source_permanent (d : D) (x : State I A) :
    (P.nativeStep d x).1 = x.1 := rfl

/-- The two-state memory makes D-fold reversible on the total state,
even if the current-wave operator itself is singular. This does not
claim that an irreversible geometric birth is a scheme isomorphism. -/
def nativeUnfold (d : D) (x : State I A) : State I A :=
  (x.1, x.2.2 - P.nativeFold d x.2.1 - P.birth d x.1, x.2.1)

theorem unfold_fold (d : D) (x : State I A) :
    P.nativeUnfold d (P.nativeStep d x) = x := by
  rcases x with ⟨s, u, v⟩
  change (s, P.nativeFold d v + u + P.birth d s -
    P.nativeFold d v - P.birth d s, v) = (s, u, v)
  have h : P.nativeFold d v + u + P.birth d s -
    P.nativeFold d v - P.birth d s = u := by abel
  rw [h]

theorem fold_unfold (d : D) (x : State I A) :
    P.nativeStep d (P.nativeUnfold d x) = x := by
  rcases x with ⟨s, u, v⟩
  change (s, u, P.nativeFold d u +
    (v - P.nativeFold d u - P.birth d s) + P.birth d s) = (s, u, v)
  have h : P.nativeFold d u +
    (v - P.nativeFold d u - P.birth d s) + P.birth d s = v := by abel
  rw [h]

/-- The source letter is recovered exactly from the NEW wave and
the two old states: no subtraction in cohomology alone. -/
theorem extract_source (d : D) (x : State I A) :
    (P.nativeStep d x).2.2 - P.nativeFold d x.2.2 - x.2.1 =
      P.birth d x.1 := by
  change P.nativeFold d x.2.2 + x.2.1 + P.birth d x.1 -
    P.nativeFold d x.2.2 - x.2.1 = P.birth d x.1
  abel

/-- The owner's independent N-hole data supplies the actual packet
coordinates. Labels may lie in any cardinal source index. -/
def holePacket (s : GSTNCohomology.NShape)
    (label : Fin s.holes → I) (c : GSTNCohomologyV3.HoleCoordinates s) :
    Sigma I := ∑ j, Finsupp.single (label j) (c j)

theorem birth_of_holePacket (d : D) (s : GSTNCohomology.NShape)
    (label : Fin s.holes → I) (c : GSTNCohomologyV3.HoleCoordinates s) :
    P.birth d (holePacket s label c) =
      ∑ j, c j • P.source d (label j) := by
  classical
  simp [holePacket, birth, map_sum]

/-- General Space graph of the D-fold states. Coordinates/dimension
are optional observations, not fields of the space. -/
def Edge (x y : State I A) : Prop :=
  ∃ d : D, P.nativeStep d x = y

def generalSpace : GeneralSpace where
  Point := State I A
  Path := Relation.ReflTransGen P.Edge
  idPath := fun _ => Relation.ReflTransGen.refl
  compPath := fun a b => a.trans b
  comp_id_left := by intros; apply Subsingleton.elim
  comp_id_right := by intros; apply Subsingleton.elim
  comp_assoc := by intros; apply Subsingleton.elim

def sourceChart : GeneralSpace.Chart P.generalSpace where
  Coord := Sigma I
  observe := Prod.fst

/-- The reserve is constant on a whole D-fold graph path. -/
theorem source_permanent_path {x y : State I A}
    (h : Relation.ReflTransGen P.Edge x y) : y.1 = x.1 := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨d, rfl⟩ := hstep
    exact ih

/-- Unbounded finite depth, unbounded cardinal switching choices. -/
def nativeRun (schedule : ℕ → D) (x : State I A) : ℕ → State I A
  | 0 => x
  | n+1 => P.nativeStep (schedule n) (nativeRun schedule x n)

def bettiRun (schedule : ℕ → D) (x : State I B) : ℕ → State I B
  | 0 => x
  | n+1 => P.bettiStep (schedule n) (bettiRun schedule x n)

theorem run_square (schedule : ℕ → D) (x : State I A) (n : ℕ) :
    P.classState (P.nativeRun schedule x n) =
      P.bettiRun schedule (P.classState x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nativeRun, bettiRun, step_square, ih]

theorem run_permanent (schedule : ℕ → D) (x : State I A) (n : ℕ) :
    (P.nativeRun schedule x n).1 = x.1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Source-response operators compute the entire recursive wave from
ONE permanent packet, with zero initial memory. No infinite sum. -/
def response (schedule : ℕ → D) :
    ℕ → (Sigma I →ₗ[ℚ] A) × (Sigma I →ₗ[ℚ] A)
  | 0 => (0, 0)
  | n+1 =>
    ((response schedule n).2,
      (P.nativeFold (schedule n)).comp (response schedule n).2 +
        (response schedule n).1 + P.birth (schedule n))

theorem response_eval (schedule : ℕ → D) (s : Sigma I) (n : ℕ) :
    P.nativeRun schedule (s, 0, 0) n =
      (s, (P.response schedule n).1 s, (P.response schedule n).2 s) := by
  induction n with
  | zero => simp [nativeRun, response]
  | succ n ih =>
    rw [nativeRun, ih]
    rfl

/-- Full-wave observation loses no injected source information. The
memory-two equation gives a lower-triangular causal transform with
identity diagonal. This is a theorem about actual native packets,
not a claim that independent N-holes are automatically independent
Hodge classes. -/
theorem all_responses_zero_iff_births_zero (schedule : ℕ → D) (s : Sigma I) :
    (∀ n, (P.response schedule n).1 s = 0 ∧
          (P.response schedule n).2 s = 0) ↔
      (∀ n, P.birth (schedule n) s = 0) := by
  constructor
  · intro h n
    have hn := (h n).1
    have hn' := (h n).2
    have hs := (h (n+1)).2
    change (P.nativeFold (schedule n)) ((P.response schedule n).2 s) +
      (P.response schedule n).1 s + P.birth (schedule n) s = 0 at hs
    simpa [hn, hn'] using hs
  · intro h n
    induction n with
    | zero => simp [response]
    | succ n ih =>
      constructor
      · exact ih.2
      · change (P.nativeFold (schedule n)) ((P.response schedule n).2 s) +
          (P.response schedule n).1 s + P.birth (schedule n) s = 0
        simp [ih.1, ih.2, h n]

def responseClass (schedule : ℕ → D) (n : ℕ) :
    Sigma I →ₗ[ℚ] B :=
  cl.comp (P.response schedule n).2

/-- One common schedule, one terminal depth, ONE persistent packet.
The owner Worldtrace return synthesizes the exact output when the
actual response has every unit digit. It does not assume that each
Hodge basis vector has already been realized exactly as a cycle. -/
theorem exact_wave_source_of_unit_responses
    (schedule : ℕ → D) (n : ℕ)
    {J : Type*} [Fintype J] (b : Module.Basis J ℚ B)
    (hunit : ∀ j : J, ∃ (s : Sigma I) (d : J → ℤ),
      P.responseClass schedule n s =
        b j + (3 : ℚ) • GSTNativeWorldtraceSourceReturn.decode b d)
    (alpha : B) :
    ∃ s : Sigma I, cl (P.nativeRun schedule (s, 0, 0) n).2.2 = alpha := by
  have hs := GSTNativeWorldtraceSourceReturn.actual_source_of_unit_digit_sources
    (P.responseClass schedule n) b hunit
  obtain ⟨s, hs⟩ := hs alpha
  refine ⟨s, ?_⟩
  rw [response_eval]
  exact hs

/-- Source recovery targeted at the actual Hodge subspace, rather than
all Betti cohomology. There is no requirement to realize non-Hodge classes.
The range proof concerns only the explicitly constructed terminal cycles. -/
def hodgeResponse (schedule : ℕ → D) (n : ℕ) (W : Submodule ℚ B)
    (hW : ∀ s, P.responseClass schedule n s ∈ W) :
    Sigma I →ₗ[ℚ] W :=
  (P.responseClass schedule n).codRestrict W hW

theorem exact_hodge_wave_of_unit_responses
    (schedule : ℕ → D) (n : ℕ) (W : Submodule ℚ B)
    (hW : ∀ s, P.responseClass schedule n s ∈ W)
    {J : Type*} [Fintype J] (b : Module.Basis J ℚ W)
    (hunit : ∀ j : J, ∃ (s : Sigma I) (d : J → ℤ),
      P.hodgeResponse schedule n W hW s =
        b j + (3 : ℚ) • GSTNativeWorldtraceSourceReturn.decode b d)
    (alpha : W) :
    ∃ s : Sigma I, cl (P.nativeRun schedule (s, 0, 0) n).2.2 = (alpha : B) := by
  have hs := GSTNativeWorldtraceSourceReturn.actual_source_of_unit_digit_sources
    (P.hodgeResponse schedule n W hW) b hunit
  obtain ⟨s, hs⟩ := hs alpha
  refine ⟨s, ?_⟩
  rw [response_eval]
  exact congrArg (fun z : W => (z : B)) hs

/-- Exact forced-exit principle for a genuinely decreasing integer
wave potential. A residual is corrected by a complete wave readout,
not by selecting a cycle outside a previously constructed sector.
No assumption on the target's own algebraicity is used in the induction. -/
theorem source_of_forced_exit (schedule : ℕ → D) (n : ℕ)
    (rho : B → ℕ) (hz : ∀ x, rho x = 0 → x = 0)
    (hdesc : ∀ x, rho x ≠ 0 →
      ∃ s : Sigma I, rho (x - P.responseClass schedule n s) < rho x)
    (alpha : B) : ∃ s : Sigma I, P.responseClass schedule n s = alpha := by
  suffices h : ∀ k : ℕ, ∀ x : B, rho x = k →
      ∃ s : Sigma I, P.responseClass schedule n s = x by
    exact h (rho alpha) alpha rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hx
    by_cases h0 : rho x = 0
    · exact ⟨0, by rw [hz x h0, map_zero]⟩
    · obtain ⟨s, hs⟩ := hdesc x h0
      obtain ⟨t, ht⟩ := ih (rho (x - P.responseClass schedule n s))
        (by rw [← hx]; exact hs) _ rfl
      refine ⟨s + t, ?_⟩
      rw [map_add, ht]
      abel

end Program

/-! ## Heterogeneous emergent chart navigation -/

universe a b c

open GSTCardinalIndexedNativeHodge GSTCardinalConnectedNavigation

/-- Permanent cardinal addresses may originate in distinct actual worlds.
Each wave chooses a typed route ending in one selected target chart. -/
structure CardinalLanding {K : Type a}
    (C : IndexedSpace.{a,b,c} K) (target : K)
    (I : Type u) (D : Type v) where
  origin : I → K
  seed : (i : I) → C.Native (origin i)
  route : (d : D) → (i : I) → Route C (origin i) target

namespace CardinalLanding

variable {K : Type a} {C : IndexedSpace.{a,b,c} K}
    {target : K} (L : CardinalLanding C target I D)

def nativeSource (d : D) (i : I) : C.Native target :=
  Route.native C (L.route d i) (L.seed i)

def hodgeSource (d : D) (i : I) : C.Hodge target :=
  Route.hodge C (L.route d i) (C.cycleClass (L.origin i) (L.seed i))

theorem source_square (d : D) (i : I) :
    C.cycleClass target (L.nativeSource d i) = L.hodgeSource d i :=
  Route.canonical_square C (L.route d i) (L.seed i)

end CardinalLanding

/-- At any emergent dimension a graded incidence atlas produces true
native source letters, all landing in the same target. The atlas's
degree law is independent of the size of the permanent carrier. -/
def gradedProgram
    (F : D → GSTCardinalGradedIncidenceBirth.GradedIncidenceAtlas I A B)
    (hcl : ∀ d, (F d).targetCycleClass = cl)
    (N : D → Module.End ℚ A) (T : D → Module.End ℚ B)
    (h : ∀ d z, cl (N d z) = T d (cl z)) :
    Program I D A B cl where
  nativeFold := N
  bettiFold := T
  source d i := (F d).landedNative i
  naturality := h

theorem gradedProgram_source_square
    (F : D → GSTCardinalGradedIncidenceBirth.GradedIncidenceAtlas I A B)
    (hcl : ∀ d, (F d).targetCycleClass = cl)
    (N : D → Module.End ℚ A) (T : D → Module.End ℚ B)
    (h : ∀ d z, cl (N d z) = T d (cl z)) (d : D) (i : I) :
    cl ((gradedProgram F hcl N T h).source d i) = (F d).landedHodge i := by
  change cl ((F d).landedNative i) = (F d).landedHodge i
  rw [← hcl d]
  exact (F d).landed_class i


/-! ## Genuine original-X interpretation: not an abstract Betti operator -/

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

/-- D-fold letters are strict realized correspondence words already
defined in the owner's repository. The source letters are actual
codimension-p cycles on the ORIGINAL X (including any genuine prior
cross-world push-pull landing). -/
def originalXProgram {V : SmoothProjectiveComplexScheme}
    (H : HodgeBigradedBettiData V) (p : ℕ)
    (words : D → RealizedCorrespondenceWord V H p)
    (sources : D → I → codimensionCycles V.X p) :
    Program I D (codimensionCycles V.X p)
      (RationalSingularCohomology H.analytification (2*p)) (H.cycleClass p) where
  nativeFold d := (realizedWordPair (words d)).cycleOperator
  bettiFold d := (realizedWordPair (words d)).cohomologyOperator
  source := sources
  naturality d z := (realizedWordPair (words d)).cycleClass_cycleOperator z

#print axioms Program.step_square
#print axioms Program.unfold_fold
#print axioms Program.fold_unfold
#print axioms Program.extract_source
#print axioms Program.birth_of_holePacket
#print axioms Program.source_permanent_path
#print axioms Program.run_square
#print axioms Program.run_permanent
#print axioms Program.response_eval
#print axioms Program.all_responses_zero_iff_births_zero
#print axioms Program.exact_wave_source_of_unit_responses
#print axioms Program.exact_hodge_wave_of_unit_responses
#print axioms Program.source_of_forced_exit
#print axioms CardinalLanding.source_square
#print axioms gradedProgram_source_square
#print axioms originalXProgram

end GSTPersistentDFold
