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
local notation "C" => codimensionCycles V.X p
local notation "Point" => CodimensionPoint V.X p
local notation "atom" => codimensionPointCycle V.X p

theorem empty_pulse : (0 : C) ∈ pulseSet V p := by
  have h := reduced_bank V p ∅ (by simp)
  have e : (⟨bankCycle (∅ : Finset V.X) (fun _ => 1),
      bankCycle_codimension ∅ p (by simp) _⟩ : C) = 0 := by
    apply Subtype.ext
    change bankCycle (∅ : Finset V.X) _ = 0
    simp [bankCycle]
  rwa [e] at h

theorem pair_pulse (x y : Point) (hne : x ≠ y) :
    atom x + atom y ∈ pulseSet V p := by
  have hv : x.val ≠ y.val := fun e => hne (Subtype.ext e)
  have hg : ∀ z ∈ ({x.val,y.val} : Finset V.X), Order.coheight z = p := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact x.property
    · exact y.property
  have h := reduced_bank V p _ hg
  have e : (⟨bankCycle {x.val,y.val} (fun _ => 1),
      bankCycle_codimension _ p hg _⟩ : C) = atom x + atom y := by
    apply Subtype.ext
    change bankCycle {x.val,y.val} (fun _ => 1) =
      Function.locallyFinsuppWithin.single x.val (1 : ℚ) +
      Function.locallyFinsuppWithin.single y.val (1 : ℚ)
    simp [bankCycle,hv]
  rwa [e] at h

variable {M : Type*} [AddCommGroup M] [Module ℚ M] (cl : C →ₗ[ℚ] M)

theorem atoms_cover (P : Submodule ℚ M) (h : ∀ x : Point, cl (atom x) ∈ P) :
    LinearMap.range cl ≤ P := by
  rintro _ ⟨z,rfl⟩
  rw [← packet_roundtrip V p z, linearMap_realizeFiniteCodimensionPresentation]
  unfold Finsupp.sum
  exact P.sum_mem fun x _ => P.smul_mem _ (h x)

def exactRead (P : Submodule ℚ M) (z : C) : Prop :=
  cl z ∈ P ↔ LinearMap.range cl ≤ P

private theorem atom_for (P : Submodule ℚ M) (x₀ : Point) :
    ∃ x : Point, exactRead V p cl P (atom x) := by
  by_cases h : ∀ x : Point, cl (atom x) ∈ P
  · exact ⟨x₀,fun _ => atoms_cover V p cl P h,fun _ => h x₀⟩
  obtain ⟨x,hx⟩ := not_forall.mp h
  exact ⟨x,fun hx' => False.elim (hx hx'),fun le => le ⟨_,rfl⟩⟩

/-- Each branch is authenticated before the physical decision. If one atom
fails each cross-test, the union succeeds because the other summand is
silent for that test. -/
theorem three_branches (P Q : Submodule ℚ M) :
    ∃ z : Pulse → C, (∀ s, z s ∈ pulseSet V p) ∧
      ∃ s, exactRead V p cl P (z s) ∧ exactRead V p cl Q (z s) := by
  by_cases e : Nonempty Point
  · obtain ⟨x,hx⟩ := atom_for V p cl P e.some
    obtain ⟨y,hy⟩ := atom_for V p cl Q e.some
    by_cases he : x = y
    · subst y
      exact ⟨fun _ => atom x,fun _ => genuine_atom_mem V p x,.idle,hx,hy⟩
    let z : Pulse → C := fun
      | .minus => atom x
      | .idle => atom x + atom y
      | .plus => atom y
    refine ⟨z,?_,?_⟩
    · intro s
      cases s
      · exact genuine_atom_mem V p x
      · exact pair_pulse V p x y he
      · exact genuine_atom_mem V p y
    by_cases qx : cl (atom x) ∈ Q
    · by_cases py : cl (atom y) ∈ P
      · refine ⟨.idle,⟨?_, fun le => le ⟨_,rfl⟩⟩,⟨?_,fun le => le ⟨_,rfl⟩⟩⟩
        · intro h
          apply hx.mp
          change cl (atom x + atom y) ∈ P at h
          rw [map_add] at h
          simpa using P.sub_mem h py
        · intro h
          apply hy.mp
          change cl (atom x + atom y) ∈ Q at h
          rw [map_add] at h
          simpa only [add_sub_cancel_left] using Q.sub_mem h qx
      · exact ⟨.plus,⟨fun h => False.elim (py h),fun le => le ⟨_,rfl⟩⟩,hy⟩
    · exact ⟨.minus,hx,fun h => False.elim (qx h),fun le => le ⟨_,rfl⟩⟩
  · have all (W : Submodule ℚ M) : LinearMap.range cl ≤ W :=
      atoms_cover V p cl W fun x => False.elim (e ⟨x⟩)
    exact ⟨fun _ => 0,fun _ => empty_pulse V p,.idle,
      ⟨fun _ => all P,fun le => le ⟨_,rfl⟩⟩,⟨fun _ => all Q,fun le => le ⟨_,rfl⟩⟩⟩

/-- Every pair of evolving subspaces on the original chart is handled by
one coherent field. A branch falls in a tested subspace exactly when all
native classes do. No dimension or source-completeness premise. -/
theorem native_field (A B : ℕ → ℕ → Submodule ℚ M) :
    ∃ (x : Layer) (z : ℕ → ℕ → Pulse → C),
      (∀ n k s, z n k s ∈ pulseSet V p) ∧
      ∀ n, let k := x.k n
           let ok := fun s => exactRead V p cl (A n k) (z n k s) ∧
                              exactRead V p cl (B n k) (z n k s)
           (x.k (n+1) = k ↔ ok (signal k n)) ∧
           ∀ m > n, ok (signal (x.k m) n) := by
  classical
  have h (n k : ℕ) := three_branches V p cl (A n k) (B n k)
  let z := fun n k => (h n k).choose
  let ok := fun n k s => exactRead V p cl (A n k) (z n k s) ∧
                         exactRead V p cl (B n k) (z n k s)
  have avail (n k : ℕ) : ∃ s, ok n k s := (h n k).choose_spec.2
  let R := fun n k => if ok n k (signal k n) then signal k n else (avail n k).choose
  have success (n k : ℕ) : ok n k (R n k) := by
    unfold R
    split
    · assumption
    · exact (avail n k).choose_spec
  refine ⟨response R,z,fun n k => (h n k).choose_spec.1,?_⟩
  intro n
  let k := (response R).k n
  refine ⟨(last_resort R n).trans ?_,?_⟩
  · change signal k n = R n k ↔ ok n k (signal k n)
    constructor
    · intro he
      rw [he]
      exact success n k
    · intro good
      unfold R
      rw [if_pos good]
  · intro m hm
    rw [follows_response R n m hm]
    exact success n k

#print axioms reduced_bank
#print axioms three_branches
#print axioms native_field
end GSTSConstructionField.QuantaFlux.Native
