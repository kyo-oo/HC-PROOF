import GSTNativeActualPulseRange

/-! Actual same-original-X reduced pulse interaction, using the owner's
positive-grade geometric bank encoder. The interior branch is arbitrary,
not chosen using a Hodge detector. This is support birth, not coverage. -/
noncomputable section
namespace GSTNativeCenteredPulseBirth
open AlgebraicGeometry CategoryTheory GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTNativeCodimensionCyclePresentation
open GSTNativeActualPulseRange GSTNativeGlobalPencilEncoder GSTNativeComplexGlobalEncoder
open GSTNativeScreenedPencilEncoder GSTNativeGlobalPerturbBank GSTNativePulseCycleAssembly
open GSTNativeStalkPacket
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq Classical.propDecidable

variable (V : SmoothProjectiveComplexScheme)
local instance : IsClosedImmersion V.projective.immersion := V.projective.closedImmersion
local instance : V.X.IsSeparated := by
  constructor
  rw [← CategoryTheory.Limits.terminal.comp_from V.projective.immersion]
  infer_instance

/-- The positive-grade part of Astra's pinned reduced-bank derivation.
Every selected finite reduced support is a genuinely measured unit pulse. -/
theorem positive_reduced_bank (p : ℕ) (hp : 0 < p) (S : Finset V.X)
    (hg : ∀ x ∈ S, Order.coheight x = p) :
    (⟨bankCycle S (fun _ => 1), bankCycle_codimension S p hg _⟩ :
      codimensionCycles V.X p) ∈ pulseSet V p := by
  obtain ⟨c,t,P,θ,_,ht,_,_,measured,_⟩ := actual_original_X_bank_encoder V S p hp hg
  obtain ⟨_,reads⟩ := measured t (Set.mem_insert _ _)
  have base := baseline_cycle S c t P θ ht
  rw [base] at reads
  exact ⟨P.ell,P.hell,P.N,
    pencilPolynomial P.F P.G
      (perturb (fun i : P.generators => i.val) P.degrees P.N θ) t,
    pencilPolynomial_hom P.homogeneousF P.homogeneousG
      (perturb_homogeneous _ _ _ P.homogeneous P.large θ) t,
    S,reads,base.symm,bankCycle_codimension S p hg _⟩

def atom (p : Nat) (x : CodimensionPoint V.X p) := codimensionPointCycle V.X p x

/-- Four true reduced bank states, with the interacting branch admitted
only when both incoming patches participate. -/
def patch (p : Nat) (L R C : CodimensionPoint V.X p) (a b : Bool) :
    codimensionCycles V.X p :=
  (if a then atom V p L else 0)+(if b then atom V p R else 0)+
    (if a && b then atom V p C else 0)

theorem patch_whole (p : Nat) (hp : 0<p) (L R C : CodimensionPoint V.X p)
    (hlr : L≠R) (hlc : L≠C) (hrc : R≠C) (a b : Bool) :
    patch V p L R C a b ∈ pulseSet V p := by
  have hlrv : L.val≠R.val := fun h => hlr (Subtype.ext h)
  have hlcv : L.val≠C.val := fun h => hlc (Subtype.ext h)
  have hrcv : R.val≠C.val := fun h => hrc (Subtype.ext h)
  cases a <;> cases b
  · have hg : ∀ x ∈ (∅ : Finset V.X), Order.coheight x=p := by simp
    have h := positive_reduced_bank V p hp ∅ hg
    have he : (⟨bankCycle (∅:Finset V.X) (fun _=>1),bankCycle_codimension ∅ p hg _⟩ :
        codimensionCycles V.X p) = patch V p L R C false false := by
      apply Subtype.ext
      simp [patch,bankCycle]
    rwa [he] at h
  · simpa [patch,atom] using genuine_atom_mem V p R
  · simpa [patch,atom] using genuine_atom_mem V p L
  · let S : Finset V.X := {L.val,R.val,C.val}
    have hg : ∀ x ∈ S, Order.coheight x=p := by
      intro x hx
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact L.property
      · exact R.property
      · exact C.property
    have h := positive_reduced_bank V p hp S hg
    have he : (⟨bankCycle S (fun _=>1),bankCycle_codimension S p hg _⟩ :
        codimensionCycles V.X p) = patch V p L R C true true := by
      apply Subtype.ext
      change bankCycle S (fun _=>1) =
        Function.locallyFinsuppWithin.single L.val (1:ℚ) +
        Function.locallyFinsuppWithin.single R.val (1:ℚ) +
        Function.locallyFinsuppWithin.single C.val (1:ℚ)
      simp [S,bankCycle,hlrv,hlcv,hrcv]
    rwa [he] at h

def centered (p : Nat) (L R C : CodimensionPoint V.X p) :=
  patch V p L R C true true - patch V p L R C true false -
    patch V p L R C false true + patch V p L R C false false

theorem centered_birth (p : Nat) (L R C : CodimensionPoint V.X p) :
    centered V p L R C = atom V p C := by
  simp [centered,patch]
  abel

/-- The true original-X support contrast corresponding to the centered
seven-return exterior law has zero incoming point reads and a nonzero
interior point read. No claim about its arbitrary cycle-class read. -/
theorem seven_return_actual_support (p : Nat) (hp : 0<p) (L R C : CodimensionPoint V.X p)
    (hlr : L≠R) (hlc : L≠C) (hrc : R≠C) :
    (∀ a b,patch V p L R C a b∈pulseSet V p) ∧
    let Z := (4:ℚ) • centered V p L R C + (3:ℚ) • centered V p L R C
    Z = (7:ℚ) • atom V p C ∧ pointRead L Z=0 ∧ pointRead R Z=0 ∧ pointRead C Z=7 := by
  refine ⟨patch_whole V p hp L R C hlr hlc hrc,?_⟩
  dsimp
  have h : (4:ℚ) • centered V p L R C + (3:ℚ) • centered V p L R C =
      (7:ℚ) • atom V p C := by
    rw [centered_birth,← add_smul]
    norm_num
  rw [h]
  simp [atom,hlc,hrc]

#print axioms positive_reduced_bank
#print axioms seven_return_actual_support
end GSTNativeCenteredPulseBirth
