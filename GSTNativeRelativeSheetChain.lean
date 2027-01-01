import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

/-! Exact relative finite-sheet chain operations for a genuine finite
lifted-cell bank. A relative face is either removed (in the designated
carrier) or induced by the true continuation permutation. The
geometry of a finite map triangulation must independently supply that
bank. These are not arbitrary digit labels used as class readbacks. -/
noncomputable section
namespace GSTNativeRelativeSheetChain
open scoped BigOperators
variable {I J : Type*}

def atom {I:Type*} (i:I) : I→₀ℚ := Finsupp.single i 1

def trace (m:ℕ) (I:Type*) : ((I×Fin m)→₀ℚ)→ₗ[ℚ](I→₀ℚ) :=
  Finsupp.lmapDomain ℚ ℚ Prod.fst

def transfer (m:ℕ) (I:Type*) : (I→₀ℚ)→ₗ[ℚ]((I×Fin m)→₀ℚ) :=
  Finsupp.linearCombination ℚ (fun i:I=>∑ s:Fin m, atom (i,s))

theorem trace_atom (m:ℕ) (i:I) (s:Fin m) :
    trace m I (atom (i,s))=atom i := by simp [trace,atom]

theorem transfer_atom (m:ℕ) (i:I) :
    transfer m I (atom i)=∑ s:Fin m,atom (i,s) := by simp [transfer,atom]

theorem trace_transfer (m:ℕ) (I:Type*) :
    (trace m I).comp (transfer m I)=(m:ℚ) • LinearMap.id := by
  apply Finsupp.lhom_ext
  intro i q
  rw [←Finsupp.smul_single_one, map_smul,map_smul]
  change q • trace m I (transfer m I (atom i)) = q • ((m:ℚ) • atom i)
  rw [transfer_atom,map_sum]
  simp [trace_atom,nsmul_eq_mul,smul_eq_mul]
  rfl

def baseFace (f:I→Option J) : (I→₀ℚ)→ₗ[ℚ](J→₀ℚ) :=
  Finsupp.linearCombination ℚ (fun i=>match f i with
    | none=>0 | some j=>atom j)

def sheetFace (m:ℕ) (f:I→Option J) (nav:I→Equiv.Perm (Fin m)) :
    ((I×Fin m)→₀ℚ)→ₗ[ℚ]((J×Fin m)→₀ℚ) :=
  Finsupp.linearCombination ℚ (fun is:I×Fin m=>match f is.1 with
    | none=>0 | some j=>atom (j,nav is.1 is.2))

theorem baseFace_atom (f:I→Option J) (i:I) :
    baseFace f (atom i)=(match f i with | none=>0 | some j=>atom j) := by
  simp [baseFace,atom]

theorem sheetFace_atom (m:ℕ) (f:I→Option J) (nav:I→Equiv.Perm (Fin m)) (i:I) (s:Fin m) :
    sheetFace m f nav (atom (i,s))=(match f i with | none=>0 | some j=>atom (j,nav i s)) := by
  simp [sheetFace,atom]

theorem trace_face (m:ℕ) (f:I→Option J) (nav:I→Equiv.Perm (Fin m)) :
    (trace m J).comp (sheetFace m f nav)=(baseFace f).comp (trace m I) := by
  apply Finsupp.lhom_ext
  rintro ⟨i,s⟩ q
  rw [←Finsupp.smul_single_one,map_smul,map_smul]
  change q • trace m J (sheetFace m f nav (atom (i,s)))=q • baseFace f (trace m I (atom (i,s)))
  rw [sheetFace_atom,trace_atom,baseFace_atom]
  cases h:f i <;> simp [h,trace_atom]

theorem transfer_face (m:ℕ) (f:I→Option J) (nav:I→Equiv.Perm (Fin m)) :
    (sheetFace m f nav).comp (transfer m I)=(transfer m J).comp (baseFace f) := by
  apply Finsupp.lhom_ext
  intro i q
  rw [←Finsupp.smul_single_one,map_smul,map_smul]
  change q • sheetFace m f nav (transfer m I (atom i))=q • transfer m J (baseFace f (atom i))
  rw [transfer_atom,map_sum,baseFace_atom]
  cases h:f i with
  | none => simp [sheetFace_atom,h]
  | some j =>
    simp only [h,sheetFace_atom,transfer_atom]
    congr 1
    exact Equiv.sum_comp (nav i) (fun s=>atom (j,s))

#print axioms trace_transfer
#print axioms trace_face
#print axioms transfer_face
end GSTNativeRelativeSheetChain
