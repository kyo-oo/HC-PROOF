import GSTNativeAutomaticLocalExcision
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Abel

/-! Explicit quotient comparison for true local relative cycles. It
uses the two genuine excision witnesses, not a named abstract excision
theorem. All submodules in the specialization are actual chain-image
ranges. -/
noncomputable section
namespace GSTNativeRelativeChartQuotientEquiv
open CategoryTheory AlgebraicTopology
open GSTNativeSingularDetectorChain GSTNativeRelativeDetectorDecomposition
open GSTNativeActualChartRelativeExcision GSTNativeActualLocalRelativeComparison
open GSTNativeAutomaticLocalExcision GSTNativeActualComplementIntersection

section Algebra
variable {C:Type*} [AddCommGroup C] [Module ℚ C]

def chartToRelative (A Z V:Submodule ℚ C) (hAZ:A≤Z) :
    A→ₗ[ℚ](Z ⧸ V.comap Z.subtype) :=
  (V.comap Z.subtype).mkQ.comp (Submodule.inclusion hAZ)

theorem chartToRelative_kernel (A Z V B:Submodule ℚ C) (hAZ:A≤Z)
    (hBV:B≤V) (hfill:∀ a∈A, a∈V→a∈B) :
    LinearMap.ker (chartToRelative A Z V hAZ)=B.comap A.subtype := by
  ext a
  change (V.comap Z.subtype).mkQ (Submodule.inclusion hAZ a)=0 ↔ a.val∈B
  constructor
  · intro h
    have he := (Submodule.Quotient.mk_eq_zero (V.comap Z.subtype)).mp h
    exact hfill _ a.property he
  · intro hb
    exact (Submodule.Quotient.mk_eq_zero (V.comap Z.subtype)).mpr (hBV hb)

theorem chartToRelative_surjective (A Z V:Submodule ℚ C) (hAZ:A≤Z)
    (hsurj:∀ z∈Z, ∃ a∈A,z-a∈V) :
    Function.Surjective (chartToRelative A Z V hAZ) := by
  intro u
  obtain ⟨z,rfl⟩ := (V.comap Z.subtype).mkQ_surjective u
  obtain ⟨a,ha,hza⟩ := hsurj z.val z.property
  refine ⟨⟨a,ha⟩,?_⟩
  change (V.comap Z.subtype).mkQ (Submodule.inclusion hAZ ⟨a,ha⟩) =
    (V.comap Z.subtype).mkQ z
  apply (Submodule.Quotient.eq _).mpr
  change a-z.val∈V
  simpa only [neg_sub] using V.neg_mem hza

def relativeChartEquiv (A Z V B:Submodule ℚ C) (hAZ:A≤Z)
    (hBV:B≤V) (hfill:∀ a∈A,a∈V→a∈B)
    (hsurj:∀ z∈Z,∃ a∈A,z-a∈V) :
    (A ⧸ B.comap A.subtype) ≃ₗ[ℚ](Z ⧸ V.comap Z.subtype) := by
  rw [←chartToRelative_kernel A Z V B hAZ hBV hfill]
  exact (chartToRelative A Z V hAZ).quotKerEquivOfSurjective
    (chartToRelative_surjective A Z V hAZ hsurj)

end Algebra

/-- Relative cycles in degree n+1 for the literal point complement. -/
def pointCycles (X:TopCat.{0}) (x:X) (n:ℕ) : Submodule ℚ (Ch X (n+1)) :=
  (UChain X {x} n).comap (d X n)

def pointBoundaries (X:TopCat.{0}) (x:X) (n:ℕ) : Submodule ℚ (Ch X (n+1)) :=
  LinearMap.range (d X (n+1)) ⊔ UChain X {x} (n+1)

def chartPointCycles (X:TopCat.{0}) (U:Set X) (x:X) (n:ℕ) :
    Submodule ℚ (Ch X (n+1)) :=
  UChain X Uᶜ (n+1) ⊓ pointCycles X x n

def chartPointBoundaries (X:TopCat.{0}) (U:Set X) (x:X) (n:ℕ) :
    Submodule ℚ (Ch X (n+1)) :=
  (UChain X Uᶜ (n+2)).map (d X (n+1)) ⊔ UChain X (Uᶜ∪{x}) (n+1)

/-- The genuine chart relative quotient is isomorphic to the ambient
point-relative quotient in positive degree. -/
def actualPointChartQuotEquiv (X:TopCat.{0}) [T1Space X] (U:Set X)
    (hU:IsOpen U) (x:X) (hx:x∈U) (n:ℕ) :
    (chartPointCycles X U x n ⧸ (chartPointBoundaries X U x n).comap
       (chartPointCycles X U x n).subtype) ≃ₗ[ℚ]
    (pointCycles X x n ⧸ (pointBoundaries X x n).comap (pointCycles X x n).subtype) := by
  apply relativeChartEquiv
  · exact inf_le_right
  · apply sup_le
    · apply le_sup_of_le_left
      rintro y ⟨z,hz,rfl⟩
      exact ⟨z,rfl⟩
    · apply le_sup_of_le_right
      have he := actual_complement_range_inf X (n+1) Uᶜ {x}
      change LinearMap.range (complementChain X (Uᶜ∪{x}) (n+1)).hom ≤
        LinearMap.range (complementChain X {x} (n+1)).hom
      rw [←he]
      exact inf_le_right
  · intro a ha hb
    obtain ⟨r,hr,v,hv,he⟩ := Submodule.mem_sup.mp hb
    obtain ⟨b,hb⟩ := hr
    have hca:a∈UChain X Uᶜ (n+1):=ha.1
    have hrel:d X n a∈UChain X {x} n:=ha.2
    have hh:a=d X (n+1) b+v := by rw [hb,he]
    obtain ⟨t,ht,w,hw,hf⟩:=point_relative_filling_local X U hU x hx n a hca hrel b v hv hh
    exact Submodule.mem_sup.mpr ⟨d X (n+1) t,⟨t,ht,rfl⟩,w,hw,hf.symm⟩
  · intro z hz
    obtain ⟨a,ha,hda,b,v,hv,he⟩:=point_relative_cycle_local X U hU x hx n z hz
    have hrel:d X n a∈UChain X {x} n:=by
      have hh:UChain X (Uᶜ∪{x}) n=UChain X Uᶜ n⊓UChain X {x} n :=
        (actual_complement_range_inf X n Uᶜ {x}).symm
      exact (hh ▸ hda).2
    refine ⟨a,⟨ha,hrel⟩,?_⟩
    refine Submodule.mem_sup.mpr ⟨d X (n+1) b,⟨b,rfl⟩,v,hv,?_⟩
    rw [he]
    abel

#print axioms relativeChartEquiv
#print axioms actualPointChartQuotEquiv
end GSTNativeRelativeChartQuotientEquiv
