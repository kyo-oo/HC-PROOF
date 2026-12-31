import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic
noncomputable section
namespace GSTNativeCommonGenericDenominator
open scoped BigOperators
variable {A B I : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable (S : Submonoid A) [IsLocalization S B] [Fintype I] [DecidableEq I]
theorem common_denominator (x : I → B) :
    ∃ d : S, ∃ a : I → A, ∀ i, algebraMap A B (a i) = algebraMap A B (d : A) * x i := by
  classical
  have hx : ∀ i, ∃ (a : A) (s : S), algebraMap A B a = algebraMap A B (s:A) * x i := by
    intro i
    obtain ⟨⟨a,s⟩,h⟩ := IsLocalization.surj S (x i)
    exact ⟨a,s,by simpa only [mul_comm] using h.symm⟩
  choose a s hs using hx
  let d : S := ∏ i,s i
  have hd (i : I) : s i ∣ d := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  choose t ht using hd
  refine ⟨d,fun i => a i * (t i:A),?_⟩
  intro i
  have he : (d:A) = (s i:A)*(t i:A) := congrArg Subtype.val (ht i)
  rw [map_mul,hs,he,map_mul]
  ring
#print axioms common_denominator
end GSTNativeCommonGenericDenominator
