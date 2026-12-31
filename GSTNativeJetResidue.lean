import GSTNativeJetNilpotence
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.Nilpotent.Basic
open scoped BigOperators
noncomputable section
namespace GSTNativeJetResidue
open GSTNativeFiniteJetQuotient GSTNativeJetNilpotence MvPolynomial
variable {σ K:Type*} [Field K]

theorem jetIdeal_zero :
    jetIdeal (σ:=σ) (K:=K) 0=RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K→+*K) := by
  ext p
  constructor
  · intro hp
    exact RingHom.mem_ker.mpr (hp 0 (by simp))
  · intro hp a ha
    have ha0 : a=0 := (Finsupp.degree_eq_zero_iff a).mp (show a.degree=0 from Nat.eq_zero_of_le_zero ha)
    subst a
    change MvPolynomial.constantCoeff p=0 at hp
    exact hp

def read0 (D:ℕ) : MvPolynomial σ K ⧸ jetIdeal D →+* K :=
  Ideal.Quotient.lift _ MvPolynomial.constantCoeff (fun p hp => hp 0 (by simp))

@[simp] theorem read0_jetMap (D:ℕ) (p:MvPolynomial σ K) : read0 D (jetMap D p)=MvPolynomial.constantCoeff p := rfl

theorem residual_eq_ker (D:ℕ) : GSTNativeJetNilpotence.residual (σ:=σ) (K:=K) D=RingHom.ker (read0 D) := by
  apply le_antisymm
  · unfold GSTNativeJetNilpotence.residual
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    exact RingHom.mem_ker.mpr (hp 0 (by simp))
  · intro z hz
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    apply Ideal.mem_map_of_mem
    rw [jetIdeal_zero]
    exact hz

theorem unit_of_residue_nonzero (D:ℕ) (z:MvPolynomial σ K ⧸ jetIdeal D) (hz:read0 D z≠0) : IsUnit z := by
  let u : MvPolynomial σ K ⧸ jetIdeal D := jetMap D (MvPolynomial.C (read0 D z))
  let r := z-u
  have hu : IsUnit u := (isUnit_iff_ne_zero.mpr hz).map ((jetMap D).comp MvPolynomial.C)
  have hr : r∈GSTNativeJetNilpotence.residual D := by
    rw [residual_eq_ker]
    apply RingHom.mem_ker.mpr
    simp [r,u]
  have hn : IsNilpotent r := ⟨D+1,by
    have h := Ideal.pow_mem_pow hr (D+1)
    rw [residual_nilpotent] at h
    simpa using h⟩
  have h := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  convert h using 1 <;> simp [r,u]

#print axioms jetIdeal_zero
#print axioms residual_eq_ker
#print axioms unit_of_residue_nonzero
end GSTNativeJetResidue
