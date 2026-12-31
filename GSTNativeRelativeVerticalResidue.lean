import GSTNativeRelativeVertical
import GSTNativeCombinedTangentRows

/-! The actual full relative parameter Jacobian quotient is the
residue field at the marked prime. The independent native residue
transcendence supply makes this unconditional within its dimension
bound. -/
noncomputable section
namespace GSTNativeRelativeVerticalResidue
open GSTNativeRelativeVertical GSTNativeCombinedTangentRows GSTNativeJacobianPulse
open MvPolynomial IsLocalRing
attribute [local instance] MvPolynomial.algebraMvPolynomial Classical.decEq
universe u
variable {K R : Type u} [Field K] [CharZero K] [CommRing R] [Algebra K R] [IsLocalRing R]
variable {σ : Type*}

def originRead : MvPolynomial σ R →+* ResidueField R :=
  (residue R).comp MvPolynomial.constantCoeff

theorem originRead_surjective : Function.Surjective (originRead (R:=R) (σ:=σ)) := by
  intro y
  obtain ⟨r,hr⟩:=residue_surjective (R:=R) y
  refine ⟨C r,?_⟩
  simpa [originRead] using hr

theorem origin_kernel : RingHom.ker (originRead (R:=R) (σ:=σ)) =
    (maximalIdeal R).map (C (σ:=σ)) ⊔ idealOfVars σ R := by
  let M:Ideal (MvPolynomial σ R):=(maximalIdeal R).map C
  let U:=idealOfVars σ R
  let q:=originRead (R:=R) (σ:=σ)
  apply le_antisymm
  · intro p hp
    have hq : q p=0:=hp
    have hm : constantCoeff p ∈ maximalIdeal R := (residue_eq_zero_iff _).mp hq
    have hM : C (constantCoeff p)∈M := Ideal.mem_map_of_mem C hm
    have hU : p-C (constantCoeff p)∈U := by
      unfold U
      rw [←pow_one (idealOfVars σ R),mem_pow_idealOfVars_iff']
      intro s hs
      have hz:s=0:=(Finsupp.degree_eq_zero_iff s).mp (Nat.lt_one_iff.mp hs)
      subst s
      simp [constantCoeff_eq]
    have h₁ : C (constantCoeff p)∈M⊔U := (show M≤M⊔U from le_sup_left) hM
    have h₂ : p-C (constantCoeff p)∈M⊔U := (show U≤M⊔U from le_sup_right) hU
    have hv: (p-C (constantCoeff p))+C (constantCoeff p)∈M⊔U:=(M⊔U).add_mem h₂ h₁
    simpa using hv
  · apply sup_le
    · apply Ideal.map_le_iff_le_comap.mpr
      intro r hr
      change q (C r)=0
      change (residue R).comp MvPolynomial.constantCoeff (C r)=0
      simp [constantCoeff_C,(residue_eq_zero_iff _).mpr hr]
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change q (X i)=0
      simp [q,originRead]

def origin_quotient : (MvPolynomial σ R ⧸ ((maximalIdeal R).map (C (σ:=σ)) ⊔ idealOfVars σ R)) ≃+* ResidueField R := by
  rw [←origin_kernel]
  exact RingHom.quotientKerEquivOfSurjective (originRead_surjective (R:=R) (σ:=σ))

theorem actual_relative_vertical_origin [IsNoetherianRing R] [Algebra.EssFiniteType K R] [Algebra.FormallySmooth K R]
    (r:ℕ) (hr:(r:Cardinal.{u}) ≤ Algebra.trdeg K (ResidueField R)) :
    ∃ (z:Fin (Module.finrank (ResidueField R) (CotangentSpace R))→R) (y:Fin r→R),
      let P := relPotential z y
      let J := jacIdeal P (fun D:Derivation (MvPolynomial (Option (Fin r)) K)
        (MvPolynomial (Option (Fin r)) R) (MvPolynomial (Option (Fin r)) R)=>D P)
      J=(maximalIdeal R).map C ⊔ idealOfVars (Option (Fin r)) R ∧
      Nonempty ((MvPolynomial (Option (Fin r)) R ⧸ J) ≃+* ResidueField R) := by
  obtain ⟨z,y,d,e,hz,hd,hdy,hex,he⟩:=native_actual_combined_rows (K:=K) (R:=R) r hr
  have hj := relative_vertical_ideal z y d e hz hd hdy hex he
  refine ⟨z,y,hj,?_⟩
  rw [hj]
  exact ⟨origin_quotient⟩

#print axioms origin_kernel
#print axioms actual_relative_vertical_origin
end GSTNativeRelativeVerticalResidue
