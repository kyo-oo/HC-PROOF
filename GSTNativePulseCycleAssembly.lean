import GSTNativeSheafLocalJacobian
import GSTNativeCoherentBankPulse
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.RingTheory.Length

/-! Exact actual finite-grade cycle assembly for a global Jacobian ideal.
The supplied closed support screen is used to derive zero coefficients at
every off-bank prime; no artificial off-bank coefficient assumption. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace GSTNativePulseCycleAssembly
universe u
attribute [local instance] Classical.decEq Classical.propDecidable
variable {X : Scheme.{u}}

def localizedLength (I : X.IdealSheafData) (U : X.affineOpens)
    (P : PrimeSpectrum Γ(X,U.1)) : ℕ∞ :=
  Module.length (Localization.AtPrime P.asIdeal)
    (Localization.AtPrime P.asIdeal ⧸
      (I.ideal U).map (algebraMap _ (Localization.AtPrime P.asIdeal)))

theorem localizedLength_off_support (I : X.IdealSheafData) (U : X.affineOpens)
    (P : PrimeSpectrum Γ(X,U.1)) (h : U.2.fromSpec P ∉ I.support) :
    localizedLength I U P = 0 := by
  have hx : U.2.fromSpec P ∈ U.1 := by
    change U.2.fromSpec P ∈ (U.1 : Set X)
    rw [← U.2.range_fromSpec]
    exact ⟨P,rfl⟩
  have hle : ¬ I.ideal U ≤ P.asIdeal := by
    intro hle
    apply h
    apply (I.mem_support_iff_of_mem hx).2
    change P ∈ U.2.fromSpec ⁻¹' X.zeroLocus (U:=U.1) (I.ideal U)
    rw [U.2.fromSpec_preimage_zeroLocus]
    exact hle
  unfold localizedLength
  rw [IsLocalization.AtPrime.map_eq_top_of_not_le _ hle]
  exact Module.length_eq_zero

theorem grade_mem_bank_of_support (I : X.IdealSheafData) (p : ℕ)
    (S : Finset X) (hgrade : ∀ x ∈ S, Order.coheight x = p)
    (hsupport : (I.support : Set X) ⊆ ⋃ x ∈ S, closure ({x} : Set X))
    (x : X) (hx : Order.coheight x = p) (h : x ∈ I.support) : x ∈ S := by
  have h' := hsupport h
  simp only [Set.mem_iUnion] at h'
  obtain ⟨y,hy,hxy⟩ := h'
  rwa [GSTNativeCoherentIdealPulse.eq_of_same_grade_mem_closure X p y x (hgrade y hy) hx hxy]

def bankCycle (S : Finset X) (m : X → ℚ) : AlgebraicCycle X ℚ :=
  ∑ x ∈ S, Function.locallyFinsuppWithin.single x (m x)

theorem bankCycle_apply (S : Finset X) (m : X → ℚ) (x : X) :
    bankCycle S m x = if x ∈ S then m x else 0 := by
  classical
  simp [bankCycle, Function.locallyFinsuppWithin.single_apply]

theorem bankCycle_codimension (S : Finset X) (p : ℕ)
    (hgrade : ∀ x ∈ S, Order.coheight x = p) (m : X → ℚ) :
    (bankCycle S m).support ⊆ {x : X | Order.coheight x = p} := by
  intro x hx
  apply hgrade x
  by_contra h
  exact hx (by simp [bankCycle_apply,h])
end GSTNativePulseCycleAssembly

namespace GSTNativePulseCycleAssembly
open AlgebraicGeometry CategoryTheory
universe u
attribute [local instance] Classical.decEq Classical.propDecidable
variable {X : Scheme.{u}}

/-- The actual germ ideals of a coherent ideal sheaf agree across any
two affine charts, even when their intersection is not affine. -/
theorem germ_ideal_agree (I : X.IdealSheafData) (U V : X.affineOpens)
    (x : X) (hx : x ∈ U.1) (hy : x ∈ V.1) :
    (I.ideal U).map (X.presheaf.germ U.1 x hx).hom =
      (I.ideal V).map (X.presheaf.germ V.1 x hy).hom := by
  obtain ⟨W,hW,hw,hWV⟩ := exists_isAffineOpen_mem_and_subset
    (U := U.1 ⊓ V.1) (x:=x) ⟨hx,hy⟩
  let A : X.affineOpens := ⟨W,hW⟩
  have hAU : A ≤ U := hWV.trans inf_le_left
  have hAV : A ≤ V := hWV.trans inf_le_right
  calc
    _ = (I.ideal A).map (X.presheaf.germ A.1 x hw).hom := by
      rw [← I.map_ideal hAU, Ideal.map_map]
      congr 1
      exact congrArg CommRingCat.Hom.hom (X.presheaf.germ_res (homOfLE hAU) x hw).symm
    _ = _ := by
      rw [← I.map_ideal hAV, Ideal.map_map]
      congr 1
      exact congrArg CommRingCat.Hom.hom (X.presheaf.germ_res (homOfLE hAV) x hw)

def stalkIdeal (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) := by
  have h : ∃ U : X.affineOpens, x ∈ U.1 := by
    obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
      (U:= ⊤) (x:=x) (by simp)
    exact ⟨⟨U,hU⟩,hx⟩
  exact (I.ideal h.choose).map (X.presheaf.germ h.choose.1 x h.choose_spec).hom

theorem stalkIdeal_eq (I : X.IdealSheafData) (U : X.affineOpens) (x : X)
    (hx : x ∈ U.1) : stalkIdeal I x = (I.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
  unfold stalkIdeal
  apply germ_ideal_agree

theorem length_ideal_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (J : Ideal R) :
    Module.length R (R ⧸ J) = Module.length S (S ⧸ J.map e.toRingHom) := by
  letI : RingHomInvPair e.toRingHom e.symm.toRingHom := ⟨by ext x; simp, by ext x; simp⟩
  letI : RingHomInvPair e.symm.toRingHom e.toRingHom := ⟨by ext x; simp, by ext x; simp⟩
  let E : R ≃ₛₗ[e.toRingHom] S :=
    { e.toAddEquiv with
      map_smul' := fun r x => by simp [smul_eq_mul] }
  have hJ : Submodule.orderIsoMapComap E J = J.map e.toRingHom := by
    ext y
    change y ∈ Submodule.map (E : R →ₛₗ[e.toRingHom] S) J ↔ y ∈ Ideal.map e.toRingHom J
    rw [Submodule.mem_map, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    rfl
  rw [Module.length_quotient, Module.length_quotient, ← hJ]
  exact (Order.coheight_orderIso (Submodule.orderIsoMapComap E) J).symm

def stalkLength (I : X.IdealSheafData) (x : X) : ℕ∞ :=
  Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ stalkIdeal I x)

theorem stalkLength_eq_localizedLength (I : X.IdealSheafData) (U : X.affineOpens)
    (P : PrimeSpectrum Γ(X,U.1)) :
    stalkLength I (U.2.fromSpec P) = localizedLength I U P := by
  let x := U.2.fromSpec P
  have hx : x ∈ U.1 := by
    change x ∈ (U.1 : Set X)
    rw [← U.2.range_fromSpec]
    exact ⟨P,rfl⟩
  letI : Algebra Γ(X,U.1) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x,hx⟩
  letI : IsLocalization.AtPrime (X.presheaf.stalk x) P.asIdeal :=
    U.2.isLocalization_stalk' P hx
  let e := IsLocalization.algEquiv P.asIdeal.primeCompl
    (Localization.AtPrime P.asIdeal) (X.presheaf.stalk x)
  unfold stalkLength localizedLength
  have he : e.toRingEquiv.toRingHom.comp (algebraMap Γ(X,U.1) (Localization.AtPrime P.asIdeal)) =
      (X.presheaf.germ U.1 x hx).hom := by
    ext z
    exact e.commutes z
  rw [length_ideal_equiv e.toRingEquiv, stalkIdeal_eq I U x hx, Ideal.map_map, he]

end GSTNativePulseCycleAssembly

namespace GSTNativePulseCycleAssembly
open AlgebraicGeometry CategoryTheory
universe u
attribute [local instance] Classical.decEq Classical.propDecidable
variable {X : Scheme.{u}}

theorem stalkLength_off_support (I : X.IdealSheafData) (x : X)
    (h : x ∉ I.support) : stalkLength I x = 0 := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (U:= ⊤) (x:=x) (by simp)
  let V : X.affineOpens := ⟨U,hU⟩
  let P := hU.primeIdealOf ⟨x,hx⟩
  have he : V.2.fromSpec P = x := hU.fromSpec_primeIdealOf ⟨x,hx⟩
  rw [← he, stalkLength_eq_localizedLength]
  exact localizedLength_off_support I V P (he ▸ h)

/-- The actual globally defined cycle from the original-X ideal sheaf,
measured with local-ring module length. -/
def pulseCycle (I : X.IdealSheafData) (S : Finset X) : AlgebraicCycle X ℚ :=
  bankCycle S (fun x => (stalkLength I x).toNat)

theorem pulseCycle_exact (I : X.IdealSheafData) (p : ℕ) (S : Finset X)
    (hgrade : ∀ x ∈ S, Order.coheight x = p)
    (hsupport : (I.support : Set X) ⊆ ⋃ x ∈ S, closure ({x} : Set X))
    (hfinite : ∀ x ∈ S, stalkLength I x ≠ ⊤) :
    (pulseCycle I S).support ⊆ {x : X | Order.coheight x = p} ∧
    ∀ x, Order.coheight x = p →
      stalkLength I x ≠ ⊤ ∧ (pulseCycle I S) x = (stalkLength I x).toNat := by
  refine ⟨bankCycle_codimension S p hgrade _,?_⟩
  intro x hx
  by_cases h : x ∈ S
  · refine ⟨hfinite x h, ?_⟩
    simp [pulseCycle,bankCycle_apply,h]
  · have hz : stalkLength I x = 0 := stalkLength_off_support I x
      (fun hmem => h (grade_mem_bank_of_support I p S hgrade hsupport x hx hmem))
    refine ⟨by simp [hz], ?_⟩
    simp [pulseCycle,bankCycle_apply,h,hz]

/-- All actual coheight-p points are accounted for: a screened baseline
and its single switched sample differ by one genuine native atom. -/
theorem pulseCycle_difference (I J : X.IdealSheafData) (p : ℕ)
    (S : Finset X) (w : X) (hw : w ∈ S)
    (hgrade : ∀ x ∈ S, Order.coheight x = p)
    (hI : (I.support : Set X) ⊆ ⋃ x ∈ S, closure ({x} : Set X))
    (hJ : (J.support : Set X) ⊆ ⋃ x ∈ S, closure ({x} : Set X))
    (hbase : ∀ x ∈ S, stalkLength I x = 1)
    (hswitch : ∀ x ∈ S, stalkLength J x = if x = w then 2 else 1) :
    pulseCycle J S - pulseCycle I S =
      Function.locallyFinsuppWithin.single w (1 : ℚ) := by
  ext x
  change pulseCycle J S x - pulseCycle I S x =
    Function.locallyFinsuppWithin.single w (1 : ℚ) x
  by_cases hx : x ∈ S
  · by_cases he : x = w
    · subst x
      norm_num [pulseCycle,bankCycle_apply,hw,hbase w hw,hswitch w hw]
    · simp [pulseCycle,bankCycle_apply,hx,hbase x hx,hswitch x hx,he]
  · have hn : x ≠ w := fun h => hx (h ▸ hw)
    simp [pulseCycle,bankCycle_apply,hx,hn]

open GSTNativeLinearAxisJacobianSheaf GSTNativeJacobianSmoothGlue in
open GSTNativeProjectiveOverlapJacobian GSTNativeSheafLocalJacobian in
open MvPolynomial in
attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The actual global homogeneous Jacobian sample has its canonical
stalk length equal to the intrinsic localized Jacobian length. -/
theorem homogeneous_stalkLength {K σ : Type u} [CommRing K] [X.IsSeparated]
    {L : Type*} [Finite L]
    (e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
    (a : L → MvPolynomial σ K) (ha : ∀ j, (a j).IsHomogeneous 1)
    (g : X ⟶ Spec (.of K)) [Smooth g]
    (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n)
    (i : L) (P : PrimeSpectrum Γ(X,(chart e a ha i).1)) :
    letI : Algebra K Γ(X,(chart e a ha i).1) := sectionAlgebra (baseScalar g) (chart e a ha i).1
    stalkLength (nativeJacobianSheaf e a ha g n f hf) ((chart e a ha i).2.fromSpec P) =
      Module.length (Localization.AtPrime P.asIdeal)
        ((Localization.AtPrime P.asIdeal) ⧸
          intrinsicJacobian (K:=K)
            (algebraMap Γ(X,(chart e a ha i).1) (Localization.AtPrime P.asIdeal)
              (localSection e a ha i n f hf))) := by
  rw [stalkLength_eq_localizedLength]
  unfold localizedLength
  rw [localize_actual_linear_axis_sheaf e a ha g n f hf i P.asIdeal]

end GSTNativePulseCycleAssembly
#print axioms GSTNativePulseCycleAssembly.stalkLength_eq_localizedLength
#print axioms GSTNativePulseCycleAssembly.pulseCycle_exact
#print axioms GSTNativePulseCycleAssembly.pulseCycle_difference
#print axioms GSTNativePulseCycleAssembly.homogeneous_stalkLength
