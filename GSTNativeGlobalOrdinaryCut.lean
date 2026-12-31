import GSTNativeAugmentedAxisCover
import GSTNativeActualPrimeBank

/-! Genuine ordinary homogeneous cut ideals on the prescribed original
projective scheme. These are the ideals of the normalized equations
themselves, not their Jacobian ideals or a radical support surrogate. -/
noncomputable section
namespace GSTNativeGlobalOrdinaryCut
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeLinearAxisChart GSTNativeLinearAxisJacobianSheaf
open GSTNativeJacobianSheafGlue GSTNativeJacobianSmoothGlue
open GSTNativeAugmentedAxisCover GSTNativeActualPrimeBank
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ K : Type u} [CommRing K] {Y : Scheme.{u}} [Y.IsSeparated]
variable (e : Y ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
variable {J : Type*} [Finite J] (a : J → MvPolynomial σ K)
  (ha : ∀ i, (a i).IsHomogeneous 1)
variable {ι : Type*} (n : ℕ) (F : ι → MvPolynomial σ K)
  (hF : ∀ k, (F k).IsHomogeneous n)

def localCut (i : J) : Ideal Γ(Y,(chart e a ha i).1) :=
  Ideal.span (Set.range fun k => localSection e a ha i n (F k) (hF k))

def ordinaryCut : Y.IdealSheafData :=
  glued (chart e a ha) (localCut e a ha n F hF)

theorem ordinary_compat (i j : J) :
    (localCut e a ha n F hF i).map
        (fromRight (chart e a ha j) (chart e a ha i)) =
    (localCut e a ha n F hF j).map
        (fromLeft (chart e a ha j) (chart e a ha i)) := by
  unfold localCut
  rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨k,rfl⟩
    obtain ⟨u,v,hu,he⟩ := actual_transition e a ha n (F k) (hF k) i j
    change fromRight (chart e a ha j) (chart e a ha i) _ ∈ _
    rw [he]
    exact (Ideal.span _).mul_mem_left _
      (Ideal.subset_span ⟨k,rfl⟩)
  · rintro _ ⟨k,rfl⟩
    obtain ⟨u,v,hu,he⟩ := actual_transition e a ha n (F k) (hF k) i j
    change fromLeft (chart e a ha j) (chart e a ha i) _ ∈ _
    have h' : v * fromRight (chart e a ha j) (chart e a ha i)
        (localSection e a ha i n (F k) (hF k)) =
        fromLeft (chart e a ha j) (chart e a ha i)
          (localSection e a ha j n (F k) (hF k)) := by
      rw [he, ← mul_assoc, mul_comm v u, hu, one_mul]
    rw [← h']
    exact (Ideal.span _).mul_mem_left _
      (Ideal.subset_span ⟨k,rfl⟩)

theorem ordinaryCut_ideal (i : J) :
    (ordinaryCut e a ha n F hF).ideal (chart e a ha i) =
      localCut e a ha n F hF i := by
  haveI : ∀ j, IsAffineHom (chart e a ha j).1.ι :=
    fun j => affineInclusion (chart e a ha j)
  exact glued_ideal _ _ (ordinary_compat e a ha n F hF) i

theorem ordinaryCut_support (i : J) (x : Y) (hx : x ∈ (chart e a ha i).1) :
    x ∈ (ordinaryCut e a ha n F hF).support ↔
      x ∈ Y.zeroLocus (U := (chart e a ha i).1) (localCut e a ha n F hF i) := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx,
    ordinaryCut_ideal e a ha n F hF]

theorem ordinaryCut_closed :
    IsClosed ((ordinaryCut e a ha n F hF).support : Set Y) :=
  (ordinaryCut e a ha n F hF).support.isClosed


/-- The global ordinary homogeneous locus has the exact chart-prime test;
this is containment in the true local ideal, not a radical replacement. -/
theorem ordinaryCut_prime_iff (i : J) (x : (chart e a ha i).1) :
    (x : Y) ∈ (ordinaryCut e a ha n F hF).support ↔
      localCut e a ha n F hF i ≤ chartPrime (chart e a ha i).2 x := by
  rw [ordinaryCut_support e a ha n F hF i x x.2]
  let hU := (chart e a ha i).2
  rw [← hU.fromSpec_primeIdealOf x]
  change hU.primeIdealOf x ∈ hU.fromSpec ⁻¹' Y.zeroLocus _ ↔ _
  rw [hU.fromSpec_preimage_zeroLocus]
  rfl

/-- A minimal prime in any containing chart is a genuine global
irreducible-component generic point of the ordinary-cut sheaf support. -/
theorem ordinaryCut_generic_of_minimal (i : J) (x : (chart e a ha i).1)
    (hmin : chartPrime (chart e a ha i).2 x ∈
      (localCut e a ha n F hF i).minimalPrimes) :
    ∃ hx : (x : Y) ∈ (ordinaryCut e a ha n F hF).support,
      (⟨(x : Y),hx⟩ : (ordinaryCut e a ha n F hF).support) ∈
        genericPoints ((ordinaryCut e a ha n F hF).support : Set Y) := by
  let U := (chart e a ha i).1
  let hU := (chart e a ha i).2
  let S := ((ordinaryCut e a ha n F hF).support : Set Y)
  have hx : (x : Y) ∈ S := (ordinaryCut_prime_iff e a ha n F hF i x).mpr hmin.1.2
  letI : QuasiSober S := (ordinaryCut_closed e a ha n F hF).isClosedEmbedding_subtypeVal.quasiSober
  let x' : S := ⟨x,hx⟩
  let C : irreducibleComponents S :=
    ⟨irreducibleComponent x', irreducibleComponent_mem_irreducibleComponents x'⟩
  let y : genericPoints S := genericPoints.ofComponent C
  have hsp : ((y : S) : Y) ⤳ (x : Y) := by
    have h : (y : S) ⤳ x' :=
      (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
    exact (subtype_specializes_iff (y : S) x').mp h
  let yU : U := ⟨(y : S),hsp.mem_open U.2 x.2⟩
  have hle : chartPrime hU yU ≤ chartPrime hU x := by
    have hsp' : yU ⤳ x := (subtype_specializes_iff yU x).mpr hsp
    exact (PrimeSpectrum.le_iff_specializes (hU.primeIdealOf yU)
      (hU.primeIdealOf x)).mpr (hsp'.map hU.isoSpec.hom.continuous)
  have hyJ : localCut e a ha n F hF i ≤ chartPrime hU yU :=
    (ordinaryCut_prime_iff e a ha n F hF i yU).mp (y : S).2
  have heq : chartPrime hU yU = chartPrime hU x :=
    le_antisymm hle (hmin.2 ⟨(hU.primeIdealOf yU).isPrime,hyJ⟩ hle)
  have hxy : yU = x := chartPrime_injective hU heq
  have hxy' : (y : S) = x' := Subtype.ext (congrArg (fun z : U => (z : Y)) hxy)
  refine ⟨hx,?_⟩
  change x' ∈ genericPoints S
  exact hxy' ▸ y.2

#print axioms ordinaryCut_generic_of_minimal

#print axioms ordinaryCut_ideal
#print axioms ordinaryCut_support
end GSTNativeGlobalOrdinaryCut
