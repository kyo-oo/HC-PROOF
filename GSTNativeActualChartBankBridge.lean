import GSTNativeFiniteLocalRelativeFill
import GSTNativeCommonSubdivisionBank

/-! Connect the owner's actual singular small-ball banks in
TopCat.of V to the actual contained simplicial subcomplex, preserving
generator, boundary, and complement inclusion. -/
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeSafeSimplicialSubcomplex GSTNativeRestrictedPrism
open GSTNativeRestrictedRationalPrism GSTNativeSimplicialChainBankLift
open GSTNativeSafeRelativePrismFill GSTNativeSafeEndpointAvoidance
open GSTNativeFiniteLocalRelativeFill GSTNativePLSimplicialCylinder GSTNativePLInterpolation
open SphereOddDegree SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
namespace GSTNativeActualChartBankBridge
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def into (V:Set E) : (SE ↥V)⟶(contained V).toFunctor :=
  (GSTNativeActualContainedIso.actualIso V).inv

def incl {C V:Set E} (h:C⊆V) : TopCat.of ↥C ⟶ TopCat.of ↥V :=
  TopCat.ofHom ⟨fun x=>⟨x.val,h x.property⟩,continuous_subtype_val.subtype_mk _⟩

theorem into_natural {C V:Set E} (h:C⊆V) :
    TopCat.toSSet.map (incl h) ≫ into V =
      into C ≫ Subfunctor.homOfLe (contained_mono h) := by
  apply NatTrans.ext
  funext a
  apply ConcreteCategory.ext_apply
  intro x
  rfl

abbrev SC (V:Set E) (n:ℕ) := singularChainGroup ℚ (TopCat.of ↥V) n
abbrev BC (V:Set E) (n:ℕ) := singularBoundary ℚ (TopCat.of ↥V) n
abbrev IC {C V:Set E} (h:C⊆V) (n:ℕ) := singularChainMap ℚ (incl h) n

abbrev toContained (V:Set E) (n:ℕ) : SC V n→ₗ[ℚ] TCh V n :=
  ((rationalChains.map (into V)).f n).hom

def containedEquiv (V:Set E) (n:ℕ) : SC V n ≃ₗ[ℚ] TCh V n :=
  (((HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).mapIso (actualTargetIso V).symm)).toLinearEquiv

theorem toContained_surj (V:Set E) (n:ℕ) : Function.Surjective (toContained V n) :=
  (containedEquiv V n).surjective

theorem toContained_inj (V:Set E) (n:ℕ) : Function.Injective (toContained V n) :=
  (containedEquiv V n).injective

theorem toContained_boundary (V:Set E) (n:ℕ) (c:SC V (n+1)) :
    toContained V n ((BC V n).hom c)=(TD V n).hom (toContained V (n+1) c) := by
  exact (congrArg (fun f=>f.hom c) ((rationalChains.map (into V)).comm (n+1) n)).symm

theorem toContained_inclusion {C V:Set E} (h:C⊆V) (n:ℕ) (c:SC C n) :
    toContained V n ((IC h n).hom c)=(TI h n).hom (toContained C n c) := by
  have hh := congrArg (fun f=>((rationalChains.map f).f n).hom c) (into_natural h)
  rw [Functor.map_comp,Functor.map_comp] at hh
  exact hh

variable {T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m:ℕ}

theorem actual_small_fits {V:Set (T×(Fin m→ℝ))} (hV:IsOpen V) {n:ℕ}
    (σ:singularSimplices (TopCat.of ↥V) n)
    (hs:IsSmallSimplex (GSTNativeSafeBallCoverBridge.safeCover hV) σ) :
    Fits V ((into V).app (Opposite.op ⦋n⦌) σ) := by
  obtain ⟨B,⟨x,r,hr,hsub,rfl⟩,hσ⟩ := hs
  refine ⟨x.val,r,hr,?_,hsub⟩
  intro w
  have hw := hσ (Set.mem_range_self w)
  exact hw

theorem small_actual_finite_bank {V:Set (T×(Fin m→ℝ))} (hV:IsOpen V) (n:ℕ)
    (c:SC V n) (hc:c∈smallChainSubmodule ℚ (TopCat.of ↥V) (GSTNativeSafeBallCoverBridge.safeCover hV) n) :
    ∃ B:Finset ((contained V).toFunctor _⦋n⦌),
      (∀ x∈B,Fits V x) ∧
      toContained V n c∈Submodule.span ℚ (gen (contained V).toFunctor n '' (B:Set _)) := by
  classical
  obtain ⟨T,hT,hcT⟩:=GSTNativeCommonSubdivisionBank.finite_small_bank _ n c hc
  choose σ hs heq using fun z:{x // x∈T}=>hT z.val z.property
  let B := Finset.univ.image (fun z:{x // x∈T}=> (into V).app (Opposite.op ⦋n⦌) (σ z))
  refine ⟨B,?_,?_⟩
  · intro x hx
    obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hx
    exact actual_small_fits hV (σ z) (hs z)
  · have hh : Submodule.span ℚ (T:Set _) ≤
        (Submodule.span ℚ (gen (contained V).toFunctor n '' (B:Set _))).comap (toContained V n) := by
      apply Submodule.span_le.mpr
      intro z hz
      let i:{x // x∈T}:=⟨z,hz⟩
      change toContained V n z ∈ Submodule.span ℚ (gen (contained V).toFunctor n '' (B:Set _))
      have hz' := heq i
      change chainGenerator ℚ (TopCat.of ↥V) n (σ i)=z at hz'
      rw [←hz']
      have he : toContained V n (chainGenerator ℚ (TopCat.of ↥V) n (σ i)) =
          gen (contained V).toFunctor n ((into V).app (Opposite.op ⦋n⦌) (σ i)) := gen_map (into V) n (σ i)
      rw [he]
      exact Submodule.subset_span ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
    exact hh hcT

#print axioms into_natural
#print axioms toContained_surj
#print axioms toContained_inj
#print axioms actual_small_fits
#print axioms small_actual_finite_bank
end GSTNativeActualChartBankBridge
