import GSTNativeFiniteEndpointBank
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeSafeSimplicialSubcomplex GSTNativeRestrictedPrism
open GSTNativeRestrictedRationalPrism GSTNativeSimplicialChainBankLift
open GSTNativeSafeRelativePrismFill GSTNativeChainSubcomplexInjectivity
open GSTNativePLSimplicialCylinder GSTNativePLInterpolation
noncomputable section
namespace GSTNativeExactSafeBankLift
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Selected safe generator bank, retaining the actual original
contained simplex, not the whole safe subcomplex. -/
def selected (V:Set E) (a:E) (n:ℕ) (B:Set ((contained V).toFunctor _⦋n⦌)) :
    Set ((safe V a).toFunctor _⦋n⦌) :=
  {x | (start V a).app (Opposite.op ⦋n⦌) x∈B}

theorem lift_selected (V:Set E) (a:E) (n:ℕ)
    (B:Set ((contained V).toFunctor _⦋n⦌))
    (hsafe:∀ x∈B,x.val∈(safe V a).obj (Opposite.op ⦋n⦌))
    (c:TCh V n) (hc:c∈Submodule.span ℚ (gen (contained V).toFunctor n '' B)) :
    ∃ b∈Submodule.span ℚ (gen (safe V a).toFunctor n '' selected V a n B),
      (startMap V a n).hom b=c := by
  let f := (startMap V a n).hom
  let S := Submodule.span ℚ (gen (safe V a).toFunctor n '' selected V a n B)
  have h : Submodule.span ℚ (gen (contained V).toFunctor n '' B)≤S.map f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    let y:(safe V a).toFunctor _⦋n⦌ := ⟨x.val,hsafe x hx⟩
    have hy:(start V a).app (Opposite.op ⦋n⦌) y=x := Subtype.ext rfl
    have hs:y∈selected V a n B := by change (start V a).app (Opposite.op ⦋n⦌) y∈B; rwa [hy]
    refine ⟨gen (safe V a).toFunctor n y,Submodule.subset_span ⟨y,hs,rfl⟩,?_⟩
    change ((rationalChains.map (start V a)).f n).hom (gen (safe V a).toFunctor n y)=gen (contained V).toFunctor n x
    rw [gen_map,hy]
  exact h hc

theorem start_injective (V:Set E) (a:E) (n:ℕ) : Function.Injective (startMap V a n).hom :=
  nested_inclusion_injective (safe_le_contained V a) n

theorem start_natural {C V:Set E} (h:C⊆V) (a:E) :
    start C a ≫ Subfunctor.homOfLe (contained_mono h) =
      Subfunctor.homOfLe (safe_mono h a) ≫ start V a := by
  apply (cancel_mono (contained V).ι).mp
  unfold start
  rw [Category.assoc,Subfunctor.homOfLe_ι,Subfunctor.homOfLe_ι,
    Category.assoc,Subfunctor.homOfLe_ι,Subfunctor.homOfLe_ι]

/-- An actual boundary relation between the selected lifted chain and
the selected complement chain is recovered by injectivity of start. -/
theorem lift_boundary {C V:Set E} (h:C⊆V) (a:E) (n:ℕ)
    (c:TCh V (n+1)) (η:TCh C n)
    (b:SCh V a (n+1)) (e:SCh C a n)
    (hb:(startMap V a (n+1)).hom b=c) (he:(startMap C a n).hom e=η)
    (hbd:(TD V n).hom c=(TI h n).hom η) :
    (SD V a n).hom b=(SI h a n).hom e := by
  apply start_injective V a n
  have hd := congrArg (fun f => f.hom b) ((rationalChains.map (start V a)).comm (n+1) n)
  change (TD V n).hom ((startMap V a (n+1)).hom b) =
    (startMap V a n).hom ((SD V a n).hom b) at hd
  have hh := congrArg (fun z => ((rationalChains.map z).f n).hom e) (start_natural h a)
  rw [Functor.map_comp,Functor.map_comp] at hh
  change (TI h n).hom ((startMap C a n).hom e) =
    (startMap V a n).hom ((SI h a n).hom e) at hh
  rw [←hd,←hh,hb,he,hbd]

#print axioms lift_selected
#print axioms lift_boundary
end GSTNativeExactSafeBankLift
