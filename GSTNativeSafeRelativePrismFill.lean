import GSTNativeRationalPrismNaturality
import GSTNativeChainSubcomplexInjectivity

/-! Actual relative chain filling on the genuine shifted chart
subcomplex. The endpoint must land in the actual complement; the
proved prism naturality pays the boundary in that same complement. -/
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeSafeSimplicialSubcomplex GSTNativeRestrictedPrism
open GSTNativeRestrictedRationalPrism GSTNativeRationalPrismNaturality
noncomputable section
namespace GSTNativeSafeRelativePrismFill
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev SCh (V:Set E) (shift:E) (n:ℕ) := (rationalChains.obj (safe V shift).toFunctor).X n
abbrev TCh (V:Set E) (n:ℕ) := (rationalChains.obj (contained V).toFunctor).X n
abbrev SD (V:Set E) (shift:E) (n:ℕ) := (rationalChains.obj (safe V shift).toFunctor).d (n+1) n
abbrev TD (V:Set E) (n:ℕ) := (rationalChains.obj (contained V).toFunctor).d (n+1) n
abbrev SI {C V:Set E} (h:C⊆V) (shift:E) (n:ℕ) :=
  (rationalChains.map (Subfunctor.homOfLe (safe_mono h shift))).f n
abbrev TI {C V:Set E} (h:C⊆V) (n:ℕ) :=
  (rationalChains.map (Subfunctor.homOfLe (contained_mono h))).f n
abbrev P (V:Set E) (shift:E) (n:ℕ) := (rationalPrism V shift).hom n (n+1)
abbrev startMap (V:Set E) (shift:E) (n:ℕ) := (rationalChains.map (start V shift)).f n
abbrev finishMap (V:Set E) (shift:E) (n:ℕ) := (rationalChains.map (finish V shift)).f n

theorem homotopy_formula (V:Set E) (a:E) (n:ℕ) (c:SCh V a (n+1)) :
    (startMap V a (n+1)).hom c =
    (P V a n).hom ((SD V a n).hom c) +
      (TD V (n+1)).hom ((P V a (n+1)).hom c) +
      (finishMap V a (n+1)).hom c := by
  have he := (rationalPrism V a).comm (n+1)
  rw [dNext_eq _ (by simp : (ComplexShape.down ℕ).Rel (n+1) n),
      prevD_eq _ (by simp : (ComplexShape.down ℕ).Rel (n+2) (n+1))] at he
  exact congrArg (fun f => f.hom c) he

theorem safe_relative_fill {C V:Set E} (h:C⊆V) (a:E) (n:ℕ)
    (c:SCh V a (n+1)) (η:SCh C a n)
    (hbd:(SD V a n).hom c=(SI h a n).hom η)
    (l:TCh C (n+1)) (hfinish:(finishMap V a (n+1)).hom c=(TI h (n+1)).hom l) :
    (startMap V a (n+1)).hom c =
      (TD V (n+1)).hom ((P V a (n+1)).hom c)+(TI h (n+1)).hom ((P C a n).hom η+l) := by
  rw [homotopy_formula V a n c,hbd,hfinish]
  have hn := congrArg (fun f => f.hom η) (chart_prism_natural h a n)
  change (TI h (n+1)).hom ((P C a n).hom η)=(P V a n).hom ((SI h a n).hom η) at hn
  rw [←hn,map_add]
  abel

theorem safe_relative_fill_zero {C V:Set E} (h:C⊆V) (a:E)
    (c:SCh V a 0) (l:TCh C 0) (hfinish:(finishMap V a 0).hom c=(TI h 0).hom l) :
    (startMap V a 0).hom c=(TD V 0).hom ((P V a 0).hom c)+(TI h 0).hom l := by
  have he := (rationalPrism V a).comm 0
  rw [dNext_eq_zero _ 0 (by simp),zero_add,prevD_eq _ (by simp : (ComplexShape.down ℕ).Rel 1 0)] at he
  have hh := congrArg (fun f => f.hom c) he
  change (startMap V a 0).hom c=(TD V 0).hom ((P V a 0).hom c)+(finishMap V a 0).hom c at hh
  rw [hh,hfinish]

#print axioms homotopy_formula
#print axioms safe_relative_fill
#print axioms safe_relative_fill_zero
end GSTNativeSafeRelativePrismFill
