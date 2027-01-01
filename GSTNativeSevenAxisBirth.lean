import GSTNativeMultiaxisSupportField

/-! A seven-axis native creation/survival pulse, on original X. The atom
is geometrically absent on every proper face and geometrically measured
with length one at the full corner, with no extra support at any of the
128 corners. The sevenfold alternating pulse equals the actual atom.
No prescribed Hodge-direction class visibility is assumed or asserted. -/
noncomputable section
namespace GSTNativeSevenAxisBirth
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeMultiaxisSupportField GSTNativePulseCycleAssembly
open GSTNativeLinearAxisJacobianSheaf GSTNativeAugmentedAxisCover
open GSTNativeProjectiveScalar GSTNativeLinearAxisChart
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
variable {K σ : Type} [Field K] [CharZero K] [Infinite K] [Fintype σ]
variable {X : Scheme.{0}} [X.IsSeparated]
variable {e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))} [IsClosedImmersion e]
variable {g : X ⟶ Spec (.of K)} [Smooth g]

def top : Corners 7 := fun _=>true
def centerMask (x:X) (b:Corners 7) : Finset X := if b=top then {x} else ∅
def signed (b:Corners 7) (Z:AlgebraicCycle X ℚ) : AlgebraicCycle X ℚ :=
  if Even ((Finset.univ.filter (fun i:Fin 7=>b i=false)).card) then Z else -Z

theorem signed_top (Z:AlgebraicCycle X ℚ) : signed top Z=Z := by simp [signed,top]

theorem actual_seven_axis_birth [IsAlgClosed K] [Uncountable K]
    (x:X) (p:Nat) (hp:0<p) (hx:Order.coheight x=p)
    (hover:e≫projectiveBase=g) :
    ∃ (ell:MvPolynomial σ K) (hell:ell.IsHomogeneous 1) (N:Nat)
      (Q:Corners 7→MvPolynomial σ K) (hQ:∀ j,(Q j).IsHomogeneous N),
      let I := fun j:Corners 7=>nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N (phaseField Q (phase j)) (phaseField_hom Q N hQ _)
      let Z := fun j:Corners 7=>pulseCycle (I j) (centerMask x j)
      ((I top).support:Set X)=closure ({x}:Set X) ∧
      stalkLength (I top) x=1 ∧
      (∀ j,j≠top→((I j).support:Set X)=∅ ∧ Z j=0) ∧
      (∀ j y,Order.coheight y=p→stalkLength (I j) y≠⊤ ∧ Z j y=(stalkLength (I j) y).toNat) ∧
      (∑ j, signed j (Z j))=Function.locallyFinsuppWithin.single x (1:ℚ) := by
  have hg : ∀ j y,y∈centerMask x j→Order.coheight y=p := by
    intro j y hy
    by_cases h:j=top
    · have he:y=x := by simpa [centerMask,h] using hy
      simpa [he] using hx
    · simp [centerMask,h] at hy
  obtain ⟨ell,hell,N,Q,hQ,hphase⟩:=actual_multiaxis_support 7 (centerMask x) p hp hg hover
  refine ⟨ell,hell,N,Q,hQ,?_,?_,?_,?_,?_⟩
  · simpa [centerMask] using (hphase top).1
  · exact (hphase top).2.1 ⟨x,by simp [centerMask]⟩
  · intro j hj
    constructor
    · simpa [centerMask,hj] using (hphase j).1
    · dsimp only
      rw [(hphase j).2.2.2]
      simp [centerMask,hj,bankCycle]
  · exact fun j=>(hphase j).2.2.1
  · dsimp only
    rw [Finset.sum_eq_single top]
    · rw [(hphase top).2.2.2,signed_top]
      simp [centerMask,bankCycle]
    · intro j _ hj
      rw [(hphase j).2.2.2]
      simp [centerMask,hj,bankCycle,signed]
    · simp

#print axioms actual_seven_axis_birth
end GSTNativeSevenAxisBirth
