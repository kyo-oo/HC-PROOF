import GSTNativeBilinearSupportCreation

/-! Real geometric center birth: the center is absent in three phases
and present in the fourth, with both exterior arms cancelling as actual
cycles. The contrast is a genuine original-X atom with true stalk
length one, whether or not its independently calibrated class read is
nonzero. -/
noncomputable section
namespace GSTNativeBilinearCenterSource
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeBilinearSupportCreation GSTNativePulseCycleAssembly
open GSTNativeLinearAxisJacobianSheaf GSTNativeAugmentedAxisCover
open GSTNativeProjectiveScalar GSTNativeLinearAxisChart
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
variable {K σ : Type} [Field K] [CharZero K] [Infinite K] [Fintype σ]
variable {X : Scheme.{0}} [X.IsSeparated]
variable {e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))} [IsClosedImmersion e]
variable {g : X ⟶ Spec (.of K)} [Smooth g]

def mask (L R C:X) (j:Fin 4) : Finset X :=
  if j=0 then ∅ else if j=1 then {L} else if j=2 then {R} else {L,R,C}

theorem mask_contrast (L R C:X) (hLR:L≠R) (hLC:L≠C) (hRC:R≠C) :
    bankCycle (mask L R C 3) (fun _=>1) -
      bankCycle (mask L R C 2) (fun _=>1) -
      bankCycle (mask L R C 1) (fun _=>1) +
      bankCycle (mask L R C 0) (fun _=>1) =
    Function.locallyFinsuppWithin.single C (1:ℚ) := by
  ext x
  change bankCycle (mask L R C 3) (fun _=>1) x -
      bankCycle (mask L R C 2) (fun _=>1) x -
      bankCycle (mask L R C 1) (fun _=>1) x +
      bankCycle (mask L R C 0) (fun _=>1) x =
    Function.locallyFinsuppWithin.single C (1:ℚ) x
  by_cases hL:x=L
  · subst x
    simp [mask,bankCycle_apply,hLR,hLC,Function.locallyFinsuppWithin.single_apply]
  by_cases hR:x=R
  · subst x
    simp [mask,bankCycle_apply,hLR,hLR.symm,hRC,Function.locallyFinsuppWithin.single_apply]
  by_cases hC:x=C
  · subst x
    simp [mask,bankCycle_apply,hLC.symm,hRC.symm,Function.locallyFinsuppWithin.single_apply]
  · simp [mask,bankCycle_apply,hL,hR,hC,Function.locallyFinsuppWithin.single_apply]

theorem actual_center_birth [IsAlgClosed K] [Uncountable K]
    (L R C:X) (hLR:L≠R) (hLC:L≠C) (hRC:R≠C)
    (p:Nat) (hp:0<p) (hL:Order.coheight L=p) (hR:Order.coheight R=p)
    (hC:Order.coheight C=p) (hover:e≫projectiveBase=g) :
    ∃ (ell:MvPolynomial σ K) (hell:ell.IsHomogeneous 1) (N:Nat)
      (Q:Fin 4→MvPolynomial σ K) (hQ:∀ j,(Q j).IsHomogeneous N),
      let I := fun j:Fin 4 => nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N (field Q (phaseS j) (phaseT j)) (field_homogeneous Q N hQ _ _)
      let Z := fun j:Fin 4 => pulseCycle (I j) (mask L R C j)
      (∀ j, ((I j).support:Set X)=⋃ x∈mask L R C j,closure ({x}:Set X)) ∧
      (∀ j b, b∈mask L R C j→stalkLength (I j) b=1) ∧
      (∀ j x, Order.coheight x=p → stalkLength (I j) x≠⊤ ∧
        Z j x=(stalkLength (I j) x).toNat) ∧
      Z 3-Z 2-Z 1+Z 0=Function.locallyFinsuppWithin.single C (1:ℚ) := by
  have hg : ∀ j x,x∈mask L R C j→Order.coheight x=p := by
    intro j x hx
    fin_cases j <;> simp [mask] at hx
    · simpa [hx] using hL
    · simpa [hx] using hR
    · rcases hx with rfl|rfl|rfl
      · exact hL
      · exact hR
      · exact hC
  obtain ⟨ell,hell,N,Q,hQ,hphase⟩:=actual_bilinear_creation (mask L R C) p hp hg hover
  refine ⟨ell,hell,N,Q,hQ,?_,?_,?_,?_⟩
  · exact fun j=>(hphase j).1
  · exact fun j b hb=>(hphase j).2.1 ⟨b,hb⟩
  · exact fun j=>(hphase j).2.2.1
  · dsimp only
    rw [(hphase 3).2.2.2,(hphase 2).2.2.2,(hphase 1).2.2.2,(hphase 0).2.2.2]
    exact mask_contrast L R C hLR hLC hRC

#print axioms actual_center_birth
end GSTNativeBilinearCenterSource
