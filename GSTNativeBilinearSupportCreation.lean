import GSTNativePhaseSupportFamily

/-! One homogeneous nonlinear two-parameter GST field realizes four
arbitrary finite genuine positive-grade support patterns on the same
original smooth projective variety. At the four designated phases
every support and stalk multiplicity is exact. No assertion of
screening between the designated samples, nor Hodge visibility. -/
noncomputable section
namespace GSTNativeBilinearSupportCreation
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativePhaseSupportFamily GSTNativePulseCycleAssembly
open GSTNativeLinearAxisJacobianSheaf GSTNativeAugmentedAxisCover
open GSTNativeProjectiveScalar GSTNativeLinearAxisChart
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
variable {K σ : Type} [Field K] [CharZero K] [Infinite K] [Fintype σ]
variable {X : Scheme.{0}} [X.IsSeparated]
variable {e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))} [IsClosedImmersion e]
variable {g : X ⟶ Spec (.of K)} [Smooth g]

def field (Q:Fin 4→MvPolynomial σ K) (s t:K) : MvPolynomial σ K :=
  Q 0+C s*(Q 1-Q 0)+C t*(Q 2-Q 0)+C (s*t)*(Q 3-Q 2-Q 1+Q 0)

theorem field_homogeneous (Q:Fin 4→MvPolynomial σ K) (N:Nat)
    (hQ:∀ j,(Q j).IsHomogeneous N) (s t:K) : (field Q s t).IsHomogeneous N := by
  exact (((hQ 0).add (((hQ 1).sub (hQ 0)).C_mul s)).add
    (((hQ 2).sub (hQ 0)).C_mul t)).add
    (((((hQ 3).sub (hQ 2)).sub (hQ 1)).add (hQ 0)).C_mul (s*t))

def phaseS (j:Fin 4) : K := if j=1 ∨ j=3 then 1 else 0
def phaseT (j:Fin 4) : K := if j=2 ∨ j=3 then 1 else 0

theorem field_phase (Q:Fin 4→MvPolynomial σ K) (j:Fin 4) :
    field Q (phaseS j) (phaseT j) = Q j := by
  fin_cases j <;> simp [field,phaseS,phaseT] <;> ring

/-- Arbitrary four exact phase-support patterns, with one common polynomial
field. The actual measured cycle equals the unit geometric bank, not
a formal reassignment of coefficients. -/
theorem actual_bilinear_creation [IsAlgClosed K] [Uncountable K]
    (S:Fin 4→Finset X) (p:Nat) (hp:0<p)
    (hgrade:∀ j x,x∈S j→Order.coheight x=p)
    (hover:e≫projectiveBase=g) :
    ∃ (ell:MvPolynomial σ K) (hell:ell.IsHomogeneous 1) (N:Nat)
      (Q:Fin 4→MvPolynomial σ K) (hQ:∀ j,(Q j).IsHomogeneous N),
      ∀ j, let I := nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N (field Q (phaseS j) (phaseT j)) (field_homogeneous Q N hQ _ _)
        ((I.support:Set X)=⋃ x∈S j,closure ({x}:Set X)) ∧
        (∀ b:S j,stalkLength I (b:X)=1) ∧
        (∀ x,Order.coheight x=p→stalkLength I x≠⊤ ∧
          pulseCycle I (S j) x=(stalkLength I x).toNat) ∧
        pulseCycle I (S j)=bankCycle (S j) (fun _=>1) := by
  obtain ⟨ell,hell,N,Q,hQ,hphase⟩:=actual_phase_support_family S p hp hgrade hover
  refine ⟨ell,hell,N,Q,hQ,fun j=>?_⟩
  dsimp only
  have he : nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N (field Q (phaseS j) (phaseT j)) (field_homogeneous Q N hQ _ _) =
      nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N (Q j) (hQ j) := by
    simp only [field_phase]
  rw [he]
  obtain ⟨hs,hl,_,hm⟩:=hphase j
  refine ⟨hs,hl,hm,?_⟩
  ext x
  change bankCycle (S j) (fun y=>(stalkLength _ y).toNat) x=bankCycle (S j) (fun _=>1) x
  by_cases hx:x∈S j
  · simp [bankCycle_apply,hx,hl ⟨x,hx⟩]
  · simp [bankCycle_apply,hx]

#print axioms field_phase
#print axioms actual_bilinear_creation
end GSTNativeBilinearSupportCreation
