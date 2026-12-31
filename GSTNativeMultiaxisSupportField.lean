import GSTNativePhaseSupportFamily

/-! Genuine GST multi-axis phase fields. For any number of axes (including
the owner's seven-axis schema), a single homogeneous multiaffine field
realizes every prescribed finite bank of actual geometric support at
every binary corner. At every corner the full global Jacobian support
and intrinsic stalk length are measured, not inferred from coefficients.
This is a finite-phase support law, not a Hodge-class surjectivity law. -/
noncomputable section
namespace GSTNativeMultiaxisSupportField
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativePhaseSupportFamily GSTNativePulseCycleAssembly
open GSTNativeLinearAxisJacobianSheaf GSTNativeAugmentedAxisCover
open GSTNativeProjectiveScalar GSTNativeLinearAxisChart
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
variable {K σ : Type} [Field K] [CharZero K] [Infinite K] [Fintype σ]
variable {X : Scheme.{0}} [X.IsSeparated]
variable {e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))} [IsClosedImmersion e]
variable {g : X ⟶ Spec (.of K)} [Smooth g]

abbrev Corners (n:Nat) := Fin n→Bool

def phase {n:Nat} (b:Corners n) (i:Fin n) : K := if b i then 1 else 0

def coefficient {n:Nat} (b:Corners n) (s:Fin n→K) : K :=
  ∏ i, if b i then s i else 1-s i

theorem coefficient_at_corner {n:Nat} (b c:Corners n) :
    coefficient b (phase (K:=K) c) = if b=c then 1 else 0 := by
  classical
  by_cases h:b=c
  · subst c
    rw [if_pos rfl]
    unfold coefficient
    apply Finset.prod_eq_one
    intro i _
    cases hbi:b i <;> simp [phase,hbi]
  · rw [if_neg h]
    have hn : ∃ i, b i ≠ c i := by
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    obtain ⟨i,hi⟩:=hn
    unfold coefficient
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hb:b i <;> cases hc:c i <;> simp_all [phase]

def phaseField {n:Nat} (Q:Corners n→MvPolynomial σ K) (s:Fin n→K) : MvPolynomial σ K :=
  ∑ b, C (coefficient b s)*Q b

theorem phaseField_hom {n:Nat} (Q:Corners n→MvPolynomial σ K) (N:Nat)
    (hQ:∀ b,(Q b).IsHomogeneous N) (s:Fin n→K) :
    (phaseField Q s).IsHomogeneous N := by
  unfold phaseField
  apply IsHomogeneous.sum
  intro b _
  exact (hQ b).C_mul _

theorem phaseField_at_corner {n:Nat} (Q:Corners n→MvPolynomial σ K) (b:Corners n) :
    phaseField Q (phase b)=Q b := by
  classical
  unfold phaseField
  simp only [coefficient_at_corner]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

theorem actual_multiaxis_support [IsAlgClosed K] [Uncountable K]
    (n:Nat) (S:Corners n→Finset X) (p:Nat) (hp:0<p)
    (hgrade:∀ j x,x∈S j→Order.coheight x=p) (hover:e≫projectiveBase=g) :
    ∃ (ell:MvPolynomial σ K) (hell:ell.IsHomogeneous 1) (N:Nat)
      (Q:Corners n→MvPolynomial σ K) (hQ:∀ j,(Q j).IsHomogeneous N),
      ∀ j, let I:=nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N (phaseField Q (phase j)) (phaseField_hom Q N hQ _)
        ((I.support:Set X)=⋃ x∈S j,closure ({x}:Set X)) ∧
        (∀ b:S j,stalkLength I (b:X)=1) ∧
        (∀ x,Order.coheight x=p→stalkLength I x≠⊤ ∧ pulseCycle I (S j) x=(stalkLength I x).toNat) ∧
        pulseCycle I (S j)=bankCycle (S j) (fun _=>1) := by
  obtain ⟨ell,hell,N,Q,hQ,hphase⟩:=actual_phase_support_family S p hp hgrade hover
  refine ⟨ell,hell,N,Q,hQ,fun j=>?_⟩
  dsimp only
  have he : nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N (phaseField Q (phase j)) (phaseField_hom Q N hQ _) =
      nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N (Q j) (hQ j) := by
    simp only [phaseField_at_corner]
  rw [he]
  obtain ⟨hs,hl,_,hm⟩:=hphase j
  refine ⟨hs,hl,hm,?_⟩
  ext x
  change bankCycle (S j) (fun y=>(stalkLength _ y).toNat) x=bankCycle (S j) (fun _=>1) x
  by_cases hx:x∈S j
  · simp [bankCycle_apply,hx,hl ⟨x,hx⟩]
  · simp [bankCycle_apply,hx]

#print axioms actual_multiaxis_support
end GSTNativeMultiaxisSupportField
