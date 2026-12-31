import GSTNativeGlobalPencilEncoder
import GSTNativeZeroGradePulse

/-! A common geometric observation language for all coheights. Every
existing actual algebraic atom is the grade read of one genuine homogeneous
Jacobian ideal sheaf on the prescribed original scheme. Positive coheight has
exact whole support; grade zero reads all generic component coefficients.
No Hodge data or cycle-class surjectivity is part of the construction. -/
noncomputable section
namespace GSTNativeAllGradePulseEncoder
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeGlobalPencilEncoder GSTNativeZeroGradePulse
open GSTNativePulseCycleAssembly GSTNativeLinearAxisJacobianSheaf
open GSTNativeAugmentedAxisCover GSTNativeProjectiveScalar
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
variable {K σ : Type} [Field K] [CharZero K] [Infinite K] [Fintype σ]
variable {X : Scheme.{0}} [X.IsSeparated]
variable {e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))} [IsClosedImmersion e]
variable {g : X ⟶ Spec (.of K)} [Smooth g]

/-- Genuine pulse filtration at grade p: one actual global homogeneous
polynomial, measured finite lengths at every grade-p point, and exact actual
algebraic cycle, supported at that grade. No pure support imposed at p=0. -/
def ActualGradePulse (p : ℕ) (Z : AlgebraicCycle X ℚ) : Prop :=
  ∃ (ell : MvPolynomial σ K) (hell : ell.IsHomogeneous 1)
    (N : ℕ) (F : MvPolynomial σ K) (hF : F.IsHomogeneous N) (S : Finset X),
    let I := nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N F hF
    (∀ y, Order.coheight y = p → stalkLength I y ≠ ⊤ ∧
      Z y = (stalkLength I y).toNat) ∧
    Z = pulseCycle I S ∧ Z.support ⊆ {x : X | Order.coheight x = p}

theorem singleton_grade_support (x : X) (p : ℕ) (hx : Order.coheight x = p) :
    (Function.locallyFinsuppWithin.single x (1 : ℚ)).support ⊆
      {y : X | Order.coheight y = p} := by
  intro y hy
  by_cases h : y = x
  · simpa [h] using hx
  · exact False.elim (hy (by simp [Function.locallyFinsuppWithin.single_apply,h]))

theorem actual_grade_atom_positive [IsAlgClosed K] [Uncountable K]
    (x : X) (p : ℕ) (hp : 0 < p) (hx : Order.coheight x = p)
    (hover : e ≫ projectiveBase = g) :
    ActualGradePulse (e:=e) (g:=g) p (Function.locallyFinsuppWithin.single x (1 : ℚ)) := by
  obtain ⟨ell,hell,N,F,hF,hs,hl,he,hCycle⟩ :=
    actual_whole_unit_pulse (e:=e) (g:=g) x p hp hx hover
  refine ⟨ell,hell,N,F,hF,{x},?_,hCycle.symm,singleton_grade_support x p hx⟩
  intro y hy
  have h := he y hy
  simpa only [hCycle] using h

theorem actual_grade_atom_zero
    (x : X) (hx : Order.coheight x = 0) :
    ActualGradePulse (e:=e) (g:=g) 0 (Function.locallyFinsuppWithin.single x (1 : ℚ)) := by
  classical
  obtain ⟨ell,hell,N,F,hF,hweights⟩ := actual_zero_grade_pulse e g x hx
  letI : IsNoetherian X := actual_projective_noetherian e g
  let S : Finset X := (finite_coheight_zero X).toFinset
  have hS : ∀ y : X, y ∈ S ↔ Order.coheight y = 0 := fun y => Set.Finite.mem_toFinset _
  let I := nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N F hF
  refine ⟨ell,hell,N,F,hF,S,?_,?_,singleton_grade_support x 0 hx⟩
  · intro y hy
    rw [hweights y hy]
    by_cases hh : y = x <;> simp [Function.locallyFinsuppWithin.single_apply,hh]
  · ext y
    by_cases hy : Order.coheight y = 0
    · have hmem := (hS y).2 hy
      change Function.locallyFinsuppWithin.single x (1 : ℚ) y =
        bankCycle S (fun z => (stalkLength I z).toNat) y
      rw [bankCycle_apply]
      have hweight : stalkLength I y = if y = x then 1 else 0 := hweights y hy
      by_cases h : y = x
      · subst y
        simp [hmem,hweight,Function.locallyFinsuppWithin.single_apply]
      · simp [hmem,hweight,h,Function.locallyFinsuppWithin.single_apply]
    · have hnot : y ∉ S := fun h => hy ((hS y).1 h)
      have hn : y ≠ x := fun h => hy (h ▸ hx)
      simp [pulseCycle,bankCycle_apply,hnot,Function.locallyFinsuppWithin.single_apply,hn]

theorem actual_grade_atom [IsAlgClosed K] [Uncountable K]
    (x : X) (p : ℕ) (hx : Order.coheight x = p) (hover : e ≫ projectiveBase = g) :
    ActualGradePulse (e:=e) (g:=g) p (Function.locallyFinsuppWithin.single x (1 : ℚ)) := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst p
    exact actual_grade_atom_zero x hx
  · exact actual_grade_atom_positive x p hp hx hover

#print axioms actual_grade_atom
end GSTNativeAllGradePulseEncoder
