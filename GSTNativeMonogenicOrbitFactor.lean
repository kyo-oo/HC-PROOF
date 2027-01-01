import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Finite exact root-bank factor algebra for the owner's native monogenic navigation.
A continuation-stable root bank supplies local symmetric coefficients; their analytic
holomorphic and rational descent are independent geometric/analytic receipts.
This file proves the algebraic obstruction to a proper descended bank.
-/
open scoped BigOperators
noncomputable section
namespace GSTNativeMonogenicOrbitFactor
open Polynomial

variable {I K L : Type*} [Field K] [Field L]

def orbitFactor (roots : I → L) (s : Finset I) : L[X] :=
  ∏ i ∈ s, (X - C (roots i))

theorem orbitFactor_monic (roots : I → L) (s : Finset I) :
    (orbitFactor roots s).Monic := by
  exact monic_prod_X_sub_C roots s

theorem orbitFactor_degree (roots : I → L) (s : Finset I) :
    (orbitFactor roots s).natDegree = s.card := by
  unfold orbitFactor
  rw [natDegree_prod_of_monic s (fun i => X - C (roots i)) (fun i _ => monic_X_sub_C (roots i))]
  simp

theorem orbitFactor_complement [DecidableEq I] (roots : I → L)
    (s t : Finset I) (hst : s ⊆ t) :
    orbitFactor roots s * orbitFactor roots (t \ s) = orbitFactor roots t := by
  unfold orbitFactor
  rw [mul_comm]
  exact Finset.prod_sdiff hst

/-- The polynomial is unchanged by a relabeling within a stable orbit. -/
theorem orbitFactor_relabel [DecidableEq I] (roots : I → L) (s : Finset I)
    (e : Equiv.Perm I) (he : s.image e = s) :
    orbitFactor (roots ∘ e) s = orbitFactor roots s := by
  unfold orbitFactor
  calc
    (∏ i ∈ s, (X - C ((roots ∘ e) i))) = (∏ i ∈ s.image e, (X - C (roots i))) :=
      (Finset.prod_image (f := fun i => (X : L[X]) - C (roots i)) e.injective.injOn).symm
    _ = _ := by rw [he]

/-- Even one proper monic factor cannot descend to the base field. -/
theorem proper_orbit_not_range [DecidableEq I] (φ : K →+* L)
    (P : K[X]) (hP : Irreducible P) (roots : I → L) (s t : Finset I)
    (hn : s.Nonempty) (hs : s ⊂ t) (hfull : P.map φ = orbitFactor roots t) :
    orbitFactor roots s ∉ (mapRingHom φ).range := by
  intro h
  obtain ⟨f,hf⟩:=h
  change f.map φ=orbitFactor roots s at hf
  have hdivL : f.map φ ∣ P.map φ := by
    rw [hf,hfull]
    exact ⟨orbitFactor roots (t \ s),(orbitFactor_complement roots s t hs.le).symm⟩
  obtain ⟨g,hg⟩:= (map_dvd_map' φ).mp hdivL
  have hfdeg : f.natDegree=s.card := by
    rw [← natDegree_map_eq_of_injective φ.injective,hf,orbitFactor_degree]
  have hPdeg : P.natDegree=t.card := by
    rw [← natDegree_map_eq_of_injective φ.injective,hfull,orbitFactor_degree]
  have hfpos : 0<f.natDegree := by rw [hfdeg]; exact hn.card_pos
  have hfzero : f≠0 := by
    intro he
    simp [he] at hfpos
  have hgzero : g≠0 := by
    intro he
    rw [hg,he,mul_zero] at hP
    exact hP.ne_zero rfl
  have hdeg : P.natDegree=f.natDegree+g.natDegree := by
    rw [hg,natDegree_mul hfzero hgzero]
  have hlt : s.card<t.card := Finset.card_lt_card hs
  have hgpos : 0<g.natDegree := by omega
  have hunit : IsUnit f ∨ IsUnit g := hP.isUnit_or_isUnit hg
  exact hunit.elim (not_isUnit_of_natDegree_pos f hfpos) (not_isUnit_of_natDegree_pos g hgpos)

/-- A proper orbit has an actual symmetric coefficient which fails to
descend. The analytic proof must pay descent for every such coefficient. -/
theorem proper_orbit_nondescending_coefficient [DecidableEq I] (φ : K →+* L)
    (P : K[X]) (hP : Irreducible P) (roots : I → L) (s t : Finset I)
    (hn : s.Nonempty) (hs : s ⊂ t) (hfull : P.map φ = orbitFactor roots t) :
    ∃ j, (orbitFactor roots s).coeff j ∉ φ.range := by
  exact (notMem_map_range φ).mp (proper_orbit_not_range φ P hP roots s t hn hs hfull)

/-- If the native analytic navigation pays full coefficient descent for
an orbit, it must be empty or the entire irreducible root bank. -/
theorem complete_orbit_of_descent [DecidableEq I] (φ : K →+* L)
    (P : K[X]) (hP : Irreducible P) (roots : I → L) (s t : Finset I)
    (hn : s.Nonempty) (hs : s ⊆ t) (hfull : P.map φ = orbitFactor roots t)
    (hdesc : ∀ j, (orbitFactor roots s).coeff j ∈ φ.range) :
    s=t := by
  by_contra hne
  have hlt : s ⊂ t := lt_of_le_of_ne hs hne
  obtain ⟨j,hj⟩:=proper_orbit_nondescending_coefficient φ P hP roots s t hn hlt hfull
  exact hj (hdesc j)

#print axioms orbitFactor_complement
#print axioms orbitFactor_relabel
#print axioms proper_orbit_nondescending_coefficient
#print axioms complete_orbit_of_descent
end GSTNativeMonogenicOrbitFactor
