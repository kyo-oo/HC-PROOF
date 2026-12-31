import Mathlib.AlgebraicGeometry.AlgClosed.Basic
noncomputable section
namespace GSTNativeClosedPointScreen
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
set_option backward.isDefEq.respectTransparency.types false in
theorem exists_off_bank_closed_K_point (J B : Set X)
    (hJ : IsClosed J) (hB : IsClosed B) (hne : (J \ B).Nonempty) :
    ∃ p : Spec (.of K) ⟶ X, p ≫ f = 𝟙 _ ∧
      p (IsLocalRing.closedPoint K) ∈ J \ B := by
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hne
    (hJ.isLocallyClosed.inter hB.isOpen_compl.isLocallyClosed)
  change IsClosed {x} at hxc
  exact ⟨pointOfClosedPoint f x hxc, pointOfClosedPoint_comp f x hxc,
    by rw [pointOfClosedPoint_apply f x hxc]; exact hx⟩

theorem support_le_bank_of_K_point_screen (J B : Set X)
    (hJ : IsClosed J) (hB : IsClosed B)
    (hs : ∀ p : Spec (.of K) ⟶ X, p ≫ f = 𝟙 _ →
      p (IsLocalRing.closedPoint K) ∈ J →
      p (IsLocalRing.closedPoint K) ∈ B) : J ⊆ B := by
  intro x hx
  by_contra hnx
  obtain ⟨p, hp, hpb⟩ := exists_off_bank_closed_K_point f J B hJ hB ⟨x,hx,hnx⟩
  exact hpb.2 (hs p hp hpb.1)
end GSTNativeClosedPointScreen
#print axioms GSTNativeClosedPointScreen.exists_off_bank_closed_K_point
#print axioms GSTNativeClosedPointScreen.support_le_bank_of_K_point_screen
