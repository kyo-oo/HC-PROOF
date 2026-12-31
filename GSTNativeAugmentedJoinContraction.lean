import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Abel

/-! An augmented GST dual-flag join contraction on genuine bidegree
chain spaces. The boundary of the empty face is accommodated by p = 0.
The theorem pays the Koszul cross term rather than assuming it vanishes.
It does not supply a geometric join identification or span receipt. -/

namespace GSTNativeAugmentedJoinContraction

variable {Am A Ap B Bm Jm J Jp : Type*}
variable [AddCommGroup Am] [Module ℚ Am] [AddCommGroup A] [Module ℚ A]
variable [AddCommGroup Ap] [Module ℚ Ap] [AddCommGroup B] [Module ℚ B]
variable [AddCommGroup Bm] [Module ℚ Bm] [AddCommGroup Jm] [Module ℚ Jm]
variable [AddCommGroup J] [Module ℚ J] [AddCommGroup Jp] [Module ℚ Jp]

theorem bidegree_join_contraction
    (p : ℕ)
    (da : A →ₗ[ℚ] Am) (du : Ap →ₗ[ℚ] A)
    (h : A →ₗ[ℚ] Ap) (hl : Am →ₗ[ℚ] A) (ip : A →ₗ[ℚ] A)
    (hh : du.comp h + hl.comp da = LinearMap.id - ip)
    (db : B →ₗ[ℚ] Bm)
    (join : A →ₗ[ℚ] B →ₗ[ℚ] J)
    (cross : Ap →ₗ[ℚ] Bm →ₗ[ℚ] J)
    (joinUp : Ap →ₗ[ℚ] B →ₗ[ℚ] Jp)
    (joinLeft : Am →ₗ[ℚ] B →ₗ[ℚ] Jm)
    (joinDown : A →ₗ[ℚ] Bm →ₗ[ℚ] Jm)
    (dUp : Jp →ₗ[ℚ] J) (d : J →ₗ[ℚ] Jm) (H : Jm →ₗ[ℚ] J)
    (hdu : ∀ u b, dUp (joinUp u b) =
      join (du u) b + (-1 : ℚ) ^ (p + 1) • cross u (db b))
    (hd : ∀ a b, d (join a b) =
      joinLeft (da a) b + (-1 : ℚ) ^ p • joinDown a (db b))
    (hLeft : ∀ a' b, H (joinLeft a' b) = join (hl a') b)
    (hRight : ∀ a b', H (joinDown a b') = cross (h a) b')
    (a : A) (b : B) :
    dUp (joinUp (h a) b) + H (d (join a b)) = join a b - join (ip a) b := by
  have hh' : du (h a) + hl (da a) = a - ip a := LinearMap.congr_fun hh a
  have hj : join (du (h a)) b + join (hl (da a)) b = join a b - join (ip a) b := by
    have e := congrArg (fun x => join x b) hh'
    simpa only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] using e
  have hs : (-1 : ℚ) ^ (p + 1) = -((-1 : ℚ) ^ p) := by
    rw [pow_succ, mul_neg, mul_one]
  rw [hdu, hd, map_add, map_smul, hLeft, hRight, hs, neg_smul, ← hj]
  abel

theorem join_contraction_from_span
    (join : A →ₗ[ℚ] B →ₗ[ℚ] J)
    (dUp : Jp →ₗ[ℚ] J) (d : J →ₗ[ℚ] Jm)
    (HUp : J →ₗ[ℚ] Jp) (H : Jm →ₗ[ℚ] J)
    (P : J →ₗ[ℚ] J)
    (hs : Submodule.span ℚ (Set.range (fun t : A × B => join t.1 t.2)) = ⊤)
    (hg : ∀ a b, dUp (HUp (join a b)) + H (d (join a b)) =
      join a b - P (join a b)) :
    dUp.comp HUp + H.comp d = LinearMap.id - P := by
  let L : J →ₗ[ℚ] J := dUp.comp HUp + H.comp d - (LinearMap.id - P)
  have hsub : Submodule.span ℚ (Set.range (fun t : A × B => join t.1 t.2)) ≤
      LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro z ⟨⟨a, b⟩, rfl⟩
    change dUp (HUp (join a b)) + H (d (join a b)) -
      (join a b - P (join a b)) = 0
    rw [hg, sub_self]
  have htop : (⊤ : Submodule ℚ J) ≤ LinearMap.ker L := hs ▸ hsub
  apply LinearMap.ext
  intro z
  have hz : L z = 0 := htop (show z ∈ (⊤ : Submodule ℚ J) from trivial)
  exact sub_eq_zero.mp hz

theorem join_cycle_projection_boundary
    (dUp : Jp →ₗ[ℚ] J) (d : J →ₗ[ℚ] Jm)
    (HUp : J →ₗ[ℚ] Jp) (H : Jm →ₗ[ℚ] J)
    (P : J →ₗ[ℚ] J)
    (hh : dUp.comp HUp + H.comp d = LinearMap.id - P)
    (z : J) (hz : d z = 0) :
    z - P z = dUp (HUp z) := by
  have h : dUp (HUp z) + H (d z) = z - P z := LinearMap.congr_fun hh z
  rw [hz, map_zero, add_zero] at h
  exact h.symm

/-- The actual span receipt and the maps on flag joins suffice for the
global chain contraction. No separate cross-term or rank hypothesis occurs. -/
theorem assembled_join_contraction
    (p : ℕ)
    (da : A →ₗ[ℚ] Am) (du : Ap →ₗ[ℚ] A)
    (h : A →ₗ[ℚ] Ap) (hl : Am →ₗ[ℚ] A) (ip : A →ₗ[ℚ] A)
    (hh : du.comp h + hl.comp da = LinearMap.id - ip)
    (db : B →ₗ[ℚ] Bm)
    (join : A →ₗ[ℚ] B →ₗ[ℚ] J)
    (cross : Ap →ₗ[ℚ] Bm →ₗ[ℚ] J)
    (joinUp : Ap →ₗ[ℚ] B →ₗ[ℚ] Jp)
    (joinLeft : Am →ₗ[ℚ] B →ₗ[ℚ] Jm)
    (joinDown : A →ₗ[ℚ] Bm →ₗ[ℚ] Jm)
    (dUp : Jp →ₗ[ℚ] J) (d : J →ₗ[ℚ] Jm)
    (HUp : J →ₗ[ℚ] Jp) (H : Jm →ₗ[ℚ] J) (P : J →ₗ[ℚ] J)
    (hdu : ∀ u b, dUp (joinUp u b) =
      join (du u) b + (-1 : ℚ) ^ (p + 1) • cross u (db b))
    (hd : ∀ a b, d (join a b) =
      joinLeft (da a) b + (-1 : ℚ) ^ p • joinDown a (db b))
    (hLeft : ∀ a' b, H (joinLeft a' b) = join (hl a') b)
    (hRight : ∀ a b', H (joinDown a b') = cross (h a) b')
    (hLift : ∀ a b, HUp (join a b) = joinUp (h a) b)
    (hProj : ∀ a b, P (join a b) = join (ip a) b)
    (hs : Submodule.span ℚ (Set.range (fun t : A × B => join t.1 t.2)) = ⊤) :
    dUp.comp HUp + H.comp d = LinearMap.id - P := by
  apply join_contraction_from_span join dUp d HUp H P hs
  intro a b
  rw [hLift, hProj]
  exact bidegree_join_contraction p da du h hl ip hh db join cross joinUp
    joinLeft joinDown dUp d H hdu hd hLeft hRight a b

end GSTNativeAugmentedJoinContraction
