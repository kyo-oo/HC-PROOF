import GSTOwnerNumericalVisibleFold

/-! # Exact algebraic orbit from visible GST
The numerical quotient can be identified with the actual algebraic
cohomology image whenever the readout is faithful on that image alone.
No injectivity on the full ambient Hodge space is necessary.
-/
noncomputable section
open GSTOwnerNumericalVisibleFold
namespace GSTOwnerVisibleAlgebraicOrbit

variable {A B H : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup H] [Module ℚ H]
  (cl : A →ₗ[ℚ] H) (read : H →ₗ[ℚ] B →ₗ[ℚ] ℚ)

def algebraicRead : LinearMap.range cl →ₗ[ℚ] Visible (read.comp cl) :=
  (read.comp (LinearMap.range cl).subtype).codRestrict _ (by
    intro a
    obtain ⟨z,hz⟩ := a.property
    exact ⟨z, congrArg read hz⟩)

@[simp] theorem algebraicRead_class (a : A) :
    algebraicRead cl read (cl.rangeRestrict a) = signature (read.comp cl) a := rfl

theorem algebraicRead_surjective : Function.Surjective (algebraicRead cl read) := by
  intro x
  obtain ⟨a,ha⟩ := signature_surjective (read.comp cl) x
  exact ⟨cl.rangeRestrict a, ha⟩

theorem algebraicRead_injective
    (hread : ∀ x ∈ LinearMap.range cl, read x = 0 → x = 0) :
    Function.Injective (algebraicRead cl read) := by
  intro a b hab
  apply Subtype.ext
  have hzero : read (a.val-b.val)=0 := by
    have h := congrArg Subtype.val hab
    change read a.val = read b.val at h
    rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (hread _ (Submodule.sub_mem _ a.property b.property) hzero)

/-- The permanent reserve and the entire actual algebraic cohomology
subspace have the same numerical coordinates. -/
def algebraicReadEquiv
    (hread : ∀ x ∈ LinearMap.range cl, read x = 0 → x = 0) :
    LinearMap.range cl ≃ₗ[ℚ] Visible (read.comp cl) :=
  LinearEquiv.ofBijective _ ⟨algebraicRead_injective cl read hread,
    algebraicRead_surjective cl read⟩

/-- One native word spans the actual algebraic sector in the ORIGINAL
cohomology space, rather than only its abstract numerical quotient. -/
theorem universal_algebraic_sector_orbit
    [FiniteDimensional ℚ (Visible (read.comp cl))]
    (hread : ∀ x ∈ LinearMap.range cl, read x = 0 → x = 0) :
    ∃ (T : Module.End ℚ A) (seed : A),
      T ∈ Submodule.span ℚ (Set.range fun zw : A × B =>
        nativeRankOne (read.comp cl) zw.1 zw.2) ∧
      Submodule.span ℚ (Set.range fun k : ℕ => cl ((T^k) seed)) = LinearMap.range cl := by
  obtain ⟨T,seed,hT,horbit⟩ := universal_visible_single_fold (read.comp cl)
  refine ⟨T,seed,hT,?_⟩
  have hmap : Submodule.span ℚ (Set.range fun k : ℕ =>
      cl.rangeRestrict ((T^k) seed)) = ⊤ := by
    apply Submodule.map_injective_of_injective (algebraicRead_injective cl read hread)
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr (algebraicRead_surjective cl read),
      Submodule.map_span, ← Set.range_comp]
    have hcomp : (⇑(algebraicRead cl read) ∘ (fun k : ℕ => cl.rangeRestrict ((T^k) seed))) =
        (fun k : ℕ => signature (read.comp cl) ((T^k) seed)) := by
      funext k
      exact algebraicRead_class cl read ((T^k) seed)
    rw [hcomp]
    exact horbit
  have h := congrArg (Submodule.map (LinearMap.range cl).subtype) hmap
  rwa [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp] at h

#print axioms algebraicRead_injective
#print axioms universal_algebraic_sector_orbit

end GSTOwnerVisibleAlgebraicOrbit
