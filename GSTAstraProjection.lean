import GSTNativeProjectionEquationBank
import GSTNativeActualFiniteProjection

/-! Local ideals on the actual scaled projection. Keep the first power
of each coordinate ratio, including at a nonreduced intersection. -/
noncomputable section
namespace GSTAstraProjection
open AlgebraicGeometry CategoryTheory MvPolynomial IsLocalRing
open GSTNativeLinearAxisChart GSTNativeActualPrimeBank
open GSTNativeEmbeddedLinearAxisPencil GSTNativeHomogeneousCutGeneration
open GSTNativeActualFiniteProjection GSTNativeScaledHomogeneousMap
open GSTNativeProjectionEquationBank
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
universe u
variable {σ τ K : Type u} [Field K]

section Ratio
variable {R : Type*} [CommRing R] (N : ℕ) (F : τ → MvPolynomial σ K)
  (hF : ∀ i, (F i).IsHomogeneous N) (r : MvPolynomial σ K →+* R)
  (k : τ) (hk : IsUnit (r (substitution F (MvPolynomial.X k))))

/-- Follow the exact degree-scaled chart hom used to glue the projection,
then read its fractions in a local ring where the denominator is a unit. -/
def pull : Chart (MvPolynomial.X (R:=K) k) →+* R :=
  let a := substitution F (MvPolynomial.X k)
  let g : Loc a →+* R := IsLocalization.Away.lift a (g:=r) hk
  let s : Chart (MvPolynomial.X (R:=K) k) →+* Chart a :=
    scaledAway (𝒜:=grade) (ℬ:=grade) N (substitution F)
      (fun h => substitution_scaled N F hF h) (MvPolynomial.X k)
  g.comp ((algebraMap (Chart a) (Loc a)).comp s)

theorem pull_ratio (i : τ) :
    r (F k) * pull N F hF r k hk (ratio _ (isHomogeneous_X K k) i) = r (F i) := by
  let a := substitution F (MvPolynomial.X k)
  let g : Loc a →+* R := IsLocalization.Away.lift a (g:=r) hk
  let s : Chart (MvPolynomial.X (R:=K) k) →+* Chart a :=
    scaledAway (𝒜:=grade) (ℬ:=grade) N (substitution F)
      (fun h => substitution_scaled N F hF h) (MvPolynomial.X k)
  have hg (v : MvPolynomial σ K) : g (algebraMap _ (Loc a) v) = r v :=
    IsLocalization.Away.lift_eq a (g:=r) hk v
  have eq : algebraMap _ (Loc a) a * (s (ratio _ (isHomogeneous_X K k) i)).val =
      algebraMap _ (Loc a) (substitution F (MvPolynomial.X i)) := by
    have e : algebraMap _ (Loc (MvPolynomial.X (R:=K) k)) (MvPolynomial.X k) *
        (ratio _ (isHomogeneous_X K k) i).val =
        algebraMap _ (Loc (MvPolynomial.X (R:=K) k)) (MvPolynomial.X i) := by
      rw [ratio_val,← mul_assoc]
      unfold invAxis
      rw [IsLocalization.Away.mul_invSelf,one_mul]
    have hp : Submonoid.powers (MvPolynomial.X (R:=K) k) ≤
        (Submonoid.powers a).comap (substitution F) := by
      rintro _ ⟨m,rfl⟩
      exact ⟨m,(map_pow _ _ _).symm⟩
    apply_fun IsLocalization.map (Loc a) (substitution F) hp at e
    rw [map_mul,IsLocalization.map_eq,IsLocalization.map_eq] at e
    unfold s scaledAway
    rw [val_scaledMap]
    exact e
  have he := congrArg g eq
  rw [map_mul,hg,hg] at he
  change r (F k) * g (s (ratio _ (isHomogeneous_X K k) i)).val = r (F i)
  have ea : a = F k := substitution_X F k
  exact (congrArg (fun y => r y * g (s (ratio _ (isHomogeneous_X K k) i)).val) ea.symm).trans
    (he.trans (congrArg r (substitution_X F i)))

def planeIdeal {ι : Type*} (j : ι → τ) : Ideal (Chart (MvPolynomial.X (R:=K) k)) :=
  Ideal.span (Set.range fun i => ratio _ (isHomogeneous_X K k) (j i))

theorem pull_plane {ι : Type*} (j : ι → τ) :
    (planeIdeal (K:=K) k j).map (pull N F hF r k hk) =
      Ideal.span (Set.range fun i => r (F (j i))) := by
  have hu : IsUnit (r (F k)) := by rw [← substitution_X F k]; exact hk
  obtain ⟨v,hv⟩ := hu.exists_left_inv
  rw [planeIdeal,Ideal.map_span,← Set.range_comp]
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨i,rfl⟩
    have he := congrArg (fun z => v * z) (pull_ratio N F hF r k hk (j i))
    dsimp only at he
    rw [← mul_assoc,hv,one_mul] at he
    change pull N F hF r k hk _ ∈ _
    rw [he]
    exact (Ideal.span _).mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩)
  · rintro _ ⟨i,rfl⟩
    rw [← pull_ratio N F hF r k hk (j i)]
    exact (Ideal.span _).mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩)
end Ratio

#print axioms pull_ratio
#print axioms pull_plane
end GSTAstraProjection
