import GSTNativeWeightedPencil

/-! Native dependent normal parameter bank: every actual prime is allowed
its own finite normal index set. This removes an equal-cotangent-rank
assumption from a common pencil. -/
noncomputable section
namespace GSTNativeDependentWeightedPencil
attribute [local instance] Classical.decEq
open GSTNativeWeightedPencil GSTNativePrimeJetBank GSTNativeJacobianPulse
open scoped BigOperators
variable {K A B : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype B] [DecidableEq B]
/-- The same affine pencil, with one fixed local unit at each actual
prime, has exactly the baseline maximal ideal away from its chosen
scalar and the width-two ideal at that scalar. -/
theorem actual_dependent_prime_pencil (P : B → Ideal A) [∀ b, (P b).IsPrime]
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i)
    {I : B → Type*} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]
    (x : ∀ b, I b → Localization.AtPrime (P b)) (i₀ : ∀ b, I b) (c : B → K)
    {L : B → Type*}
    (δ : ∀ b, L b → Derivation K (Localization.AtPrime (P b)) (Localization.AtPrime (P b)))
    (sel : ∀ b, I b → L b)
    (hx : ∀ b, Ideal.span (Set.range (x b)) = IsLocalRing.maximalIdeal (Localization.AtPrime (P b)))
    (hδ : ∀ b i j, IsLocalRing.residue (Localization.AtPrime (P b))
      (δ b (sel b i) (x b j)) = if i=j then 1 else 0)
    (h₂ : ∀ b, (2 : IsLocalRing.ResidueField (Localization.AtPrime (P b))) ≠ 0)
    (h₃ : ∀ b, (3 : IsLocalRing.ResidueField (Localization.AtPrime (P b))) ≠ 0) :
    ∃ U V : A, ∀ b, ∃ u : Localization.AtPrime (P b), IsUnit u ∧
      ∀ t : K,
        (algebraMap A (Localization.AtPrime (P b)) (U+algebraMap K A t*V) -
          u*pencilModel (x b) (i₀ b) (c b) t ∈
          (IsLocalRing.maximalIdeal (Localization.AtPrime (P b)))^4) ∧
        jacIdeal (algebraMap A (Localization.AtPrime (P b)) (U+algebraMap K A t*V))
          (fun d => δ b d (algebraMap A (Localization.AtPrime (P b))
            (U+algebraMap K A t*V))) =
          Ideal.span (Set.range fun j => x b j ^ (jumpWidth (i₀ b) (c b) t j)) := by
  classical
  let f : ∀ b, Localization.AtPrime (P b) := fun b => pencilModel (x b) (i₀ b) (c b) 0
  let g : ∀ b, Localization.AtPrime (P b) := fun b => x b (i₀ b) ^ 2
  obtain ⟨U,V,hUV⟩ := independent_localized_jet_pencil P hincomp f g 4
  refine ⟨U,V,?_⟩
  intro b
  obtain ⟨u,hu,huv⟩ := hUV b
  refine ⟨u,hu,?_⟩
  intro t
  have hmem := huv (algebraMap K A t)
  have he : f b + algebraMap A (Localization.AtPrime (P b)) (algebraMap K A t) * g b =
       pencilModel (x b) (i₀ b) (c b) t := by
    dsimp [f,g,pencilModel]
    rw [← IsScalarTower.algebraMap_apply K A (Localization.AtPrime (P b))]
    simp only [zero_sub,map_neg,map_zero,map_sub]
    ring
  rw [he] at hmem
  exact ⟨hmem,weighted_pencil_sample (x b) (i₀ b) (c b) t (δ b) (sel b) (hx b)
    (hδ b) (h₂ b) (h₃ b) _ u hu hmem⟩

/-- Exact generic component multiplicity jump in a genuine affine pencil. -/
theorem actual_dependent_prime_pencil_lengths (P : B → Ideal A) [∀ b, (P b).IsPrime]
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i)
    {I : B → Type*} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]
    (x : ∀ b, I b → Localization.AtPrime (P b)) (i₀ : ∀ b, I b) (c : B → K)
    {L : B → Type*}
    (δ : ∀ b, L b → Derivation K (Localization.AtPrime (P b)) (Localization.AtPrime (P b)))
    (sel : ∀ b, I b → L b)
    (hx : ∀ b, Ideal.span (Set.range (x b)) = IsLocalRing.maximalIdeal (Localization.AtPrime (P b)))
    (hδ : ∀ b i j, IsLocalRing.residue (Localization.AtPrime (P b))
      (δ b (sel b i) (x b j)) = if i=j then 1 else 0)
    (h₂ : ∀ b, (2 : IsLocalRing.ResidueField (Localization.AtPrime (P b))) ≠ 0)
    (h₃ : ∀ b, (3 : IsLocalRing.ResidueField (Localization.AtPrime (P b))) ≠ 0) :
    ∃ U V : A, ∀ b t, Module.length (Localization.AtPrime (P b))
      ((Localization.AtPrime (P b)) ⧸
        jacIdeal (algebraMap A (Localization.AtPrime (P b)) (U+algebraMap K A t*V))
          (fun d => δ b d (algebraMap A (Localization.AtPrime (P b))
            (U+algebraMap K A t*V)))) = if t=c b then 2 else 1 := by
  classical
  obtain ⟨U,V,h⟩ := actual_dependent_prime_pencil P hincomp x i₀ c δ sel hx hδ h₂ h₃
  refine ⟨U,V,?_⟩
  intro b t
  obtain ⟨u,hu,hmem⟩ := h b
  exact pencil_sample_length (x b) (i₀ b) (c b) t (δ b) (sel b) (hx b)
    (hδ b) (h₂ b) (h₃ b) _ u hu (hmem t).1

end GSTNativeDependentWeightedPencil
