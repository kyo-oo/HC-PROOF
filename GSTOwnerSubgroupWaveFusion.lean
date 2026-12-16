import GSTOwnerNonabelianReserve

/-!
# Subgroup cardinal wave fusion

A partition of the nonidentity addresses into subgroup blocks gives
a signed native norm return, independently of the representation.
-/

noncomputable section
open scoped BigOperators
namespace GSTOwnerSubgroupWaveFusion

variable {G I V : Type*} [Fintype G] [DecidableEq G] [One G]
  [Fintype I] [DecidableEq I] [AddCommGroup V]

/-- Raw norm of a block. It requires no averaging denominator. -/
def blockNorm (L : I → Finset G) (v : G → V) (i : I) : V :=
  ∑ g ∈ L i, v g

theorem sum_blockNorms (L : I → Finset G) (v : G → V)
    (h1 : ∀ i, (1 : G) ∈ L i)
    (hcover : ∀ g ≠ 1, ((Finset.univ : Finset I).filter
      (fun i => g ∈ L i)).card = 1) :
    (∑ i : I, blockNorm L v i) =
      (Fintype.card I) • v 1 + ∑ g ∈ (Finset.univ : Finset G).erase 1, v g := by
  classical
  unfold blockNorm
  have hrewrite (i : I) :
      (∑ g ∈ L i, v g) = ∑ g : G, if g ∈ L i then v g else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext g
    simp
  simp only [hrewrite]
  rw [Finset.sum_comm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
  congr 1
  · simp [h1]
  · apply Finset.sum_congr rfl
    intro g hg
    rw [← Finset.sum_filter, Finset.sum_const, hcover g (Finset.ne_of_mem_erase hg), one_nsmul]

/-- Signed fusion reconstructs the identity wave from the whole-group
norm and the proper subgroup norms. The exact identity is integral. -/
theorem signed_norm_fusion (L : I → Finset G) (v : G → V)
    (h1 : ∀ i, (1 : G) ∈ L i)
    (hcover : ∀ g ≠ 1, ((Finset.univ : Finset I).filter
      (fun i => g ∈ L i)).card = 1)
    (hI : Fintype.card I = k+1) :
    (∑ i : I, blockNorm L v i) - (∑ g : G, v g) = k • v 1 := by
  rw [sum_blockNorms L v h1 hcover, hI, add_nsmul, one_nsmul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
  abel

section SourceReturn
variable [Module ℚ V]

/-- Genuine subgroup source returns synthesize the original class.
The vector family may be the orbit of any rational Hodge class.
The actual source subspace must contain the block norms and the
global norm; no source condition on the identity vector is assumed. -/
theorem source_of_subgroup_norms (U : Submodule ℚ V)
    (L : I → Finset G) (v : G → V) (k : ℕ) (hk : k ≠ 0)
    (h1 : ∀ i, (1 : G) ∈ L i)
    (hcover : ∀ g ≠ 1, ((Finset.univ : Finset I).filter
      (fun i => g ∈ L i)).card = 1)
    (hI : Fintype.card I = k+1)
    (hsource : ∀ i, blockNorm L v i ∈ U)
    (hglobal : (∑ g : G, v g) ∈ U) : v 1 ∈ U := by
  have h : (∑ i : I, blockNorm L v i) - (∑ g : G, v g) ∈ U := U.sub_mem (U.sum_mem (fun i _ => hsource i)) hglobal
  rw [signed_norm_fusion L v h1 hcover hI] at h
  have hc : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  rw [← Nat.cast_smul_eq_nsmul ℚ] at h
  have h' := U.smul_mem (k : ℚ)⁻¹ h
  simpa [smul_smul, hc] using h'

/-- Explicit original native cycle, not just membership in a span.
In a geometric instantiation the Z_i are proper-subquotient
pullbacks and Ztotal is synthesized by deck-coset navigation. -/
theorem explicit_native_subgroup_return
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] V) (L : I → Finset G) (v : G → V)
    (k : ℕ) (hk : k ≠ 0)
    (h1 : ∀ i, (1 : G) ∈ L i)
    (hcover : ∀ g ≠ 1, ((Finset.univ : Finset I).filter
      (fun i => g ∈ L i)).card = 1)
    (hI : Fintype.card I = k+1)
    (Z : I → A) (Ztotal : A)
    (hZ : ∀ i, cl (Z i) = blockNorm L v i)
    (hZtotal : cl Ztotal = ∑ g : G, v g) :
    cl ((k : ℚ)⁻¹ • ((∑ i : I, Z i) - Ztotal)) = v 1 := by
  rw [map_smul, map_sub, map_sum, hZtotal]
  simp only [hZ]
  rw [signed_norm_fusion L v h1 hcover hI, ← Nat.cast_smul_eq_nsmul ℚ]
  have hc : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  simp [smul_smul, hc]

end SourceReturn

section PrimeWaves

variable (p : ℕ) [Fact p.Prime]

/-- The p finite slopes plus the vertical slope, in the owner's
emergent two-coordinate cardinal chart. -/
def slopeLine (i : Option (ZMod p)) :
    Finset (Multiplicative (ZMod p × ZMod p)) := by
  classical
  exact Finset.univ.filter fun z =>
    match i with
    | none => z.toAdd.1 = 0
    | some m => z.toAdd.2 = m * z.toAdd.1

theorem one_mem_slopeLine (i : Option (ZMod p)) :
    (1 : Multiplicative (ZMod p × ZMod p)) ∈ slopeLine p i := by
  cases i <;> simp [slopeLine]

theorem unique_slopeLine (z : Multiplicative (ZMod p × ZMod p)) (hz : z ≠ 1) :
    ((Finset.univ : Finset (Option (ZMod p))).filter
      (fun i => z ∈ slopeLine p i)).card = 1 := by
  classical
  by_cases hx : z.toAdd.1 = 0
  · have hy : z.toAdd.2 ≠ 0 := by
      intro hy
      apply hz
      exact congrArg Multiplicative.ofAdd (Prod.ext hx hy)
    have h : ((Finset.univ : Finset (Option (ZMod p))).filter
      (fun i => z ∈ slopeLine p i)) = {none} := by
      ext i
      cases i <;> simp [slopeLine, hx, hy]
    rw [h, Finset.card_singleton]
  · have h : ((Finset.univ : Finset (Option (ZMod p))).filter
      (fun i => z ∈ slopeLine p i)) =
      {some (z.toAdd.2 / z.toAdd.1)} := by
      ext i
      cases i with
      | none => simp [slopeLine, hx]
      | some a =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          slopeLine, Finset.mem_singleton, Option.some.injEq]
        constructor
        · intro h
          exact ((div_eq_iff hx).2 h).symm
        · intro h
          rw [h, div_mul_cancel₀ _ hx]
    rw [h, Finset.card_singleton]

/-- The exact p-charge fusion for every prime and every vector-valued
address function, so it holds for every actual deck representation. -/
theorem prime_slope_fusion (v : Multiplicative (ZMod p × ZMod p) → V) :
    (∑ i : Option (ZMod p), blockNorm (slopeLine p) v i) -
      (∑ z : Multiplicative (ZMod p × ZMod p), v z) = p • v 1 := by
  apply signed_norm_fusion _ _ (one_mem_slopeLine p) (unique_slopeLine p)
  simp

end PrimeWaves

#print axioms sum_blockNorms
#print axioms signed_norm_fusion
#print axioms source_of_subgroup_norms
#print axioms explicit_native_subgroup_return
#print axioms prime_slope_fusion

end GSTOwnerSubgroupWaveFusion
