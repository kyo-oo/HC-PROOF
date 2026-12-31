import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic
namespace GSTNativeBranchedConductorPushout
variable {U E S : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup E] [Module ℚ E] [AddCommGroup S] [Module ℚ S]
def relation (g : E →ₗ[ℚ] S) : E → (U × E) × S := fun e => ((0,e),-g e)
def assembly (g : E →ₗ[ℚ] S) : (U × E) × S → U × S := fun x => (x.1.1,g x.1.2 + x.2)
theorem relation_injective (g : E →ₗ[ℚ] S) : Function.Injective (relation (U:=U) g) := by
  intro e e' h
  exact congrArg (fun z : (U × E) × S => z.1.2) h
theorem assembly_surjective (g : E →ₗ[ℚ] S) : Function.Surjective (assembly (U:=U) g) := by
  intro z
  refine ⟨((z.1,0),z.2), ?_⟩
  simp [assembly]
theorem assembly_kernel_exact (g : E →ₗ[ℚ] S) (x : (U × E) × S) : assembly g x = 0 ↔ ∃ e, relation g e = x := by
  constructor
  · intro h
    have hu : x.1.1 = 0 := congrArg Prod.fst h
    have hs : g x.1.2 + x.2 = 0 := congrArg Prod.snd h
    have he : -g x.1.2 = x.2 := by
      calc
        -g x.1.2 = -g x.1.2 + (g x.1.2 + x.2) := by rw [hs, add_zero]
        _ = x.2 := by abel
    refine ⟨x.1.2, ?_⟩
    rcases x with ⟨⟨u,e⟩,s⟩
    simp only [Prod.fst, Prod.snd] at hu he ⊢
    simp [relation,hu,he]
  · rintro ⟨e,rfl⟩
    simp [assembly,relation]
section Closure
variable {N S W E N₁ S₁ W₁ E₂ N₂ V : Type*}
 [AddCommGroup N] [Module ℚ N] [AddCommGroup S] [Module ℚ S]
 [AddCommGroup W] [Module ℚ W] [AddCommGroup E] [Module ℚ E]
 [AddCommGroup N₁] [Module ℚ N₁] [AddCommGroup S₁] [Module ℚ S₁]
 [AddCommGroup W₁] [Module ℚ W₁] [AddCommGroup E₂] [Module ℚ E₂]
 [AddCommGroup N₂] [Module ℚ N₂] [AddCommGroup V] [Module ℚ V]
theorem closed_cycle_seam_lift
 (f : N →ₗ[ℚ] W) (j : S →ₗ[ℚ] W) (f₁ : N₁ →ₗ[ℚ] W₁) (j₁ : S₁ →ₗ[ℚ] W₁)
 (i : E →ₗ[ℚ] N₁) (g : E →ₗ[ℚ] S₁) (dN : N →ₗ[ℚ] N₁) (dS : S →ₗ[ℚ] S₁)
 (dW : W →ₗ[ℚ] W₁) (dE : E →ₗ[ℚ] E₂) (dN₁ : N₁ →ₗ[ℚ] N₂) (i₂ : E₂ →ₗ[ℚ] N₂)
 (hfn : ∀ y, dW (f y) = f₁ (dN y)) (hjs : ∀ s, dW (j s) = j₁ (dS s))
 (hsurj : ∀ z, ∃ y s, f y + j s = z)
 (hexact : ∀ y s, f₁ y + j₁ s = 0 → ∃ e, i e = y ∧ -g e = s)
 (hinj : Function.Injective i₂) (hinc : ∀ e, dN₁ (i e) = i₂ (dE e))
 (hsq : ∀ y, dN₁ (dN y) = 0) (z : W) (hz : dW z = 0) :
 ∃ y s e, f y + j s = z ∧ dN y = i e ∧ dS s = -g e ∧ dE e = 0 := by
  obtain ⟨y,s,hys⟩ := hsurj z
  have hseam : f₁ (dN y) + j₁ (dS s) = 0 := by
    rw [← hfn, ← hjs, ← map_add, hys, hz]
  obtain ⟨e, heN, heS⟩ := hexact (dN y) (dS s) hseam
  have hdE : dE e = 0 := by
    apply hinj
    rw [map_zero, ← hinc, heN, hsq]
  exact ⟨y,s,e,hys,heN.symm,heS.symm,hdE⟩
theorem closed_seam_ambient_read_zero
 (f : N →ₗ[ℚ] W) (j : S →ₗ[ℚ] W) (i : E →ₗ[ℚ] N₁) (g : E →ₗ[ℚ] S₁)
 (dN : N →ₗ[ℚ] N₁) (dS : S →ₗ[ℚ] S₁) (dE : E →ₗ[ℚ] E₂)
 (q : W →ₗ[ℚ] V) (θN : N₁ →ₗ[ℚ] V) (θS : S₁ →ₗ[ℚ] V) (ψ : E₂ →ₗ[ℚ] V)
 (hN : ∀ y, q (f y) = θN (dN y)) (hS : ∀ s, q (j s) = θS (dS s))
 (hseam : ∀ e, θN (i e) - θS (g e) = ψ (dE e))
 (z : W) (y : N) (s : S) (e : E)
 (hz : f y + j s = z) (hy : dN y = i e) (hs : dS s = -g e) (he : dE e = 0) : q z = 0 := by
  rw [← hz, map_add, hN, hS, hy, hs, map_neg, ← sub_eq_add_neg, hseam, he, map_zero]
end Closure
#print axioms assembly_kernel_exact
#print axioms closed_cycle_seam_lift
#print axioms closed_seam_ambient_read_zero
end GSTNativeBranchedConductorPushout
