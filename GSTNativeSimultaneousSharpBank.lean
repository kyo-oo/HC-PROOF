import GSTNativePrimeJetBank
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic
noncomputable section
namespace GSTNativeSimultaneousSharpBank
open IsLocalRing GSTNativePrimeJetBank
section Local
variable {A ι : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- Actual normal generator families are stable under independent units
and second-order perturbations, by Nakayama. -/
theorem stable_normal_cut (f g u : ι → A)
    (hf : Ideal.span (Set.range f) = maximalIdeal A)
    (hu : ∀ i, IsUnit (u i))
    (hjet : ∀ i,g i-u i*f i ∈ (maximalIdeal A)^2) :
    Ideal.span (Set.range g) = maximalIdeal A := by
  let m := maximalIdeal A
  let N := Ideal.span (Set.range g)
  have hsub : N ≤ m := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hfi : f i ∈ m := by
      change f i ∈ maximalIdeal A
      rw [← hf]
      exact Ideal.subset_span ⟨i,rfl⟩
    have he : g i-u i*f i ∈ m := (Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0)) (hjet i)
    have h := m.add_mem he (m.mul_mem_left (u i) hfi)
    change g i ∈ m
    simpa only [sub_add_cancel] using h
  have hlarge : m ≤ N ⊔ m^2 := by
    have hmf : m = Ideal.span (Set.range f) := hf.symm
    conv_lhs => rw [hmf]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change f i ∈ N ⊔ m^2
    apply (Ideal.unit_mul_mem_iff_mem _ (hu i)).mp
    have hg0 : g i ∈ N := Ideal.subset_span ⟨i,rfl⟩
    have hle : N ≤ N ⊔ m^2 := le_sup_left
    have hg : g i ∈ N ⊔ m^2 := hle hg0
    have hr : m^2 ≤ N ⊔ m^2 := le_sup_right
    have hj : g i-u i*f i ∈ N ⊔ m^2 := hr (hjet i)
    have hh := (N ⊔ m^2).sub_mem hg hj
    simpa only [sub_sub_cancel] using hh
  have hfg : (m : Submodule A A).FG := m.fg_of_isNoetherianRing
  have hjac : m ≤ Ideal.jacobson (⊥ : Ideal A) := (jacobson_eq_maximalIdeal _ bot_ne_top).ge
  have hsmul : (m : Submodule A A) ≤ N ⊔ m • (m : Submodule A A) := by
    rw [Ideal.smul_eq_mul,← pow_two]
    exact hlarge
  exact hsub.antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac hsmul)
end Local

section Bank
variable {R B ι : Type*} [CommRing R] [Fintype B] [DecidableEq B]
variable (P : B → Ideal R) [∀ b,(P b).IsPrime]
variable [∀ b,IsNoetherianRing (Localization.AtPrime (P b))]

/-- One actual affine family gives the independently specified local
normal generator family at every bank point. No detector chooses a
different cut at each point, and no cohomological hit is assumed. -/
theorem simultaneous_localized_sharp_cut
    (hincomp : ∀ i j,i ≠ j → ¬ P j ≤ P i)
    (f : ∀ b,ι → Localization.AtPrime (P b))
    (hf : ∀ b,Ideal.span (Set.range (f b)) = maximalIdeal (Localization.AtPrime (P b))) :
    ∃ F : ι → R, ∀ b,
      (Ideal.span (Set.range F)).map (algebraMap R (Localization.AtPrime (P b))) =
        maximalIdeal (Localization.AtPrime (P b)) := by
  classical
  choose F hF using (fun i => independent_localized_jet_bank P hincomp (fun b => f b i) 2)
  refine ⟨F,?_⟩
  intro b
  choose u hu hjet using (fun i => hF i b)
  rw [Ideal.map_span,← Set.range_comp]
  exact stable_normal_cut (f b) (fun i => algebraMap R (Localization.AtPrime (P b)) (F i))
    u (hf b) hu hjet
end Bank
#print axioms stable_normal_cut
#print axioms simultaneous_localized_sharp_cut
end GSTNativeSimultaneousSharpBank
