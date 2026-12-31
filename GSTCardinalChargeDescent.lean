module

public import Mathlib.Data.Set.Countable
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Combine the countable Chow profiles of GSTCardinalAlephOneChowDescent
with the separating read of GSTRelativeGramTrace. A profile indexes a
connected component, including the degree and denominator data. Only
flat readings, compared in a common target, are used. The geometric
profile laws are explicit fields, not derived here from scheme theory.
-/

public noncomputable section
namespace GSTCardinalChargeDescent

universe u v w
variable {A : Type u} {H : Type v} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup H] [Module ℚ H] {cl : A →ₗ[ℚ] H}

/-- A source family through the original world. An original-fiber point is
evaluated by the actual source map. No field mentions the desired class. -/
structure Family (cl : A →ₗ[ℚ] H) where
  Base : Type w
  origin : Base
  Profile : Type w
  countable : Countable Profile
  Point : Profile → Base → Type w
  original : ∀ p, Point p origin → A
  read : ∀ p b, Point p b → H
  at_origin : ∀ p z, read p origin z = cl (original p z)
  flat : ∀ p b c z t, read p b z = read p c t
  closed_image : ∀ p, {b | Nonempty (Point p b)}.Finite ∨ ∀ b, Nonempty (Point p b)

namespace Family
variable (F : Family.{u,v,w} cl)

/-- Discard only the profiles that miss the chosen fiber. -/
def exceptional : Set F.Base :=
  ⋃ p : F.Profile, {b | Nonempty (F.Point p b) ∧ ¬ Nonempty (F.Point p F.origin)}

theorem exceptional_countable : F.exceptional.Countable := by
  let _ := F.countable
  apply Set.countable_iUnion
  intro p
  rcases F.closed_image p with h | h
  · exact h.countable.mono (fun _ hx => hx.1)
  · exact Set.countable_empty.mono (fun _ hx => (hx.2 (h F.origin)).elim)

/-- One exceptional set works simultaneously for every point, class,
degree, denominator and test. The witness stays in the same component. -/
theorem return_point (b : F.Base) (hb : b ∉ F.exceptional)
    (p : F.Profile) (z : F.Point p b) :
    ∃ t : F.Point p F.origin, cl (F.original p t) = F.read p b z := by
  have ht : Nonempty (F.Point p F.origin) := by
    by_contra hn
    exact hb (Set.mem_iUnion.mpr ⟨p, ⟨⟨z⟩, hn⟩⟩)
  obtain ⟨t⟩ := ht
  exact ⟨t, (F.at_origin p t).symm.trans (F.flat p F.origin b t z)⟩

def responses (f : H →ₗ[ℚ] ℚ) : Set F.Base :=
  {b | ∃ p, ∃ z : F.Point p b, f (F.read p b z) ≠ 0}

/-- A single nonvanishing scalar probe produces a native point when its
responsive fibers cannot all belong to the common exceptional set. -/
theorem return_charged (f : H →ₗ[ℚ] ℚ) (h : ¬ (F.responses f).Countable) :
    ∃ p, ∃ t : F.Point p F.origin, f (cl (F.original p t)) ≠ 0 := by
  by_contra hn
  apply h
  apply F.exceptional_countable.mono
  rintro b ⟨p, z, hz⟩
  by_contra hb
  obtain ⟨t, ht⟩ := F.return_point b hb p z
  exact hn ⟨p, t, by rw [ht]; exact hz⟩

/-- A recurring component occurs on uncountably many distinct fibers. -/
def persistent (p : F.Profile) : Prop :=
  ¬ {b | Nonempty (F.Point p b)}.Countable

theorem persistent_hit (f : H →ₗ[ℚ] ℚ) (h : ¬ (F.responses f).Countable) :
    ∃ p, F.persistent p ∧ ∃ t : F.Point p F.origin, f (cl (F.original p t)) ≠ 0 := by
  let _ := F.countable
  let S (p : F.Profile) := {b | ∃ z : F.Point p b, f (F.read p b z) ≠ 0}
  have hp : ∃ p, ¬ (S p).Countable := by
    by_contra hn
    have hc : ∀ p, (S p).Countable := fun p => by
      by_contra hnc
      exact hn ⟨p, hnc⟩
    apply h
    apply (Set.countable_iUnion hc).mono
    rintro b ⟨p, z, hz⟩
    exact Set.mem_iUnion.mpr ⟨p, z, hz⟩
  obtain ⟨p, hp⟩ := hp
  have hper : F.persistent p := by
    intro hc
    exact hp (hc.mono (by
      rintro b ⟨z, _⟩
      exact ⟨z⟩))
  refine ⟨p, hper, ?_⟩
  by_contra hn
  apply hp
  apply F.exceptional_countable.mono
  rintro b ⟨z, hz⟩
  by_contra hb
  obtain ⟨t, ht⟩ := F.return_point b hb p z
  exact hn ⟨t, by rw [ht]; exact hz⟩

end Family

/-- Different probes may use unrelated families, profiles and source
classes. A failure yields one common charge before any family is chosen. -/
theorem native_or_uniform_charge (cl : A →ₗ[ℚ] H) (x : H) :
    (∃ a : A, cl a = x) ∨
    ∃ f : H →ₗ[ℚ] ℚ, f x ≠ 0 ∧ (∀ a, f (cl a) = 0) ∧
      ∀ F : Family.{u,v,w} cl, F.responses f ⊆ F.exceptional := by
  by_cases hx : x ∈ LinearMap.range cl
  · exact Or.inl hx
  obtain ⟨f, hf, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hk (a : A) : f (cl a) = 0 := by
    have ht : f (cl a) ∈ (LinearMap.range cl).map f := ⟨cl a, ⟨a, rfl⟩, rfl⟩
    rw [hm] at ht
    exact (Submodule.mem_bot ℚ).mp ht
  refine Or.inr ⟨f, hf, hk, ?_⟩
  rintro F b ⟨p, z, hz⟩
  by_contra hb
  obtain ⟨t, ht⟩ := F.return_point b hb p z
  exact hz (ht ▸ hk (F.original p t))

/-- The allowed geometric families are fixed before asking for the target.
Only points from recurring components are admitted as native generators. -/
def reserve (allowed : Set (Family.{u,v,w} cl)) : Submodule ℚ A :=
  Submodule.span ℚ {a | ∃ F ∈ allowed, ∃ p, F.persistent p ∧
    ∃ t : F.Point p F.origin, F.original p t = a}

/-- A finite rational packet in the selected native reserve, or a single
charge whose responses in every selected family are at most countable. -/
theorem packet_or_sparse_charge (allowed : Set (Family.{u,v,w} cl)) (x : H) :
    (∃ a ∈ reserve allowed, cl a = x) ∨
    ∃ f : H →ₗ[ℚ] ℚ, f x ≠ 0 ∧ ∀ F ∈ allowed, (F.responses f).Countable := by
  by_cases hx : x ∈ (reserve allowed).map cl
  · exact Or.inl (Submodule.mem_map.mp hx)
  obtain ⟨f, hf, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine Or.inr ⟨f, hf, ?_⟩
  intro F hF
  by_contra hn
  obtain ⟨p, hp, t, ht⟩ := F.persistent_hit f hn
  have ha : F.original p t ∈ reserve allowed :=
    Submodule.subset_span ⟨F, hF, p, hp, t, rfl⟩
  have hz : f (cl (F.original p t)) ∈ ((reserve allowed).map cl).map f :=
    ⟨_, ⟨_, ha, rfl⟩, rfl⟩
  rw [hm] at hz
  exact ht ((Submodule.mem_bot ℚ).mp hz)

/-- Only a scalar reading moves across each family. Neither the target nor
the entire cohomology of the original world needs to move across it. -/
def scalarReserve (cl : A →ₗ[ℚ] H)
    (allowed : ∀ f : H →ₗ[ℚ] ℚ, Set (Family.{u,0,w} (f.comp cl))) : Submodule ℚ A :=
  Submodule.span ℚ {a | ∃ f, ∃ F ∈ allowed f, ∃ p,
    (¬ {b | Nonempty (F.Point p b)}.Finite) ∧
    ∃ t : F.Point p F.origin, F.original p t = a}

/-- The exceptional set is finite for each individual profile, even on
countable bases. The union is countable for each family. -/
theorem scalar_packet_or_sparse_charge (cl : A →ₗ[ℚ] H)
    (allowed : ∀ f : H →ₗ[ℚ] ℚ, Set (Family.{u,0,w} (f.comp cl))) (x : H) :
    (∃ a ∈ scalarReserve cl allowed, cl a = x) ∨
    ∃ f : H →ₗ[ℚ] ℚ, f x ≠ 0 ∧ ∀ F ∈ allowed f,
      (∀ p, {b | ∃ z : F.Point p b, F.read p b z ≠ 0}.Finite) ∧
      {b | ∃ p, ∃ z : F.Point p b, F.read p b z ≠ 0}.Countable := by
  by_cases hx : x ∈ (scalarReserve cl allowed).map cl
  · exact Or.inl (Submodule.mem_map.mp hx)
  obtain ⟨f, hf, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine Or.inr ⟨f, hf, ?_⟩
  intro F hF
  let S (p : F.Profile) := {b | ∃ z : F.Point p b, F.read p b z ≠ 0}
  have hs (p : F.Profile) : (S p).Finite := by
    by_cases hp : {b | Nonempty (F.Point p b)}.Finite
    · apply hp.subset
      rintro b ⟨z, _⟩
      exact ⟨z⟩
    obtain ⟨t⟩ := (F.closed_image p).resolve_left hp F.origin
    have ha : F.original p t ∈ scalarReserve cl allowed :=
      Submodule.subset_span ⟨f, F, hF, p, hp, t, rfl⟩
    have hz : f (cl (F.original p t)) ∈ ((scalarReserve cl allowed).map cl).map f :=
      ⟨_, ⟨_, ha, rfl⟩, rfl⟩
    rw [hm] at hz
    have hzero : F.read p F.origin t = 0 :=
      (F.at_origin p t).trans ((Submodule.mem_bot ℚ).mp hz)
    apply Set.finite_empty.subset
    rintro b ⟨z, hne⟩
    exact (hne ((F.flat p b F.origin z t).trans hzero)).elim
  let _ := F.countable
  refine ⟨hs, (Set.countable_iUnion (fun p => (hs p).countable)).mono ?_⟩
  rintro b ⟨p, z, hz⟩
  exact Set.mem_iUnion.mpr ⟨p, z, hz⟩

#check scalar_packet_or_sparse_charge
#print axioms scalar_packet_or_sparse_charge
#check native_or_uniform_charge
#print axioms Family.exceptional_countable
#print axioms Family.return_point
#print axioms Family.return_charged
#print axioms native_or_uniform_charge
#print axioms Family.persistent_hit
#check packet_or_sparse_charge
#print axioms packet_or_sparse_charge
end GSTCardinalChargeDescent
end
