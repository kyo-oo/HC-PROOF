import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace GSTNativeFiniteJetDescent

variable {A B K : Type*} [CommRing A] [CommRing B]

theorem finiteJet_contraction (f : A →+* B) (J : Ideal A) (Q : Ideal B)
    (hs : Function.Surjective ((Ideal.Quotient.mk Q).comp f))
    (hker : Ideal.comap f Q ≤ J) :
    Ideal.comap f (Ideal.map f J) = J := by
  apply le_antisymm _ (Ideal.map_le_iff_le_comap.mp le_rfl)
  intro x hx
  change f x ∈ Ideal.map f J at hx
  have hx' : ((Ideal.Quotient.mk Q).comp f) x ∈ Ideal.map ((Ideal.Quotient.mk Q).comp f) J := by
    rw [← Ideal.map_map]
    exact Ideal.mem_map_of_mem (Ideal.Quotient.mk Q) hx
  obtain ⟨y,hy,hxy⟩ := (Ideal.mem_map_iff_of_surjective _ hs).mp hx'
  have hd : x-y ∈ Ideal.comap f Q := by
    change f (x-y) ∈ Q
    rw [map_sub]
    exact (Ideal.Quotient.eq (I := Q)).mp hxy.symm
  simpa only [sub_add_cancel] using J.add_mem (hker hd) hy

variable [Field K] [Algebra K A] [Algebra K B]

noncomputable def finiteJet_quotientEquiv (φ : A →ₐ[K] B) (J : Ideal A) (Q : Ideal B)
    (hs : Function.Surjective ((Ideal.Quotient.mk Q).comp φ.toRingHom))
    (hker : Ideal.comap φ.toRingHom Q ≤ J)
    (hQ : Q ≤ Ideal.map φ.toRingHom J) :
    (A ⧸ J) ≃ₗ[K] (B ⧸ Ideal.map φ.toRingHom J) := by
  let g : A →ₐ[K] (B ⧸ Ideal.map φ.toRingHom J) :=
    (Ideal.Quotient.mkₐ K (Ideal.map φ.toRingHom J)).comp φ
  let F : (A ⧸ J) →ₐ[K] (B ⧸ Ideal.map φ.toRingHom J) :=
    Ideal.Quotient.liftₐ J g (fun a ha => by
      change Ideal.Quotient.mk _ (φ a) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem φ.toRingHom ha))
  refine LinearEquiv.ofBijective F.toLinearMap ⟨?_,?_⟩
  · intro a b hab
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk (Ideal.map φ.toRingHom J) (φ x) =
      Ideal.Quotient.mk (Ideal.map φ.toRingHom J) (φ y) at hab
    apply Ideal.Quotient.eq.mpr
    rw [← finiteJet_contraction φ.toRingHom J Q hs hker]
    change φ (x-y) ∈ Ideal.map φ.toRingHom J
    rw [map_sub]
    exact Ideal.Quotient.eq.mp hab
  · intro b
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨x,hx⟩ := hs (Ideal.Quotient.mk Q y)
    refine ⟨Ideal.Quotient.mk J x, ?_⟩
    change Ideal.Quotient.mk (Ideal.map φ.toRingHom J) (φ x) =
      Ideal.Quotient.mk (Ideal.map φ.toRingHom J) y
    exact Ideal.Quotient.eq.mpr (hQ (Ideal.Quotient.eq.mp hx))

theorem finiteJet_finrank (φ : A →ₐ[K] B) (J : Ideal A) (Q : Ideal B)
    (hs : Function.Surjective ((Ideal.Quotient.mk Q).comp φ.toRingHom))
    (hker : Ideal.comap φ.toRingHom Q ≤ J)
    (hQ : Q ≤ Ideal.map φ.toRingHom J) :
    Module.finrank K (A ⧸ J) = Module.finrank K (B ⧸ Ideal.map φ.toRingHom J) :=
  (finiteJet_quotientEquiv φ J Q hs hker hQ).finrank_eq

end GSTNativeFiniteJetDescent
