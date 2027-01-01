import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace GSTNativePhaseColorIdeal
variable {R : Type*} [CommRing R]

/-- A product vanishing on the reduced common cut has a positive power
in the full scheme ideal, including its nilpotent structure. -/
theorem positive_power_into_cut (I J : Ideal R) (u₀ v₀ : R)
    (h : u₀ * v₀ ∈ (I ⊔ J).radical) :
    ∃ N : ℕ, 0 < N ∧ u₀^N * v₀^N ∈ I ⊔ J := by
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h
  refine ⟨n+1, Nat.succ_pos n, ?_⟩
  rw [← mul_pow, pow_succ, mul_comm]
  exact Ideal.mul_mem_left _ _ hn

/-- The same square-root polynomial splits over both actual cut ideals. -/
theorem common_split (I J : Ideal R) (u v : R)
    (h : u * v ∈ I ⊔ J) :
    ∃ U V s : R, U ∈ I ∧ V ∈ J ∧
      s = (u+v)^2 + U ∧ s = (u-v)^2 + V := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
  refine ⟨-(4*a), 4*b, (u+v)^2-(4*a), I.neg_mem (I.mul_mem_left 4 ha),
    J.mul_mem_left 4 hb, ?_, ?_⟩
  · ring
  · have h4 : 4 * (u*v) = 4 * (a+b) := congrArg (fun z : R => 4*z) hab.symm
    calc
      (u+v)^2-4*a = (u-v)^2 + 4*(u*v)-4*a := by ring
      _ = (u-v)^2+4*b := by rw [h4]; ring

/-- The sign can be checked over any actual field-valued read; powers
preserve the zero versus nonzero tests. -/
theorem positive_read {K : Type*} [Field K] (f : R →+* K)
    (u v : R) (N : ℕ) (hN : 0 < N) (hu : f u ≠ 0) (hv : f v = 0) :
    f (u^N+v^N) ≠ 0 ∧ f (u^N-v^N) / f (u^N+v^N) = 1 := by
  have huN : f u ^ N ≠ 0 := pow_ne_zero _ hu
  rw [map_add,map_sub,map_pow,map_pow,hv, zero_pow hN.ne',add_zero,sub_zero]
  exact ⟨huN, div_self huN⟩

theorem negative_read {K : Type*} [Field K] (f : R →+* K)
    (u v : R) (N : ℕ) (hN : 0 < N) (hu : f u = 0) (hv : f v ≠ 0) :
    f (u^N+v^N) ≠ 0 ∧ f (u^N-v^N) / f (u^N+v^N) = -1 := by
  have hvN : f v ^ N ≠ 0 := pow_ne_zero _ hv
  rw [map_add,map_sub,map_pow,map_pow,hu, zero_pow hN.ne',zero_add,zero_sub]
  exact ⟨hvN, by rw [neg_div, div_self hvN]⟩

/-- A simultaneous read theorem over arbitrary finite or infinite
prime banks, with no assumption that the common cut is reduced. -/
theorem radical_phase_color (I J : Ideal R) (u₀ v₀ : R)
    (h : u₀ * v₀ ∈ (I ⊔ J).radical) :
    ∃ (N : ℕ) (s : R), 0 < N ∧
      s - (u₀^N+v₀^N)^2 ∈ I ∧ s - (u₀^N-v₀^N)^2 ∈ J ∧
      (∀ P : Ideal R, P.IsPrime → v₀ ∈ P → u₀ ∉ P →
        u₀^N+v₀^N ∉ P ∧ (u₀^N-v₀^N)-(u₀^N+v₀^N) ∈ P) ∧
      (∀ P : Ideal R, P.IsPrime → u₀ ∈ P → v₀ ∉ P →
        u₀^N+v₀^N ∉ P ∧ (u₀^N-v₀^N)+(u₀^N+v₀^N) ∈ P) := by
  obtain ⟨N, hN, hp⟩ := positive_power_into_cut I J u₀ v₀ h
  obtain ⟨U,V,s,hU,hV,hsA,hsB⟩ := common_split I J (u₀^N) (v₀^N) hp
  refine ⟨N,s,hN,?_,?_,?_,?_⟩
  · rwa [hsA, add_sub_cancel_left]
  · rwa [hsB, add_sub_cancel_left]
  · intro P hP hv hu
    have hvN := (hP.pow_mem_iff_mem N hN).2 hv
    refine ⟨?_,?_⟩
    · intro hs
      apply hu
      apply (hP.pow_mem_iff_mem N hN).mp
      simpa using P.sub_mem hs hvN
    · convert P.mul_mem_left (-2) hvN using 1
      ring
  · intro P hP hu hv
    have huN := (hP.pow_mem_iff_mem N hN).2 hu
    refine ⟨?_,?_⟩
    · intro hs
      apply hv
      apply (hP.pow_mem_iff_mem N hN).mp
      simpa using P.sub_mem hs huN
    · convert P.mul_mem_left 2 huN using 1
      ring

end GSTNativePhaseColorIdeal

#print axioms GSTNativePhaseColorIdeal.positive_power_into_cut
#print axioms GSTNativePhaseColorIdeal.common_split
#print axioms GSTNativePhaseColorIdeal.positive_read
#print axioms GSTNativePhaseColorIdeal.negative_read
#print axioms GSTNativePhaseColorIdeal.radical_phase_color
