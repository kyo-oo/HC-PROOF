import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Span.Basic

/-! GST ordered-channel elimination: no fixed chart, rank, or seed table.
A new channel is recovered from one fold of the previous channel by subtracting
earlier channels and dividing by a certified nonzero GST coefficient. -/

namespace GSTTriangularNativeOrbit

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

def channelPrefix (v : ℕ → F) (r : ℕ) : Submodule ℚ F :=
  Submodule.span ℚ (v '' Set.Iio r)

theorem channels_mem_orbitSpan
    (T : Module.End ℚ F) (orbit v : ℕ → F) (r : ℕ)
    (horbit : ∀ n, orbit (n + 1) = T (orbit n))
    (hstart : v 0 = orbit 0)
    (hstep : ∀ n, n + 1 < r → ∃ a : ℚ, a ≠ 0 ∧
      T (v n) - a • v (n + 1) ∈ channelPrefix v (n + 1)) :
    ∀ n, n < r → v n ∈ Submodule.span ℚ (Set.range orbit) := by
  let O := Submodule.span ℚ (Set.range orbit)
  have hmap : O.map T ≤ O := by
    change Submodule.map T (Submodule.span ℚ (Set.range orbit)) ≤ O
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨n + 1, horbit n⟩
  have hmem : ∀ n, n < r → v n ∈ O := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      cases n with
      | zero =>
        rw [hstart]
        exact Submodule.subset_span ⟨0, rfl⟩
      | succ k =>
        obtain ⟨a, ha, hremainder⟩ := hstep k hn
        have hprevious : v k ∈ O :=
          ih k (Nat.lt_succ_self k) (Nat.lt_trans (Nat.lt_succ_self k) hn)
        have hfold : T (v k) ∈ O :=
          hmap (Submodule.mem_map.mpr ⟨v k, hprevious, rfl⟩)
        have hprefix : channelPrefix v (k + 1) ≤ O := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j, hj, rfl⟩
          exact ih j hj (Nat.lt_trans hj hn)
        have hscaled : a • v (k + 1) ∈ O := by
          have hs := O.sub_mem hfold (hprefix hremainder)
          rwa [sub_sub_cancel] at hs
        have hsolve := O.smul_mem a⁻¹ hscaled
        rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at hsolve
  exact hmem

theorem span_orbit_eq_top
    (T : Module.End ℚ F) (orbit v : ℕ → F) (r : ℕ)
    (horbit : ∀ n, orbit (n + 1) = T (orbit n))
    (hstart : v 0 = orbit 0)
    (hstep : ∀ n, n + 1 < r → ∃ a : ℚ, a ≠ 0 ∧
      T (v n) - a • v (n + 1) ∈ channelPrefix v (n + 1))
    (hcover : channelPrefix v r = ⊤) :
    Submodule.span ℚ (Set.range orbit) = ⊤ := by
  let O := Submodule.span ℚ (Set.range orbit)
  have hmem := channels_mem_orbitSpan T orbit v r horbit hstart hstep
  have htotal : channelPrefix v r ≤ O := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact hmem j hj
  exact top_unique (hcover ▸ htotal)

#print axioms channels_mem_orbitSpan
#print axioms span_orbit_eq_top

end GSTTriangularNativeOrbit
