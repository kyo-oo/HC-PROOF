import Mathlib.Algebra.Field.Rat
import GSTNativeDetectorCyclePairing
import Mathlib.Tactic.Abel

/-!
Relative subdivision/prism comparison. All smallness/preservation receipts are
for actual chains, not surrogate homology classes. In degree n the chart
comparison uses A = C(U) + C(V), V = C(X \\ {x}); the degree-specific
intersection theorem identifies the genuine chart complement.
-/
namespace GSTNativeRelativeSmallChainExcisionCore
variable {L M N : Type*} [AddCommGroup L] [Module ℚ L]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

/-- Every ambient relative cycle has a small representative by one subdivision
and the compatible prism. -/
theorem relative_cycle_small
    (d : M →ₗ[ℚ] L) (b : N →ₗ[ℚ] M)
    (A V : Submodule ℚ M) (V0 : Submodule ℚ L)
    (c : M) (hc : d c ∈ V0)
    (S0 : L →ₗ[ℚ] L) (S1 : M →ₗ[ℚ] M)
    (P0 : L →ₗ[ℚ] M) (P1 : M →ₗ[ℚ] N)
    (hS : S1 c ∈ A)
    (hchain : d.comp S1 = S0.comp d)
    (hSV : ∀ z ∈ V0, S0 z ∈ V0)
    (hPV : ∀ z ∈ V0, P0 z ∈ V)
    (hprism : c - S1 c = b (P1 c) + P0 (d c)) :
    ∃ a ∈ A, d a ∈ V0 ∧ ∃ v ∈ V, ∃ t : N, c = a + b t + v := by
  refine ⟨S1 c, hS, ?_, P0 (d c), hPV _ hc, P1 c, ?_⟩
  · have h := LinearMap.congr_fun hchain c
    change d (S1 c) = S0 (d c) at h
    rw [h]
    exact hSV _ hc
  · calc
      c = S1 c + (c - S1 c) := by abel
      _ = S1 c + b (P1 c) + P0 (d c) := by rw [hprism]; abel

/-- An ambient relative filling of a small relative cycle can itself be made
small. The prism must preserve the actual small-chain subspace. -/
theorem relative_filling_small
    (d : M →ₗ[ℚ] L) (b : N →ₗ[ℚ] M)
    (A V : Submodule ℚ M) (A2 : Submodule ℚ N) (V0 : Submodule ℚ L)
    (c : M) (hcA : c ∈ A) (hcV : d c ∈ V0)
    (y : N) (v : M) (hv : v ∈ V) (hc : c = b y + v)
    (S1 : M →ₗ[ℚ] M) (S2 : N →ₗ[ℚ] N)
    (P0 : L →ₗ[ℚ] M) (P1 : M →ₗ[ℚ] N)
    (hSb : S2 y ∈ A2)
    (hPA : ∀ z ∈ A, P1 z ∈ A2)
    (hSV : ∀ z ∈ V, S1 z ∈ V)
    (hPV : ∀ z ∈ V0, P0 z ∈ V)
    (hchain : S1.comp b = b.comp S2)
    (hprism : c - S1 c = b (P1 c) + P0 (d c)) :
    ∃ t ∈ A2, ∃ w ∈ V, c = b t + w := by
  refine ⟨S2 y + P1 c, A2.add_mem hSb (hPA _ hcA),
    S1 v + P0 (d c), V.add_mem (hSV _ hv) (hPV _ hcV), ?_⟩
  have h := LinearMap.congr_fun hchain y
  change S1 (b y) = b (S2 y) at h
  have he : S1 c = b (S2 y) + S1 v := by rw [hc, map_add, h]
  calc
    c = S1 c + (c - S1 c) := by abel
    _ = b (S2 y) + S1 v + (b (P1 c) + P0 (d c)) := by rw [hprism, he]
    _ = b (S2 y + P1 c) + (S1 v + P0 (d c)) := by rw [map_add]; abel

/-- Project a small relative cycle to the chart. Its boundary now lies in
the genuine chart/complement intersection. -/
theorem chart_cycle
    (d : M →ₗ[ℚ] L)
    (U V : Submodule ℚ M) (U0 V0 : Submodule ℚ L)
    (hU : ∀ z ∈ U, d z ∈ U0) (hV : ∀ z ∈ V, d z ∈ V0)
    (c : M) (hc : c ∈ U ⊔ V) (hd : d c ∈ V0) :
    ∃ u ∈ U, d u ∈ U0 ⊓ V0 ∧ ∃ v ∈ V, c = u + v := by
  rcases Submodule.mem_sup.mp hc with ⟨u, hu, v, hv, he⟩
  refine ⟨u, hu, ?_, v, hv, he.symm⟩
  change d u ∈ U0 ∧ d u ∈ V0
  refine ⟨hU _ hu, ?_⟩
  have h : d u = d c - d v := by rw [← he, map_add]; abel
  rw [h]
  exact V0.sub_mem hd (hV _ hv)

/-- Restrict a relative small filling to a chart filling. A chart cycle cannot
accidentally be killed by leaving its genuine chart complement. -/
theorem chart_filling
    (b : N →ₗ[ℚ] M) (U V : Submodule ℚ M) (U2 V2 : Submodule ℚ N)
    (hU : ∀ z ∈ U2, b z ∈ U) (hV : ∀ z ∈ V2, b z ∈ V)
    (c : M) (hc : c ∈ U) (y : N) (hy : y ∈ U2 ⊔ V2)
    (v : M) (hv : v ∈ V) (he : c = b y + v) :
    ∃ t ∈ U2, ∃ w ∈ U ⊓ V, c = b t + w := by
  rcases Submodule.mem_sup.mp hy with ⟨t, ht, r, hr, htr⟩
  refine ⟨t, ht, b r + v, ?_, ?_⟩
  · change b r + v ∈ U ∧ b r + v ∈ V
    refine ⟨?_, V.add_mem (hV _ hr) hv⟩
    have h : b r + v = c - b t := by rw [he, ← htr, map_add]; abel
    rw [h]
    exact U.sub_mem hc (hU _ ht)
  · rw [he, ← htr, map_add]
    abel

#print axioms relative_cycle_small
#print axioms relative_filling_small
#print axioms chart_cycle
#print axioms chart_filling
end GSTNativeRelativeSmallChainExcisionCore
