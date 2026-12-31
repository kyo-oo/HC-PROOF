import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push

/-!
# Exact native quiet compression

The universal per-line "quiet" demand in Astra's closure is stronger
than preserving the finite earlier-pulse order. On the actual jointly
silent subspace it forces a single scalar, not independent per-pulse
rescalings. The remaining two coordinates give a precise low-rank
correction, not an assumed geometric correspondence license.
-/
noncomputable section

namespace GSTNativeQFluxQuietCompression

variable {H : Type*} [AddCommGroup H] [Module ℚ H]

/-- A linear operator preserving every individual line of K has a single
scalar on all of K, including K=0. No rank or dimension premise. -/
theorem common_quiet_scalar (K : Submodule ℚ H) (T : Module.End ℚ H)
    (quiet : ∀ v ∈ K, ∃ c : ℚ, T v = c • v) :
    ∃ c : ℚ, ∀ v ∈ K, T v = c • v := by
  classical
  by_cases empty : ∀ v ∈ K, v = 0
  · refine ⟨0, ?_⟩
    intro v hv
    rw [empty v hv, map_zero, smul_zero]
  · push_neg at empty
    obtain ⟨x,hx,hx0⟩ := empty
    obtain ⟨c,hc⟩ := quiet x hx
    refine ⟨c, ?_⟩
    intro y hy
    obtain ⟨d,hd⟩ := quiet y hy
    obtain ⟨e,he⟩ := quiet (x+y) (K.add_mem hx hy)
    rw [map_add,hc,hd,smul_add] at he
    have hrel : (d-e) • y = (e-c) • x := by
      rw [sub_smul,sub_smul]
      calc
        _ = (c • x + d • y) - (c • x + e • y) := by abel
        _ = (e • x + e • y) - (c • x + e • y) := by rw [he]
        _ = _ := by abel
    by_cases hde : d = e
    · have hzero : (e-c) • x = 0 := by simpa [hde] using hrel.symm
      have hec : e = c := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hx0)
      simpa [hde,hec] using hd
    · have hA : (d-e) • T y = (e-c) • T x :=
        by simpa only [map_smul] using congrArg T hrel
      rw [hc] at hA
      have hEq : (d-e) • T y = (d-e) • (c • y) := by
        calc
          _ = (e-c) • (c • x) := hA
          _ = c • ((e-c) • x) := smul_comm _ _ _
          _ = c • ((d-e) • y) := by rw [hrel]
          _ = _ := smul_comm _ _ _
      have cancel := congrArg (fun w : H => ((d-e)⁻¹ : ℚ) • w) hEq
      have hr : (d-e)⁻¹ * ((d-e) * c) = c := by
        rw [← mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr hde),one_mul]
      simpa only [smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hde),one_smul,hr] using cancel

/-- On a native span W with one genuine q-silent pivot, quiet produces
an exact rank-one correction if q annihilates all of W. -/
theorem silent_span_rank_one (W : Submodule ℚ H) (q d : H →ₗ[ℚ] ℚ)
    (T : Module.End ℚ H) (z : H) (hz : z ∈ W)
    (dq : d z = 1) (blind : ∀ v ∈ W, q v = 0)
    (quiet : ∀ v ∈ W, q v = 0 → d v = 0 → ∃ c : ℚ, T v = c • v) :
    ∃ c : ℚ, ∀ v ∈ W, T v = c • v + d v • (T z - c • z) := by
  let K := W ⊓ LinearMap.ker d
  have hquiet : ∀ v ∈ K, ∃ c : ℚ, T v = c • v := by
    intro v hv
    exact quiet v hv.1 (blind v hv.1) hv.2
  obtain ⟨c,hc⟩ := common_quiet_scalar K T hquiet
  refine ⟨c, ?_⟩
  intro v hv
  let w := v - d v • z
  have hw : w ∈ K := by
    refine ⟨W.sub_mem hv (W.smul_mem _ hz), ?_⟩
    change d (v-d v • z) = 0
    simp [dq]
  have h := hc w hw
  change T (v-d v • z) = c • (v-d v • z) at h
  rw [map_sub,map_smul,smul_sub,smul_comm c (d v) z] at h
  rw [smul_sub]
  calc
    T v = (T v - d v • T z) + d v • T z := by abel
    _ = _ := by rw [h]; abel

/-- Two actual normalized probe atoms give the exact rank-two form of a
quiet word. These normalization receipts are independent geometric reads
if this is to be used for an actual licensed action. -/
theorem exact_two_probe_form (W : Submodule ℚ H) (q d : H →ₗ[ℚ] ℚ)
    (T : Module.End ℚ H) (z b : H) (hz : z ∈ W) (hb : b ∈ W)
    (qz : q z = 0) (dz : d z = 1) (qb : q b = 1) (db : d b = 0)
    (quiet : ∀ v ∈ W, q v = 0 → d v = 0 → ∃ c : ℚ, T v = c • v) :
    ∃ c : ℚ, ∀ v ∈ W,
      T v = c • v + q v • (T b - c • b) + d v • (T z - c • z) := by
  let K := W ⊓ LinearMap.ker q ⊓ LinearMap.ker d
  have hquiet : ∀ v ∈ K, ∃ c : ℚ, T v = c • v := by
    intro v hv
    exact quiet v hv.1.1 hv.1.2 hv.2
  obtain ⟨c,hc⟩ := common_quiet_scalar K T hquiet
  refine ⟨c,?_⟩
  intro v hv
  let w := v - q v • b - d v • z
  have hw : w ∈ K := by
    refine ⟨⟨W.sub_mem (W.sub_mem hv (W.smul_mem _ hb)) (W.smul_mem _ hz),?_⟩,?_⟩
    · change q (v-q v • b-d v • z) = 0
      simp [qb,qz]
    · change d (v-q v • b-d v • z) = 0
      simp [db,dz]
  have h := hc w hw
  change T (v-q v • b-d v • z) = c • (v-q v • b-d v • z) at h
  rw [map_sub,map_sub,map_smul,map_smul,smul_sub,smul_sub,
    smul_comm c (q v) b,smul_comm c (d v) z] at h
  rw [smul_sub,smul_sub]
  calc
    T v = (T v - q v • T b - d v • T z) + q v • T b + d v • T z := by abel
    _ = _ := by rw [h]; abel

/-- The exact scalar condition needed by Astra's transfer-hit proof is
only vanishing on one doubly-cancelled pair. No line invariance or full
quietness premise is needed. A hit also forces the second read of w. -/
theorem transfer_from_one_cancellation (q d : H →ₗ[ℚ] ℚ)
    (T : Module.End ℚ H) (z w : H) (dz : d z ≠ 0)
    (hit : q (T w) ≠ 0)
    (cancel : q (T (d z • w - d w • z)) = 0) :
    d w ≠ 0 ∧ q (T z) ≠ 0 := by
  simp only [map_sub,map_smul,smul_eq_mul] at cancel
  have hn : d z * q (T w) ≠ 0 := mul_ne_zero dz hit
  have he := sub_eq_zero.mp cancel
  constructor
  · intro h
    exact hn (by rw [he,h,zero_mul])
  · intro h
    exact hn (by rw [he,h,mul_zero])

/-- Genuine realizations never escape an annihilator of the actual
native image. This also forbids a two-atom determinant signal. -/
theorem realized_blind {C : Type*} [AddCommGroup C] [Module ℚ C]
    (cl : C →ₗ[ℚ] H) (N : Module.End ℚ C) (T : Module.End ℚ H)
    (natural : ∀ v, cl (N v) = T (cl v))
    (q : H →ₗ[ℚ] ℚ) (blind : ∀ v, q (cl v) = 0) (z : C) :
    q (T (cl z)) = 0 := by rw [← natural]; exact blind _

/-- A correspondence supported only on a chosen bank cannot create a
rank-one operator if a bank class is spanned by classes of atoms on which
the actual native operator is zero. This is the exact relation-invariance
test for a localized finite-left geometric letter. -/
theorem localized_letter_silent {C : Type*} [AddCommGroup C] [Module ℚ C]
    (cl : C →ₗ[ℚ] H) (N : Module.End ℚ C) (T : Module.End ℚ H)
    (natural : ∀ v, cl (N v) = T (cl v))
    (s : Set C) (outside : ∀ v ∈ s, N v = 0)
    (z : C) (move : cl z ∈ Submodule.span ℚ (cl '' s)) :
    T (cl z) = 0 := by
  have hspan : Submodule.span ℚ (cl '' s) ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    change T (cl v) = 0
    rw [← natural,outside v hv,map_zero]
  exact hspan move

#print axioms common_quiet_scalar
#print axioms silent_span_rank_one
#print axioms exact_two_probe_form
#print axioms transfer_from_one_cancellation
#print axioms realized_blind
#print axioms localized_letter_silent

end GSTNativeQFluxQuietCompression
