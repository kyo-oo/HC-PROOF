/-! Research draft: full imported dependency cone not yet Lean-checked; underlying native algebraic route separately audited. Do not treat as universal source proof. -/
import GSTNativeForcedTwoTensor
import GSTNativeWorldtraceSourceReturn
import GSTNativeMod3PacketLift

/-! Exact native integral tensor-mask reconstruction for actual whole pulse
cycles. The class read is certified on each whole pulse independently; no
unknown target atom is supplied. The residual digit matrix need only span
modulo three. The unimodular inverse uses integer coefficients. -/
noncomputable section
namespace GSTNativeForcedTwoWorldtrace
open GSTNativeForcedTwoTensor GSTNativeWorldtraceSourceReturn
open scoped BigOperators

variable {ι M J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    [AddCommGroup M] [Module ℚ M]

theorem decode_weighted_heterogeneous (b : Module.Basis ι ℚ M)
    (a : J → ℤ) (d : J → ι → ℤ) :
    decode b (fun i => ∑ j, a j * d j i) =
      ∑ j, (a j : ℚ) • decode b (d j) := by
  unfold decode
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

variable {A : Type*} [AddCommGroup A] [Module ℚ A]
variable {n : ℕ}

abbrev BitAddress (n : ℕ) := Fin n → Bool

def inverseWeight (t s : BitAddress n) : ℤ :=
  ∏ i, inverseKernel (R := ℤ) (t i) (s i)

/-- All integral coordinates of one latent branch are recovered from the
whole geometric pulses, even when their unweighted sum cancels. -/
theorem native_branch_of_whole_reads
    (cl : A →ₗ[ℚ] M) (b : Module.Basis ι ℚ M)
    (c : BitAddress n → ι → ℤ) (P : BitAddress n → A)
    (hP : ∀ s, cl (P s) =
      decode b (fun i => tensorRead (pulseKernel (R := ℤ)) (fun t => c t i) s))
    (t : BitAddress n) :
    ∃ Z : A, cl Z = decode b (c t) := by
  refine ⟨∑ s, ((inverseWeight t s : ℤ) : ℚ) • P s, ?_⟩
  rw [map_sum]
  simp_rw [map_smul, hP]
  rw [← decode_weighted_heterogeneous]
  apply congrArg (decode b)
  funext i
  change tensorRead (inverseKernel (R := ℤ))
    (tensorRead (pulseKernel (R := ℤ)) (fun s => c s i)) t = c t i
  exact forced_two_tensor_inverse n (fun s => c s i) t

/-- The branch measurements need only generate each directed unit digit
modulo 3, with arbitrary integral errors. No rational inverse of the
source-coordinate matrix is used before the native worldtrace return. -/
theorem actual_source_of_full_digit_mask
    (cl : A →ₗ[ℚ] M) (W : Submodule ℚ M) (hW : W ≤ LinearMap.range cl)
    (b : Module.Basis ι ℚ (M ⧸ W))
    (c : BitAddress n → ι → ℤ) (P : BitAddress n → A)
    (hP : ∀ s, W.mkQ (cl (P s)) =
      decode b (fun i => tensorRead (pulseKernel (R := ℤ)) (fun t => c t i) s))
    (hdigit : ∀ j : ι, ∃ (a : BitAddress n → ℤ) (d : ι → ℤ), ∀ i,
      (∑ t, a t * c t i) = (if i = j then 1 else 0) + 3 * d i) :
    Function.Surjective cl := by
  classical
  let L := W.mkQ.comp cl
  have hP' : ∀ s, L (P s) =
      decode b (fun i => tensorRead (pulseKernel (R := ℤ)) (fun t => c t i) s) := hP
  have hbranches : ∀ t, ∃ Z : A, L Z = decode b (c t) :=
    native_branch_of_whole_reads L b c P hP'
  choose Z hZ using hbranches
  apply actual_source_of_residual_unit_digit_sources cl W hW b
  intro j
  obtain ⟨a,d,had⟩ := hdigit j
  refine ⟨∑ t, (a t : ℚ) • Z t, d, ?_⟩
  change L (∑ t, (a t : ℚ) • Z t) = _
  rw [map_sum]
  simp_rw [map_smul, hZ]
  rw [← decode_weighted_heterogeneous]
  have haddr :
      (fun i => ∑ t, a t * c t i) = fun i => (if i = j then 1 else 0) + 3 * d i :=
    funext had
  rw [haddr, decode_ternary_carry]
  have hu : decode b (fun i => if i = j then 1 else 0) = b j := by
    unfold decode
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne
      simp [hne]
    · simp
  rw [hu]

/-- The exact modular spanning receipt itself suffices; integer packets
are manufactured by native coefficient lifts. -/
theorem actual_source_of_mod3_span
    (cl : A →ₗ[ℚ] M) (W : Submodule ℚ M) (hW : W ≤ LinearMap.range cl)
    (b : Module.Basis ι ℚ (M ⧸ W))
    (c : BitAddress n → ι → ℤ) (P : BitAddress n → A)
    (hP : ∀ s, W.mkQ (cl (P s)) =
      decode b (fun i => tensorRead (pulseKernel (R := ℤ)) (fun t => c t i) s))
    (hspan : Submodule.span (ZMod 3) (Set.range (fun t i => (c t i : ZMod 3))) = ⊤) :
    Function.Surjective cl :=
  actual_source_of_full_digit_mask cl W hW b c P hP
    (GSTNativeMod3PacketLift.lift_mod3_unit_packets_of_span c hspan)

end GSTNativeForcedTwoWorldtrace
