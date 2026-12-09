import GSTHodgeNativeWorldtraceOrbit

/-!
# Mod-3 regular seed: one cyclic certificate condition

Wave-5 farm discovery (lane B8, Law 1). A single digit-regular seed
replaces all unit-digit witnesses: if the strict word's operator
transports the integral address lattice, and the address frame of the
first n orbit elements is invertible modulo 3, the orbit is
Krylov-cyclic.

The radix-3 windows of the owner's ternary source return are kept: for
the frozen fold `det T = -l*v`, digit regularity is `GL_n(F_3)`-covariant
under mod-3-unital folds, and for the three-channel fold the regular
seed locus is `{a ≢ 0} ∪ {b ≢ c mod 3}` (4/9 of residue classes), a
degenerate locus invisible to the classical rational-independence test.

Everything here is unconditional linear algebra over the CI-green
pieces `GSTHodgeNativeWorldtraceOrbit` and
`GSTNativeWorldtraceSourceReturn`; no new geometric axiom, no sorry.
-/

noncomputable section
open scoped BigOperators
open scoped Classical

open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTNativeWorldtraceSourceReturn
open GSTNativeWorldtraceCurvature

namespace GSTMod3RegularSeed

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]

/-! ## Rational-linear extension of the address decode map -/

/-- The rational-linear extension of the integral address decode map. -/
def decodeQ (b : Module.Basis ι ℚ M) (v : ι → ℚ) : M := ∑ i, v i • b i

theorem decode_eq_decodeQ (b : Module.Basis ι ℚ M) (a : ι → ℤ) :
    decode b a = decodeQ b (fun i => (a i : ℚ)) := by
  rfl

theorem cast_int_sum (g : ι → ℤ) :
    ((∑ k, g k : ℤ) : ℚ) = ∑ k, (g k : ℚ) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Int.cast_add, ih]

theorem decodeQ_indicator (b : Module.Basis ι ℚ M) (j : ι) :
    decodeQ b (fun i => if i = j then 1 else 0) = b j := by
  classical
  unfold decodeQ
  have h : ∀ i ∈ (Finset.univ : Finset ι),
      (if i = j then (1 : ℚ) else 0) • b i = if i = j then b i else 0 := by
    intro i _
    by_cases h : i = j <;> simp [h]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  simp

theorem decode_indicator [DecidableEq ι] (b : Module.Basis ι ℚ M) (j : ι) :
    decode b (fun i => if i = j then 1 else 0) = b j := by
  classical
  unfold decode
  dsimp only
  have h : ∀ i ∈ (Finset.univ : Finset ι),
      (Int.cast (if i = j then (1 : ℤ) else 0) : ℚ) • b i = if i = j then b i else 0 := by
    intro i _
    by_cases h : i = j <;> simp [h]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  simp

theorem decode_three_smul (b : Module.Basis ι ℚ M) (d : ι → ℤ) :
    decode b (fun i => 3 * d i) = (3 : ℚ) • decode b d := by
  unfold decode
  push_cast
  simp only [smul_smul, Finset.smul_sum]

/-! ## The mod-3 unit solve -/

/-- An integer frame with invertible-mod-3 determinant reaches every
unit vector modulo 3 by an integral combination. -/
theorem exists_mod3_unit_solve {n : ℕ} (F : Matrix (Fin n) (Fin n) ℤ)
    (hdet : F.det % (3 : ℤ) ≠ 0) (j : Fin n) :
    ∃ c d : Fin n → ℤ,
      ∀ i, (∑ k, F i k * c k) = (if i = j then 1 else 0) + 3 * d i := by
  classical
  have hadj : ∀ (i k : Fin n), (∑ x, F i x * F.adjugate x k)
      = (if i = k then F.det else 0) := by
    intro i k
    have h1 : (F * F.adjugate) i k = (if i = k then F.det else 0) := by
      rw [Matrix.mul_adjugate]
      simp [Matrix.one_apply]
    simpa [Matrix.mul_apply] using h1
  have hu : F.det % (3 : ℤ) = 1 ∨ F.det % (3 : ℤ) = 2 := by omega
  have hu1 : ∃ t s : ℤ, t * F.det = 1 + 3 * s := by
    rcases hu with hu | hu
    · exact ⟨1, (F.det - 1) / 3, by omega⟩
    · exact ⟨2, (2 * F.det - 1) / 3, by omega⟩
  obtain ⟨t, s, hts⟩ := hu1
  refine ⟨fun k => t * F.adjugate k j, fun i => s * (if i = j then 1 else 0), ?_⟩
  intro i
  have hsum : (∑ k, F i k * (t * F.adjugate k j))
      = t * F.det * (if i = j then 1 else 0) := by
    have hstep : ∀ k : Fin n, F i k * (t * F.adjugate k j)
        = t * (F i k * F.adjugate k j) := by
      intro k; ring
    rw [Finset.sum_congr rfl (fun k _ => hstep k), ← Finset.mul_sum, hadj i j]
    split_ifs <;> ring
  rw [hsum, hts]
  by_cases h : i = j
  · simp only [if_pos h]; ring
  · simp only [if_neg h]; ring

/-! ## The address frame combination identity -/

/-- Solving the address frame with integral coefficients produces, inside
the rational span of the columns, a vector with any prescribed unit-digit
residual. -/
theorem decodeQ_frame_sum {n : ℕ} (b : Module.Basis (Fin n) ℚ M)
    (F : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) :
    decodeQ b (fun i => ∑ k, (F i k : ℚ) * (c k : ℚ))
      = ∑ k, (c k : ℚ) • decodeQ b (fun i => (F i k : ℚ)) := by
  classical
  unfold decodeQ
  have hL : ∀ i : Fin n, (∑ k, (F i k : ℚ) * (c k : ℚ)) • b i
      = ∑ k, ((F i k : ℚ) * (c k : ℚ)) • b i := by
    intro i
    rw [← Finset.sum_smul]
  rw [Finset.sum_congr rfl (fun i _ => hL i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, mul_comm]

/-! ## The main law -/

/-- One digit-regular seed. If the word's operator transports the
integral address lattice (`PreservesCarry`), the first `n` orbit
elements have integral addresses whose frame `F` is invertible modulo
3, then the certificate is Krylov-cyclic: the whole unit-digit witness
request of the owner's ternary return is discharged by a single mod-3
residue condition on the seed's orbit frame. -/
theorem cyclic_of_mod3_regular_frame
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    {n : ℕ} (b : Module.Basis (Fin n) ℚ (ClassicalHodgeFiber V H p))
    (hT : PreservesCarry b C.hodgeOperator)
    (F : Matrix (Fin n) (Fin n) ℤ)
    (hF : ∀ k : Fin n, C.hodgeOrbit k.val = decode b (fun i => F i k))
    (hreg : F.det % (3 : ℤ) ≠ 0) :
    C.IsKrylovCyclic := by
  apply GSTHodgeProofSpine.cyclic_of_native_worldtrace_unit_orbit C b
  intro j
  obtain ⟨c, d, hcd⟩ := exists_mod3_unit_solve F hreg j
  refine ⟨decodeQ b (fun i => ∑ k, (F i k : ℚ) * (c k : ℚ)), ?_, d, ?_⟩
  · rw [decodeQ_frame_sum b F c]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← decode_eq_decodeQ b, ← hF k]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.val, rfl⟩)
  · have h1 : decodeQ b (fun i => ∑ k, (F i k : ℚ) * (c k : ℚ))
        = decodeQ b (fun i => ((∑ k, F i k * c k : ℤ) : ℚ)) := by
      refine congrArg (decodeQ b) ?_
      funext i
      rw [cast_int_sum]
      push_cast
      try exact Finset.sum_congr rfl fun k _ => by ring
    have hv : (fun i => (∑ k, F i k * c k : ℤ))
        = fun i => (if i = j then 1 else 0) + 3 * d i :=
      funext fun i => hcd i
    rw [h1, ← decode_eq_decodeQ b, hv,
      decode_add b (fun i => if i = j then 1 else 0) (fun i => 3 * d i),
      decode_indicator b j, decode_three_smul b d]

/-- Orbit addresses exist under a lattice-transporting fold. This is the
construction lemma for the frame `F` required by
`cyclic_of_mod3_regular_frame`. -/
theorem hodgeOrbit_address
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    {n : ℕ} (b : Module.Basis (Fin n) ℚ (ClassicalHodgeFiber V H p))
    (hT : PreservesCarry b C.hodgeOperator)
    (a₀ : Fin n → ℤ) (hs : C.seed = decode b a₀) (k : ℕ) :
    ∃ a : Fin n → ℤ, C.hodgeOrbit k = decode b a := by
  induction k with
  | zero => exact ⟨a₀, hs⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨a', ha'⟩ := hT a
    refine ⟨a', ?_⟩
    show C.hodgeOperator (C.hodgeOrbit k) = decode b a'
    rw [ha]
    exact ha'

#print axioms cyclic_of_mod3_regular_frame
#print axioms hodgeOrbit_address

end GSTMod3RegularSeed
