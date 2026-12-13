import GSTCoprimeWaveFusion
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# GST shifted-block wave separation

A single scalar offset of a second genuine fold separates finitely many
cyclic blocks, even when their original annihilators overlap. No diagonal
or simple-spectrum hypothesis inside a block is necessary.
-/

noncomputable section
open scoped Polynomial BigOperators
open Polynomial GSTCoprimeWaveFusion
namespace GSTShiftedBlockWave

def shifted (f : ℚ[X]) (s : ℚ) : ℚ[X] := f.comp (X - C s)

/-- Any finite family of nonzero polynomials with distinct shift rates can
be translated into pairwise coprime annihilators by a single rational t.
The collision set is finite even if the original roots are not rational. -/
theorem exists_pairwise_coprime_shifts {ι : Type*} [Fintype ι]
    (f : ι → ℚ[X]) (lambda : ι → ℚ) (hf : ∀ i, f i ≠ 0)
    (hl : Function.Injective lambda) :
    ∃ t : ℚ, ∀ i j, i ≠ j → IsCoprime (shifted (f i) (t * lambda i))
      (shifted (f j) (t * lambda j)) := by
  classical
  let K := AlgebraicClosure ℚ
  let m : ℚ →+* K := algebraMap ℚ K
  let R : ι → Finset K := fun i => ((f i).map m).roots.toFinset
  let bad : Finset K := Finset.univ.biUnion fun i : ι =>
    Finset.univ.biUnion fun j : ι =>
      (R i).biUnion fun u => (R j).image fun v => (v-u)/(m (lambda i)-m (lambda j))
  have hfinite : {t : ℚ | m t ∈ bad}.Finite :=
    bad.finite_toSet.preimage m.injective.injOn
  obtain ⟨t, ht⟩ := hfinite.exists_notMem
  refine ⟨t, ?_⟩
  intro i j hij
  by_contra hnot
  rw [← Polynomial.isCoprime_map m] at hnot
  let p := (shifted (f i) (t * lambda i)).map m
  let q := (shifted (f j) (t * lambda j)).map m
  have hg : (EuclideanDomain.gcd p q).degree ≠ 0 := by
    intro hdeg
    apply hnot
    exact EuclideanDomain.gcd_isUnit_iff.mp (Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (EuclideanDomain.gcd p q) hg
  have hxpair := Polynomial.isRoot_gcd_iff_isRoot_left_right.mp hx
  have hroot (k : ι) (hh : ((shifted (f k) (t * lambda k)).map m).IsRoot x) :
      x - m t * m (lambda k) ∈ R k := by
    change _ ∈ ((f k).map m).roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero (hf k))]
    unfold Polynomial.IsRoot at hh ⊢
    rw [Polynomial.eval_map, shifted, Polynomial.eval₂_comp] at hh
    simpa [Polynomial.eval_map, map_mul] using hh
  have hu := hroot i hxpair.1
  have hv := hroot j hxpair.2
  apply ht
  change m t ∈ bad
  apply Finset.mem_biUnion.mpr
  refine ⟨i, Finset.mem_univ i, ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨j, Finset.mem_univ j, ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨_, hu, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨_, hv, ?_⟩
  have hn : m (lambda i) - m (lambda j) ≠ 0 := sub_ne_zero.mpr
    (fun he => hij (hl (m.injective he)))
  apply (div_eq_iff hn).2
  ring

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

theorem waveSpan_le_of_stable (T : Module.End ℚ M) (v : M)
    (W : Submodule ℚ M) (hv : v ∈ W) (hT : ∀ x ∈ W, T x ∈ W) :
    waveSpan T v ≤ W := by
  apply Submodule.span_le.mpr
  rintro x ⟨k, rfl⟩
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    change (T ^ (k + 1)) v ∈ W
    rw [pow_succ', Module.End.mul_apply]
    exact hT _ ih

/-- Adding a scalar on a block changes its eigenvalues but not its
cyclic wave space, even for nonsemisimple operators. -/
theorem shifted_waveSpan_eq (T S : Module.End ℚ M) (v : M) (t l : ℚ)
    (hs : ∀ x ∈ waveSpan T v, S x = l • x) :
    waveSpan (T + t • S) v = waveSpan T v := by
  let U := T + t • S
  have hle : waveSpan U v ≤ waveSpan T v := by
    apply waveSpan_le_of_stable U v _ (by simpa using pow_mem_waveSpan T v 0)
    intro x hx
    change T x + t • S x ∈ waveSpan T v
    rw [hs x hx]
    exact (waveSpan T v).add_mem (stable_waveSpan T v x hx)
      ((waveSpan T v).smul_mem _ ((waveSpan T v).smul_mem _ hx))
  apply le_antisymm hle
  apply waveSpan_le_of_stable T v _ (by simpa using pow_mem_waveSpan U v 0)
  intro x hx
  have hTx : T x = U x - (t*l) • x := by
    change _ = T x + t • S x - (t*l) • x
    rw [hs x (hle hx), smul_smul]
    abel
  rw [hTx]
  exact (waveSpan U v).sub_mem (stable_waveSpan U v x hx)
    ((waveSpan U v).smul_mem _ hx)

/-- Polynomial evaluations on a seed agree if the two operators agree on
its entire original wave space. -/
theorem aeval_agree_on_wave (T R : Module.End ℚ M) (v : M)
    (h : ∀ x ∈ waveSpan T v, R x = T x) (f : ℚ[X]) :
    aeval R f v = aeval T f v := by
  have hp : ∀ k : ℕ, (R ^ k) v = (T ^ k) v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih,
        h _ (pow_mem_waveSpan T v k)]
  classical
  rw [aeval_def, eval₂_eq_sum, aeval_def, eval₂_eq_sum]
  unfold Polynomial.sum
  simp only [LinearMap.sum_apply, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, Module.End.one_apply, hp]

/-- Each original annihilator is translated by the scalar offset. -/
theorem shifted_annihilator (T S : Module.End ℚ M) (v : M) (t l : ℚ)
    (hs : ∀ x ∈ waveSpan T v, S x = l • x) (f : ℚ[X])
    (hf : aeval T f v = 0) : aeval (T + t • S) (shifted f (t*l)) v = 0 := by
  rw [shifted, aeval_comp]
  simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  rw [aeval_agree_on_wave T (T + t • S - (t*l) • 1) v _ f]
  · exact hf
  · intro x hx
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply, hs x hx, smul_smul]
    abel

/-- The combined fold, with one rational coefficient, is cyclic whenever
the original block waves span and the new grading fold has distinct
scalar readouts on those blocks. No coprimality of the original
annihilating polynomials is necessary. -/
theorem shifted_block_fusion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T S : Module.End ℚ M) (v : ι → M) (f : ι → ℚ[X]) (lambda : ι → ℚ)
    (hf : ∀ i, f i ≠ 0) (hann : ∀ i, aeval T (f i) (v i) = 0)
    (hl : Function.Injective lambda)
    (hs : ∀ i x, x ∈ waveSpan T (v i) → S x = lambda i • x)
    (hcover : (⨆ i, waveSpan T (v i)) = ⊤) :
    ∃ t : ℚ, waveSpan (T + t • S) (∑ i, v i) = ⊤ := by
  obtain ⟨t, ht⟩ := exists_pairwise_coprime_shifts f lambda hf hl
  refine ⟨t, fused_wave_eq_top (T+t • S) v (fun i => shifted (f i) (t*lambda i))
    (fun i => shifted_annihilator T S (v i) t (lambda i) (hs i) (f i) (hann i)) ht ?_⟩
  simpa only [shifted_waveSpan_eq T S _ t _ (hs _)] using hcover

/-- Native fusion of colliding cyclic block waves. The two folds may each
be a finite rational realized correspondence word. A finite sum of the
provided actual native block seeds is the single cyclic seed. -/
theorem native_shifted_block_fusion
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cl : A →ₗ[ℚ] M) (N R : Module.End ℚ A) (T S : Module.End ℚ M)
    (hN : ∀ z, cl (N z) = T (cl z)) (hR : ∀ z, cl (R z) = S (cl z))
    (z : ι → A) (f : ι → ℚ[X]) (lambda : ι → ℚ)
    (hf : ∀ i, f i ≠ 0) (hann : ∀ i, aeval T (f i) (cl (z i)) = 0)
    (hl : Function.Injective lambda)
    (hs : ∀ i x, x ∈ waveSpan T (cl (z i)) → S x = lambda i • x)
    (hcover : (⨆ i, waveSpan T (cl (z i))) = ⊤) :
    ∃ t : ℚ, (∀ w, cl ((N+t • R) w) = (T+t • S) (cl w)) ∧
      waveSpan (T+t • S) (cl (∑ i, z i)) = ⊤ ∧ Function.Surjective cl := by
  obtain ⟨t, ht⟩ := shifted_block_fusion T S (fun i => cl (z i)) f lambda hf hann hl hs hcover
  have hcomm : ∀ w, cl ((N+t • R) w) = (T+t • S) (cl w) := by
    intro w
    simp [hN, hR]
  have hspan : waveSpan (T+t • S) (cl (∑ i, z i)) = ⊤ := by
    rw [map_sum]
    exact ht
  refine ⟨t, hcomm, hspan, ?_⟩
  intro x
  apply native_waveSpan_le_range cl (N+t • R) (T+t • S) hcomm (∑ i, z i)
  rw [hspan]
  trivial

/-- More economical source version: one actual mixed cycle suffices.
No individual block seed is assumed native, and all native representatives
are recovered by the shifted single fold. -/
theorem native_shifted_mixed_seed
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cl : A →ₗ[ℚ] M) (N R : Module.End ℚ A) (T S : Module.End ℚ M)
    (hN : ∀ z, cl (N z) = T (cl z)) (hR : ∀ z, cl (R z) = S (cl z))
    (z : A) (v : ι → M) (f : ι → ℚ[X]) (lambda : ι → ℚ)
    (hseed : cl z = ∑ i, v i)
    (hf : ∀ i, f i ≠ 0) (hann : ∀ i, aeval T (f i) (v i) = 0)
    (hl : Function.Injective lambda)
    (hs : ∀ i x, x ∈ waveSpan T (v i) → S x = lambda i • x) :
    ∃ t : ℚ, (∀ w, cl ((N+t • R) w) = (T+t • S) (cl w)) ∧
      (⨆ i, waveSpan T (v i)) ≤ waveSpan (T+t • S) (cl z) ∧
      (∀ i, ∃ Z : A, cl Z = v i) := by
  obtain ⟨t, ht⟩ := exists_pairwise_coprime_shifts f lambda hf hl
  let U := T+t • S
  let Q := N+t • R
  have hcomm : ∀ w, cl (Q w) = U (cl w) := by
    intro w
    simp [U, Q, hN, hR]
  have hmem : ∀ i, v i ∈ waveSpan U (cl z) := by
    intro i
    rw [hseed]
    exact finite_seed_mem_fused_wave U Finset.univ v
      (fun i => shifted (f i) (t*lambda i))
      (fun i _ => shifted_annihilator T S (v i) t (lambda i) (hs i) (f i) (hann i))
      (fun i _ j _ => ht i j) i (Finset.mem_univ i)
  have hle : (⨆ i, waveSpan T (v i)) ≤ waveSpan U (cl z) := by
    apply iSup_le
    intro i
    rw [← shifted_waveSpan_eq T S (v i) t (lambda i) (hs i)]
    exact waveSpan_le_of_seed_mem U (v i) (cl z) (hmem i)
  refine ⟨t, hcomm, hle, ?_⟩
  intro i
  exact native_waveSpan_le_range cl Q U hcomm z (hmem i)

#print axioms waveSpan_le_of_stable
#print axioms aeval_agree_on_wave
#print axioms native_shifted_mixed_seed
#print axioms native_shifted_block_fusion
#print axioms exists_pairwise_coprime_shifts
#print axioms shifted_waveSpan_eq
#print axioms shifted_annihilator
#print axioms shifted_block_fusion

end GSTShiftedBlockWave
