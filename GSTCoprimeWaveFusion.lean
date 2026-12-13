import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Rat.Denumerable
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

/-!
# GST coprime wave fusion

A single fold need not perform off-diagonal transfers between sectors.
Two seeds with coprime annihilating polynomials can be combined into a
single seed, whose wave span equals the sum of their original wave spans.
This is a polynomial separation law, not a geometric source-existence axiom.
-/

open scoped Polynomial

namespace GSTCoprimeWaveFusion

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

def waveSpan (T : Module.End ℚ M) (v : M) : Submodule ℚ M :=
  Submodule.span ℚ (Set.range (fun k : ℕ => (T ^ k) v))

theorem pow_mem_waveSpan (T : Module.End ℚ M) (v : M) (k : ℕ) :
    (T ^ k) v ∈ waveSpan T v :=
  Submodule.subset_span ⟨k, rfl⟩

theorem stable_waveSpan (T : Module.End ℚ M) (v x : M)
    (hx : x ∈ waveSpan T v) : T x ∈ waveSpan T v := by
  unfold waveSpan at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    rw [← Module.End.mul_apply, ← pow_succ']
    exact pow_mem_waveSpan T v (k + 1)
  | zero => simp
  | add x y hx hy ihx ihy =>
    simpa only [map_add] using (waveSpan T v).add_mem ihx ihy
  | smul a x hx ih => simpa only [map_smul] using (waveSpan T v).smul_mem a ih

theorem aeval_mem_waveSpan (T : Module.End ℚ M) (v : M) (p : ℚ[X]) :
    Polynomial.aeval T p v ∈ waveSpan T v := by
  classical
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  unfold Polynomial.sum
  simp only [LinearMap.sum_apply, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, Module.End.one_apply]
  exact Submodule.sum_mem _ fun k _ =>
    (waveSpan T v).smul_mem _ (pow_mem_waveSpan T v k)

theorem waveSpan_le_of_seed_mem (T : Module.End ℚ M) (v w : M)
    (h : v ∈ waveSpan T w) : waveSpan T v ≤ waveSpan T w := by
  apply Submodule.span_le.mpr
  rintro x ⟨k, rfl⟩
  induction k with
  | zero => simpa using h
  | succ k ih =>
    change (T ^ (k + 1)) v ∈ waveSpan T w
    rw [pow_succ', Module.End.mul_apply]
    exact stable_waveSpan T w _ ih

/-- Exact wave fusion under coprime annihilators. No finite-dimensionality
or off-diagonal operators between the two wave sectors are needed. -/
theorem waveSpan_add_eq_sup_of_coprime (T : Module.End ℚ M) (v w : M)
    (f g : ℚ[X]) (hf : Polynomial.aeval T f v = 0)
    (hg : Polynomial.aeval T g w = 0) (hcop : IsCoprime f g) :
    waveSpan T (v + w) = waveSpan T v ⊔ waveSpan T w := by
  obtain ⟨a, b, hab⟩ := hcop
  have hv : Polynomial.aeval T (b * g) v = v := by
    have h := congrArg (fun p : ℚ[X] => Polynomial.aeval T p v) hab
    simp [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hf] at h
    simpa only [map_mul, Module.End.mul_apply] using h
  have hw : Polynomial.aeval T (a * f) w = w := by
    have h := congrArg (fun p : ℚ[X] => Polynomial.aeval T p w) hab
    simp [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hg] at h
    simpa only [map_mul, Module.End.mul_apply] using h
  have hv' : Polynomial.aeval T (b * g) (v + w) = v := by
    rw [map_add, hv, map_mul, Module.End.mul_apply, hg, map_zero, add_zero]
  have hw' : Polynomial.aeval T (a * f) (v + w) = w := by
    rw [map_add, hw, map_mul, Module.End.mul_apply, hf, map_zero, zero_add]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨k, rfl⟩
    change (T ^ k) (v + w) ∈ waveSpan T v ⊔ waveSpan T w
    rw [map_add]
    exact (waveSpan T v ⊔ waveSpan T w).add_mem
      ((show waveSpan T v ≤ waveSpan T v ⊔ waveSpan T w from le_sup_left)
        (pow_mem_waveSpan T v k))
      ((show waveSpan T w ≤ waveSpan T v ⊔ waveSpan T w from le_sup_right)
        (pow_mem_waveSpan T w k))
  · apply sup_le
    · apply waveSpan_le_of_seed_mem
      have hm := aeval_mem_waveSpan T (v + w) (b * g)
      rw [hv'] at hm
      exact hm
    · apply waveSpan_le_of_seed_mem
      have hm := aeval_mem_waveSpan T (v + w) (a * f)
      rw [hw'] at hm
      exact hm

/-- Polynomial multiples annihilate the same seed. -/
theorem aeval_mul_annihilates (T : Module.End ℚ M) (v : M)
    {f g : ℚ[X]} (hf : Polynomial.aeval T f v = 0) (hd : f ∣ g) :
    Polynomial.aeval T g v = 0 := by
  obtain ⟨q, rfl⟩ := hd
  rw [mul_comm, map_mul, Module.End.mul_apply, hf, map_zero]

/-- A product annihilator kills the entire finite sum of its seed packets. -/
theorem product_annihilates_sum {ι : Type*} [DecidableEq ι]
    (T : Module.End ℚ M) (s : Finset ι) (v : ι → M)
    (f : ι → ℚ[X]) (hf : ∀ i ∈ s, Polynomial.aeval T (f i) (v i) = 0) :
    Polynomial.aeval T (∏ i ∈ s, f i) (∑ i ∈ s, v i) = 0 := by
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  exact aeval_mul_annihilates T (v i) (hf i hi) (Finset.dvd_prod_of_mem f hi)

/-- Pairwise coprimality permits isolation of each seed of a finite packet. -/
theorem finite_seed_mem_fused_wave {ι : Type*} [DecidableEq ι]
    (T : Module.End ℚ M) (s : Finset ι) (v : ι → M)
    (f : ι → ℚ[X])
    (hf : ∀ i ∈ s, Polynomial.aeval T (f i) (v i) = 0)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (f i) (f j))
    (i : ι) (hi : i ∈ s) :
    v i ∈ waveSpan T (∑ j ∈ s, v j) := by
  classical
  let r := s.erase i
  have coprime_product (t : Finset ι)
      (ht : ∀ j ∈ t, IsCoprime (f i) (f j)) :
      IsCoprime (f i) (∏ j ∈ t, f j) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact ⟨0, 1, by simp⟩
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).mul_right
        (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))
  have hcop : IsCoprime (f i) (∏ j ∈ r, f j) := by
    apply coprime_product
    intro j hj
    have hj' : j ∈ s := Finset.mem_of_mem_erase hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact hc i hi j hj' (Ne.symm hji)
  have hr := product_annihilates_sum T r v f
    (fun j hj => hf j (Finset.mem_of_mem_erase hj))
  have hsplit : (∑ j ∈ s, v j) = v i + ∑ j ∈ r, v j := by
    rw [← Finset.insert_erase hi, Finset.sum_insert (Finset.notMem_erase i s)]
  rw [hsplit, waveSpan_add_eq_sup_of_coprime T _ _ (f i) _ (hf i hi) hr hcop]
  exact (show waveSpan T (v i) ≤ _ from le_sup_left) (by
    simpa using pow_mem_waveSpan T (v i) 0)

/-- A spanning family of polynomial-separated seeds fuses into one cyclic
seed. This permits any number of invariant sectors, with no intersector
matrix units. -/
theorem fused_wave_eq_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Module.End ℚ M) (v : ι → M) (f : ι → ℚ[X])
    (hf : ∀ i, Polynomial.aeval T (f i) (v i) = 0)
    (hc : ∀ i j, i ≠ j → IsCoprime (f i) (f j))
    (hspan : (⨆ i, waveSpan T (v i)) = ⊤) :
    waveSpan T (∑ i, v i) = ⊤ := by
  apply top_unique
  rw [← hspan]
  apply iSup_le
  intro i
  apply waveSpan_le_of_seed_mem
  exact finite_seed_mem_fused_wave T Finset.univ v f
    (fun j _ => hf j) (fun j _ k _ => hc j k) i (Finset.mem_univ i)

/-- Exact commutation persists through the powers of a D-fold. -/
theorem native_pow_return {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] M) (N : Module.End ℚ A) (T : Module.End ℚ M)
    (h : ∀ z, cl (N z) = T (cl z)) (z : A) (k : ℕ) :
    cl ((N ^ k) z) = (T ^ k) (cl z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]

/-- The full polynomial readout commutes through the native/Betti square.
The left side is an explicit finite native-cycle expression. -/
theorem native_polynomial_return {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] M) (N : Module.End ℚ A) (T : Module.End ℚ M)
    (h : ∀ z, cl (N z) = T (cl z)) (z : A) (p : ℚ[X]) :
    cl (Polynomial.aeval N p z) = Polynomial.aeval T p (cl z) := by
  classical
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum,
    LinearMap.sum_apply, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, Module.End.one_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [native_pow_return cl N T h z k]

/-- A native seed's entire Betti wave lies in the actual class-map range. -/
theorem native_waveSpan_le_range {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] M) (N : Module.End ℚ A) (T : Module.End ℚ M)
    (h : ∀ z, cl (N z) = T (cl z)) (z : A) :
    waveSpan T (cl z) ≤ LinearMap.range cl := by
  apply Submodule.span_le.mpr
  rintro x ⟨k, rfl⟩
  exact ⟨(N ^ k) z, native_pow_return cl N T h z k⟩

/-- Source birth from one *mixed* geometric seed. Individual sectors need
not already have native representatives: polynomial separation recovers
them from the one supplied native seed and genuine commuting fold. -/
theorem native_component_of_coprime_mixed_seed
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cl : A →ₗ[ℚ] M) (N : Module.End ℚ A) (T : Module.End ℚ M)
    (h : ∀ z, cl (N z) = T (cl z)) (z : A)
    (v : ι → M) (f : ι → ℚ[X])
    (hz : cl z = ∑ i, v i)
    (hf : ∀ i, Polynomial.aeval T (f i) (v i) = 0)
    (hc : ∀ i j, i ≠ j → IsCoprime (f i) (f j)) (i : ι) :
    ∃ zi : A, cl zi = v i := by
  have hm := finite_seed_mem_fused_wave T Finset.univ v f
    (fun j _ => hf j) (fun j _ k _ => hc j k) i (Finset.mem_univ i)
  rw [← hz] at hm
  exact native_waveSpan_le_range cl N T h z hm

/-- The full native-source conclusion follows when the mixed seed's
spectrally separate sectors collectively span the target. -/
theorem native_surjective_of_coprime_mixed_seed
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cl : A →ₗ[ℚ] M) (N : Module.End ℚ A) (T : Module.End ℚ M)
    (h : ∀ z, cl (N z) = T (cl z)) (z : A)
    (v : ι → M) (f : ι → ℚ[X])
    (hz : cl z = ∑ i, v i)
    (hf : ∀ i, Polynomial.aeval T (f i) (v i) = 0)
    (hc : ∀ i j, i ≠ j → IsCoprime (f i) (f j))
    (hs : (⨆ i, waveSpan T (v i)) = ⊤) :
    Function.Surjective cl := by
  intro x
  have htop := fused_wave_eq_top T v f hf hc hs
  rw [← hz] at htop
  apply native_waveSpan_le_range cl N T h z
  rw [htop]
  trivial

/-- Closed-form residual source extraction, the two-sector D-fold law.
Unlike a hypothesis asserting both sources exist, it constructs one from
the single mixed native cycle and the distinct realized eigenvalues. -/
theorem two_sector_native_source
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] M) (N : Module.End ℚ A) (T : Module.End ℚ M)
    (h : ∀ z, cl (N z) = T (cl z))
    (z : A) (v w : M) (a b : ℚ) (hab : a ≠ b)
    (hz : cl z = v + w) (hv : T v = a • v) (hw : T w = b • w) :
    cl ((a - b)⁻¹ • (N z - b • z)) = v := by
  rw [map_smul, map_sub, h, map_smul, hz, map_add, hv, hw, smul_add]
  have he : a • v + b • w - (b • v + b • w) = (a-b) • v := by
    rw [sub_smul]
    abel
  rw [he, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), one_smul]

/-- Exact linear/quadratic GST block extraction. This covers the original
three-direction CM model (one ambient line and a quadratic primitive plane)
without first demanding an independently algebraic primitive basis. -/
theorem linear_quadratic_native_sources
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] M) (N : Module.End ℚ A) (T : Module.End ℚ M)
    (h : ∀ z, cl (N z) = T (cl z)) (z : A) (v w : M)
    (l u q : ℚ) (hgap : l*l-u*l-q ≠ 0)
    (hz : cl z = v + w) (hv : T v = l • v)
    (hw : T (T w) = u • T w + q • w) :
    let zV := (l*l-u*l-q)⁻¹ • (N (N z) - u • N z - q • z)
    cl zV = v ∧ cl (z-zV) = w := by
  dsimp only
  have hN : cl (N z) = l • v + T w := by
    rw [h, hz, map_add, hv]
  have hNN : cl (N (N z)) = (l*l) • v + u • T w + q • w := by
    rw [h, hN, map_add, map_smul, hv, hw]
    module
  have he : cl (N (N z) - u • N z - q • z) = (l*l-u*l-q) • v := by
    rw [map_sub, map_sub, map_smul, map_smul, hNN, hN, hz]
    module
  have hV : cl ((l*l-u*l-q)⁻¹ • (N (N z) - u • N z - q • z)) = v := by
    rw [map_smul, he, smul_smul, inv_mul_cancel₀ hgap, one_smul]
  refine ⟨hV, ?_⟩
  rw [map_sub, hV, hz]
  abel

/-- Simultaneous native nonvanishing: separately detected finite sectors
can all be hit by one native cycle. No individual target basis classes,
and no common seed, are assumed. -/
theorem exists_native_seed_hitting_each_sector
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    {ι : Type*} [Finite ι]
    (cl : A →ₗ[ℚ] M) (P : ι → Module.End ℚ M)
    (hdet : ∀ i, ∃ z : A, P i (cl z) ≠ 0) :
    ∃ z : A, ∀ i, P i (cl z) ≠ 0 := by
  let K : ι → Submodule ℚ A := fun i => LinearMap.ker ((P i).comp cl)
  have hK : ∀ i, K i ≠ ⊤ := by
    intro i htop
    obtain ⟨z, hz⟩ := hdet i
    apply hz
    have hm : z ∈ K i := by rw [htop]; trivial
    exact hm
  obtain ⟨z, hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top K hK
  exact ⟨z, fun i => hz i⟩

/-- GST sector detector-to-source theorem.
Each projection need only detect one actual cycle (varying with the
sector). A common native seed is constructed by avoiding finitely many
proper kernels; coprime annihilators fuse its waves into one orbit.
The hypotheses are intrinsic to the chosen existing fold and projections. -/
theorem native_surjective_of_detected_cyclic_sectors
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cl : A →ₗ[ℚ] M) (N : Module.End ℚ A) (T : Module.End ℚ M)
    (h : ∀ z, cl (N z) = T (cl z))
    (P : ι → Module.End ℚ M) (f : ι → ℚ[X])
    (hdec : ∀ x : M, x = ∑ i, P i x)
    (hf : ∀ i x, Polynomial.aeval T (f i) (P i x) = 0)
    (hc : ∀ i j, i ≠ j → IsCoprime (f i) (f j))
    (hcyc : ∀ i x, P i x ≠ 0 → waveSpan T (P i x) = LinearMap.range (P i))
    (hdet : ∀ i, ∃ z : A, P i (cl z) ≠ 0) :
    ∃ z : A, waveSpan T (cl z) = ⊤ ∧ Function.Surjective cl := by
  obtain ⟨z, hz⟩ := exists_native_seed_hitting_each_sector cl P hdet
  have hs : (⨆ i, waveSpan T (P i (cl z))) = ⊤ := by
    apply top_unique
    intro x _
    rw [hdec x]
    apply Submodule.sum_mem
    intro i _
    apply (le_iSup (fun i => waveSpan T (P i (cl z))) i)
    rw [hcyc i (cl z) (hz i)]
    exact ⟨x, rfl⟩
  have htop := fused_wave_eq_top T (fun i => P i (cl z)) f
    (fun i => hf i (cl z)) hc hs
  have hseed : cl z = ∑ i, P i (cl z) := hdec _
  rw [← hseed] at htop
  refine ⟨z, htop, ?_⟩
  intro x
  apply native_waveSpan_le_range cl N T h z
  rw [htop]
  trivial

/-- A nonzero seed killed by an irreducible polynomial has independent
waves up to the polynomial degree. This turns sector cyclicity into an
arithmetic irreducibility/rank check rather than an assumed orbit. -/
theorem independent_prefix_of_irreducible
    (T : Module.End ℚ M) (v : M) (hv : v ≠ 0)
    (f : ℚ[X]) (hirr : Irreducible f) (hf : Polynomial.aeval T f v = 0) :
    LinearIndependent ℚ (fun k : Fin f.natDegree => (T ^ (k : ℕ)) v) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let p : ℚ[X] := ∑ k : Fin f.natDegree, Polynomial.monomial k.val (c k)
  have hp : Polynomial.aeval T p v = 0 := by
    simpa only [p, map_sum, LinearMap.sum_apply, Polynomial.aeval_monomial,
      Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply] using hc
  have hd : p.natDegree < f.natDegree := by
    have hle : p.natDegree ≤ f.natDegree - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro k _
      exact (Polynomial.natDegree_monomial_le (c k)).trans (Nat.le_sub_one_of_lt k.isLt)
    exact lt_of_le_of_lt hle (Nat.sub_lt hirr.natDegree_pos (by decide))
  have hp0 : p = 0 := by
    by_contra hn
    have hnd : ¬ f ∣ p := fun hdiv =>
      (not_le_of_gt hd) (Polynomial.natDegree_le_of_dvd hdiv hn)
    obtain ⟨a,b,hab⟩ := (hirr.coprime_iff_not_dvd).2 hnd
    have hz := congrArg (fun q : ℚ[X] => Polynomial.aeval T q v) hab
    simp [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hf, hp] at hz
    exact hv hz.symm
  have hi := congrArg (fun q : ℚ[X] => q.coeff i.val) hp0
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Fin.val_inj] using hi

/-- On a sector whose dimension equals the irreducible annihilator degree,
every nonzero seed is automatically cyclic in that sector. -/
theorem waveSpan_eq_sector_of_irreducible
    (T : Module.End ℚ M) (U : Submodule ℚ M) [FiniteDimensional ℚ U]
    (v : M) (hv : v ≠ 0) (hmem : v ∈ U)
    (hstable : ∀ x ∈ U, T x ∈ U)
    (f : ℚ[X]) (hirr : Irreducible f) (hf : Polynomial.aeval T f v = 0)
    (hrank : Module.finrank ℚ U = f.natDegree) :
    waveSpan T v = U := by
  have hle : waveSpan T v ≤ U := by
    apply Submodule.span_le.mpr
    rintro x ⟨k, rfl⟩
    induction k with
    | zero => simpa using hmem
    | succ k ih =>
      change (T ^ (k+1)) v ∈ U
      rw [pow_succ', Module.End.mul_apply]
      exact hstable _ ih
  have hli := independent_prefix_of_irreducible T v hv f hirr hf
  let W := Submodule.span ℚ (Set.range (fun k : Fin f.natDegree => (T ^ (k : ℕ)) v))
  have hW : W ≤ waveSpan T v := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact pow_mem_waveSpan T v i
  have hWrank : Module.finrank ℚ W = f.natDegree := by
    simpa [W] using finrank_span_eq_card hli
  have : FiniteDimensional ℚ (waveSpan T v) := Submodule.finiteDimensional_of_le hle
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [hrank, ← hWrank]
  exact Submodule.finrank_mono hW

/-- The complete nonvanishing-to-single-fold compiler at a multiplicity-one
spectral chart. The native challenge is only one nonzero detector value
per irreducible sector, not a native sector basis or off-diagonal letters.
No claim is made that every geometric chart has this spectrum. -/
theorem native_cyclic_of_irreducible_sector_detectors
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cl : A →ₗ[ℚ] M) (N : Module.End ℚ A) (T : Module.End ℚ M)
    (h : ∀ z, cl (N z) = T (cl z))
    (P : ι → Module.End ℚ M) (f : ι → ℚ[X])
    [∀ i, FiniteDimensional ℚ (LinearMap.range (P i))]
    (hdec : ∀ x : M, x = ∑ i, P i x)
    (hf : ∀ i x, Polynomial.aeval T (f i) (P i x) = 0)
    (hc : ∀ i j, i ≠ j → IsCoprime (f i) (f j))
    (hirr : ∀ i, Irreducible (f i))
    (hstable : ∀ i x, x ∈ LinearMap.range (P i) →
      T x ∈ LinearMap.range (P i))
    (hrank : ∀ i, Module.finrank ℚ (LinearMap.range (P i)) = (f i).natDegree)
    (hdet : ∀ i, ∃ z : A, P i (cl z) ≠ 0) :
    ∃ z : A, waveSpan T (cl z) = ⊤ ∧ Function.Surjective cl := by
  apply native_surjective_of_detected_cyclic_sectors cl N T h P f hdec hf hc _ hdet
  intro i x hx
  exact waveSpan_eq_sector_of_irreducible T (LinearMap.range (P i))
    (P i x) hx ⟨x, rfl⟩ (hstable i) (f i) (hirr i) (hf i x) (hrank i)


/-- Jointly distinct sector characters admit a single rational coefficient
vector separating all of them. The same vector may be used in the native
and Betti fold sums. No one letter need separate any fixed pair globally. -/
theorem exists_joint_character_separator
    {ι κ : Type*} [Finite ι] [Fintype κ]
    (chi : ι → κ → ℚ) (hinj : Function.Injective chi) :
    ∃ c : κ → ℚ, Function.Injective (fun i => ∑ k, c k * chi i k) := by
  classical
  let J := {p : ι × ι // p.1 ≠ p.2}
  let L : J → (κ → ℚ) →ₗ[ℚ] ℚ := fun p =>
    { toFun := fun c => ∑ k, c k * (chi p.1.1 k - chi p.1.2 k)
      map_add' := by
        intro a b
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
        rfl }
  have hK : ∀ p : J, LinearMap.ker (L p) ≠ ⊤ := by
    intro p htop
    have hne : chi p.1.1 ≠ chi p.1.2 := fun h => p.2 (hinj h)
    obtain ⟨k, hk⟩ : ∃ k, chi p.1.1 k ≠ chi p.1.2 k := by
      by_contra h
      push Not at h
      exact hne (funext h)
    let c : κ → ℚ := fun j => if j = k then 1 else 0
    have hm : c ∈ LinearMap.ker (L p) := by rw [htop]; trivial
    have hz : (∑ j, c j * (chi p.1.1 j - chi p.1.2 j)) = 0 := hm
    apply hk
    apply sub_eq_zero.mp
    simpa [c, Finset.sum_ite_eq', Finset.mem_univ] using hz
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun p : J => LinearMap.ker (L p)) hK
  refine ⟨c, ?_⟩
  intro i j hij
  by_contra hn
  apply hc ⟨(i,j),hn⟩
  change (∑ k, c k * (chi i k - chi j k)) = 0
  simp only [mul_sub, Finset.sum_sub_distrib, hij, sub_self]

/-- All genuine letters commute with their native counterpart; a rational
fold sum has the identical native/Betti compatibility. -/
theorem native_combined_fold_return
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    {κ : Type*} [Fintype κ]
    (cl : A →ₗ[ℚ] M) (N : κ → Module.End ℚ A) (T : κ → Module.End ℚ M)
    (h : ∀ k z, cl (N k z) = T k (cl z)) (c : κ → ℚ) (z : A) :
    cl ((∑ k, c k • N k) z) = (∑ k, c k • T k) (cl z) := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, h]


/-- Joint-character collision resolution on one-dimensional sectors.
A rational combination of the given native folds is enough: no new
cross-sector matrix unit or successor letter is assumed. -/
theorem native_cyclic_of_joint_character_detectors
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (cl : A →ₗ[ℚ] M) (N : κ → Module.End ℚ A) (T : κ → Module.End ℚ M)
    (h : ∀ k z, cl (N k z) = T k (cl z))
    (P : ι → Module.End ℚ M) (chi : ι → κ → ℚ)
    [∀ i, FiniteDimensional ℚ (LinearMap.range (P i))]
    (hdec : ∀ x : M, x = ∑ i, P i x)
    (heig : ∀ k i x, T k (P i x) = chi i k • P i x)
    (hinj : Function.Injective chi)
    (hrank : ∀ i, Module.finrank ℚ (LinearMap.range (P i)) = 1)
    (hdet : ∀ i, ∃ z : A, P i (cl z) ≠ 0) :
    ∃ c : κ → ℚ, ∃ z : A,
      waveSpan (∑ k, c k • T k) (cl z) = ⊤ ∧ Function.Surjective cl := by
  classical
  obtain ⟨c, hc⟩ := exists_joint_character_separator chi hinj
  let U : Module.End ℚ M := ∑ k, c k • T k
  let R : Module.End ℚ A := ∑ k, c k • N k
  let μ : ι → ℚ := fun i => ∑ k, c k * chi i k
  have hU : ∀ i x, U (P i x) = μ i • P i x := by
    intro i x
    simp only [U, μ, LinearMap.sum_apply, LinearMap.smul_apply, heig,
      smul_smul, Finset.sum_smul]
  let f : ι → ℚ[X] := fun i => Polynomial.X - Polynomial.C (μ i)
  have hf : ∀ i x, Polynomial.aeval U (f i) (P i x) = 0 := by
    intro i x
    simp [f, hU]
  have hcop : ∀ i j, i ≠ j → IsCoprime (f i) (f j) := by
    intro i j hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (fun he => hij (hc he))).isUnit
  have hstable : ∀ i x, x ∈ LinearMap.range (P i) → U x ∈ LinearMap.range (P i) := by
    intro i x hx
    obtain ⟨y, rfl⟩ := hx
    rw [hU]
    exact Submodule.smul_mem _ _ ⟨y, rfl⟩
  exact ⟨c, native_cyclic_of_irreducible_sector_detectors cl R U
    (native_combined_fold_return cl N T h c) P f hdec hf hcop
    (fun i => Polynomial.irreducible_X_sub_C (μ i)) hstable
    (fun i => (hrank i).trans (Polynomial.natDegree_X_sub_C (μ i)).symm) hdet⟩

/-! ## Signed multi-leg tensor wave arithmetic

On a split Weil plane, opposite eigenline contractions remove one plus
and one minus. External products add the integer address; conjugating
coefficients negates it. The genuine geometrical implementation is in
research/proof-assembly/gst-native-tensor-dfold-source.md. This section
only proves the exact finite address compiler; it does not assume these
addresses are present on all varieties.
-/

/-- The nonnegative generator of the finite signed tensor addresses. -/
def signedWaveGCD : List ℤ → ℕ
  | [] => 0
  | w :: ws => Int.gcd w (signedWaveGCD ws : ℤ)

/-- A finite family of already realized signed addresses produces its
gcd by products, reversal and integer repetitions. -/
theorem signedWaveGCD_mem (S : AddSubgroup ℤ) (ws : List ℤ)
    (h : ∀ w ∈ ws, w ∈ S) : (signedWaveGCD ws : ℤ) ∈ S := by
  induction ws with
  | nil => exact S.zero_mem
  | cons w ws ih =>
    have hw : w ∈ S := h w (by simp)
    have hg : (signedWaveGCD ws : ℤ) ∈ S :=
      ih (fun x hx => h x (by simp [hx]))
    rw [signedWaveGCD, Int.gcd_eq_gcd_ab]
    have h₁ := S.zsmul_mem hw (Int.gcdA w (signedWaveGCD ws : ℤ))
    have h₂ := S.zsmul_mem hg (Int.gcdB w (signedWaveGCD ws : ℤ))
    rw [zsmul_eq_mul, mul_comm] at h₁ h₂
    exact S.add_mem h₁ h₂

/-- The gcd divides each member of the original list. -/
theorem signedWaveGCD_dvd_member (ws : List ℤ) (w : ℤ) (h : w ∈ ws) :
    (signedWaveGCD ws : ℤ) ∣ w := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rw [signedWaveGCD]
    rcases List.mem_cons.mp h with rfl | hx
    · exact Int.gcd_dvd_left _ _
    · exact dvd_trans (Int.gcd_dvd_right _ _) (ih hx)

/-- Exact address closure, not merely a sufficient gcd test. -/
theorem signedWave_closure_eq_gcd (ws : List ℤ) :
    AddSubgroup.closure {w : ℤ | w ∈ ws} =
      AddSubgroup.zmultiples (signedWaveGCD ws : ℤ) := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).2
    intro w hw
    exact Int.mem_zmultiples_iff.mpr (signedWaveGCD_dvd_member ws w hw)
  · apply AddSubgroup.zmultiples_le.mpr
    exact signedWaveGCD_mem _ ws (fun w hw => AddSubgroup.subset_closure hw)

/-- A concrete coprime list supplies the weight-one address. -/
theorem signedWave_one_of_gcd (S : AddSubgroup ℤ) (ws : List ℤ)
    (h : ∀ w ∈ ws, w ∈ S) (hg : signedWaveGCD ws = 1) : (1 : ℤ) ∈ S := by
  have hm := signedWaveGCD_mem S ws h
  simpa [hg] using hm

#print axioms signedWaveGCD_mem
#print axioms signedWaveGCD_dvd_member
#print axioms signedWave_closure_eq_gcd
#print axioms signedWave_one_of_gcd

#print axioms native_cyclic_of_joint_character_detectors
#print axioms exists_joint_character_separator
#print axioms native_combined_fold_return
#print axioms waveSpan_add_eq_sup_of_coprime
#print axioms finite_seed_mem_fused_wave
#print axioms fused_wave_eq_top
#print axioms native_polynomial_return
#print axioms two_sector_native_source
#print axioms linear_quadratic_native_sources
#print axioms native_component_of_coprime_mixed_seed
#print axioms native_surjective_of_coprime_mixed_seed
#print axioms exists_native_seed_hitting_each_sector
#print axioms native_surjective_of_detected_cyclic_sectors
#print axioms independent_prefix_of_irreducible
#print axioms waveSpan_eq_sector_of_irreducible
#print axioms native_cyclic_of_irreducible_sector_detectors
end GSTCoprimeWaveFusion
