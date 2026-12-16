import GSTOwnerSubgroupWaveFusion

/-!
# GST weighted N-cohomology subgroup navigation and radix fusion

The signed cardinal identity extends to overlapping subgroup blocks.
Only a modular source return is needed for an entire modular window.
-/
noncomputable section
open scoped BigOperators
namespace GSTOwnerWorldtraceSubgroupFusion

open GSTOwnerSubgroupWaveFusion

variable {G I V : Type*} [One G] [Fintype G] [DecidableEq G]
  [Fintype I] [DecidableEq I] [AddCommGroup V]

/-- Every weighted N-hole coverage function produces its exact
weighted navigation sum, even with overlapping blocks. -/
theorem weighted_norm (L : I → Finset G) (a : I → ℤ) (v : G → V) :
    (∑ i : I, a i • blockNorm L v i) =
      ∑ g : G, (∑ i ∈ (Finset.univ : Finset I).filter (fun i => g ∈ L i), a i) • v g := by
  classical
  unfold blockNorm
  have h (i : I) :
      (a i • ∑ g ∈ L i, v g) =
        ∑ g : G, if g ∈ L i then a i • v g else 0 := by
    rw [Finset.smul_sum, ← Finset.sum_filter]
    congr 1
    ext g
    simp
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g hg
  rw [← Finset.sum_filter, Finset.sum_smul]

/-- Weighted overlap sums fuse without an injectivity or partition
assumption. The excess root count is the returned charge. -/
theorem weighted_norm_fusion (L : I → Finset G) (a : I → ℤ) (v : G → V)
    (h1 : ∀ i, (1 : G) ∈ L i) (c k : ℤ)
    (hcharge : (∑ i : I, a i) = c+k)
    (hcover : ∀ g ≠ 1,
      (∑ i ∈ (Finset.univ : Finset I).filter (fun i => g ∈ L i), a i) = c) :
    (∑ i : I, a i • blockNorm L v i) - c • (∑ g : G, v g) = k • v 1 := by
  classical
  rw [weighted_norm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
  have hsum : (∑ g ∈ (Finset.univ : Finset G).erase 1,
    (∑ i ∈ (Finset.univ : Finset I).filter (fun i => g ∈ L i), a i) • v g) =
      ∑ g ∈ (Finset.univ : Finset G).erase 1, c • v g := by
    apply Finset.sum_congr rfl
    intro g hg
    rw [hcover g (Finset.ne_of_mem_erase hg)]
  rw [hsum, ← Finset.smul_sum]
  simp only [h1, Finset.filter_true, hcharge, add_zsmul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), smul_add]
  abel

/-- Actual approximate source witnesses at one window recombine into
one approximate native source. No bound on the error vectors. -/
theorem weighted_window_fusion (L : I → Finset G) (a : I → ℤ) (v : G → V)
    (h1 : ∀ i, (1 : G) ∈ L i) (c k q : ℤ)
    (hcharge : (∑ i : I, a i) = c+k)
    (hcover : ∀ g ≠ 1,
      (∑ i ∈ (Finset.univ : Finset I).filter (fun i => g ∈ L i), a i) = c)
    (w e : I → V) (W E : V)
    (hw : ∀ i, w i = blockNorm L v i + q • e i)
    (hW : W = (∑ g : G, v g) + q • E) :
    (∑ i : I, a i • w i) - c • W =
      k • v 1 + q • ((∑ i : I, a i • e i) - c • E) := by
  simp only [hw, hW, smul_add, Finset.sum_add_distrib]
  have hs : (∑ i : I, a i • q • e i) = q • (∑ i : I, a i • e i) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_comm]
  rw [hs, smul_comm c q, smul_sub]
  have hf := weighted_norm_fusion L a v h1 c k hcharge hcover
  abel_nf at hf ⊢
  rw [← hf]
  abel

/-- Exact Bezout navigation: a nonzero root charge invertible in
the current window may be removed without division of lattice
coordinates. -/
theorem bezout_window_return (x e w : V) (k q u b : ℤ)
    (h : u*k+b*q=1) (hw : w=k • x+q • e) :
    u • w = x+q • (u • e-b • x) := by
  have hx : (u*k) • x = x-(b*q) • x := by
    have hh := congrArg (fun n : ℤ => n • x) h
    rw [add_zsmul, one_zsmul] at hh
    exact eq_sub_of_add_eq hh
  rw [hw, smul_add, smul_smul, hx, mul_comm b q, ← smul_smul, smul_comm u q, smul_sub]
  abel

/-- Native cycle realization of the weighted modular formula.
Every input Z is genuine, and the output is an explicit signed sum
with integer coefficients. No target-class inverse is used. -/
theorem explicit_native_modular_return
    {A : Type*} [AddCommGroup A] (cl : A →+ V)
    (L : I → Finset G) (a : I → ℤ) (v : G → V)
    (h1 : ∀ i, (1 : G) ∈ L i) (c k q u b : ℤ)
    (hcharge : (∑ i : I, a i) = c+k)
    (hcover : ∀ g ≠ 1,
      (∑ i ∈ (Finset.univ : Finset I).filter (fun i => g ∈ L i), a i) = c)
    (Z : I → A) (Ztotal : A) (e : I → V) (E : V)
    (hZ : ∀ i, cl (Z i) = blockNorm L v i + q • e i)
    (hZtotal : cl Ztotal = (∑ g : G, v g) + q • E)
    (hbez : u*k+b*q=1) :
    cl (u • ((∑ i : I, a i • Z i) - c • Ztotal)) =
      v 1 + q • (u • ((∑ i : I, a i • e i) - c • E) - b • v 1) := by
  have hf := weighted_window_fusion L a v h1 c k q hcharge hcover
    (fun i => cl (Z i)) e (cl Ztotal) E hZ hZtotal
  rw [map_zsmul, map_sub, map_sum, map_zsmul]
  simp only [map_zsmul]
  exact bezout_window_return _ _ _ k q u b hbez hf

/-- A nonroot shared by every chosen carrier has exactly the same
weight as the root. Such a family cannot produce a nonzero root
charge by this particular overlap law. -/
theorem common_nonroot_forces_zero_charge
    (L : I → Finset G) (a : I → ℤ) (c k : ℤ)
    (hcharge : (∑ i : I, a i)=c+k)
    (hcover : ∀ g ≠ 1,
      (∑ i ∈ (Finset.univ : Finset I).filter (fun i => g ∈ L i), a i)=c)
    (g : G) (hg : g≠1) (hall : ∀ i, g ∈ L i) : k=0 := by
  have h := hcover g hg
  simp [hall] at h
  omega

section TwoInvolutionWaves

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- The two-involution navigation law uses no commutativity:
ABx-x=A(Bx+x)-(Ax+x). In actual geometry the two summands
are the raw order-two quotient norms. -/
theorem two_involution_step (A B : Module.End ℚ M) (x : M) :
    (A.comp B) x-x = A (B x+x)-(A x+x) := by
  simp only [LinearMap.comp_apply, map_add]
  abel

theorem iterated_wave_difference
    (T : Module.End ℚ M) (x : M) (n : ℕ) :
    (T^n) x-x = ∑ j ∈ Finset.range n, (T^j) (T x-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, pow_succ]
    simp only [Module.End.mul_apply, map_sub]
    abel

/-- Three actual cyclic quotient directions detect every source
defect for any group with two distinct involutions. The norm of
AB is taken over its finite order m. -/
theorem source_of_three_noncommuting_norms
    (U : Submodule ℚ M) (A B : Module.End ℚ M) (x : M)
    (m : ℕ) (hm : m≠0)
    (hA : ∀ y ∈ U, A y ∈ U) (hB : ∀ y ∈ U, B y ∈ U)
    (ha : A x+x ∈ U) (hb : B x+x ∈ U)
    (hab : (∑ j ∈ Finset.range m, ((A.comp B)^j) x) ∈ U) : x ∈ U := by
  let T := A.comp B
  have hT : ∀ y ∈ U, T y ∈ U := fun y hy => hA _ (hB _ hy)
  have hs : T x-x ∈ U := by
    rw [two_involution_step]
    exact U.sub_mem (hA _ hb) ha
  have hiter (y : M) (hy : y∈U) (j : ℕ) : (T^j) y∈U := by
    induction j with
    | zero => simpa using hy
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hT _ ih
  have hd (j : ℕ) : (T^j) x-x ∈ U := by
    rw [iterated_wave_difference]
    exact U.sum_mem (fun i _ => hiter _ hs i)
  have hsum : (∑ j ∈ Finset.range m, ((T^j) x-x))∈U :=
    U.sum_mem (fun j _ => hd j)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range] at hsum
  have hx : m • x ∈ U := by
    have h := U.sub_mem hab hsum
    convert h using 1 <;> abel
  have hmq : (m:ℚ)≠0 := by exact_mod_cast hm
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hx
  have h := U.smul_mem (m:ℚ)⁻¹ hx
  simpa [smul_smul, hmq] using h

end TwoInvolutionWaves

#print axioms weighted_norm_fusion
#print axioms weighted_window_fusion
#print axioms bezout_window_return
#print axioms explicit_native_modular_return
#print axioms common_nonroot_forces_zero_charge
#print axioms source_of_three_noncommuting_norms

end GSTOwnerWorldtraceSubgroupFusion
