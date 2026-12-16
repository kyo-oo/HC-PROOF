import GSTOwnerDefectAmplification

/-!
# Owner GST exotic-space gluing compression

The interface is a finite boundary-read space, not an assumed source
for the original target. The cut repair is required to take values
in the genuine auxiliary source sector.
-/
noncomputable section
namespace GSTOwnerExoticGluing
open GSTOwnerDefectAmplification
open scoped BigOperators

variable {X Y K I : Type*} [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] [AddCommGroup K] [Module ℚ K]
  [Fintype I] [DecidableEq I]

/-- Finite N-cohomology jet return: a terminating error tower has
an explicit finite inverse, with no analytic convergence assumption. -/
theorem finite_jet_telescoping (E : Y →ₗ[ℚ] Y) (n : ℕ) (y : Y) :
    (∑ j ∈ Finset.range n, (E ^ j) y) -
      E (∑ j ∈ Finset.range n, (E ^ j) y) = y - (E ^ n) y := by
  have ht : ∀ m : ℕ, (∑ j ∈ Finset.range m, (E ^ j) y) -
      E (∑ j ∈ Finset.range m, (E ^ j) y) = y - (E ^ m) y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, map_add, pow_succ']
      change _ = y - E ((E ^ m) y)
      calc
        _ = ((∑ j ∈ Finset.range m, (E ^ j) y) - E (∑ j ∈ Finset.range m, (E ^ j) y)) +
            ((E ^ m) y - E ((E ^ m) y)) := by abel
        _ = _ := by rw [ih]; abel
  exact ht n

theorem surjective_return_of_nilpotent (E : Y →ₗ[ℚ] Y) (hn : IsNilpotent E) :
    Function.Surjective ((LinearMap.id : Y →ₗ[ℚ] Y) - E) := by
  obtain ⟨n,hn⟩ := hn
  intro y
  refine ⟨∑ j ∈ Finset.range n, (E ^ j) y,?_⟩
  simpa [hn] using finite_jet_telescoping E n y

/-- A repair plus a boundary factorization compresses the residual
space into the interface budget, even when the error is nonzero. -/
theorem residual_rank_le_interface [FiniteDimensional ℚ K]
    (W : Submodule ℚ Y) (F E : Y →ₗ[ℚ] Y)
    (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (hF : ∀ y, F y ∈ W)
    (hglue : ∀ y, y - E y = F y + B (C y))
    (hreturn : Function.Surjective ((LinearMap.id : Y →ₗ[ℚ] Y) - E)) :
    Module.finrank ℚ (Y ⧸ W) ≤ Module.finrank ℚ K := by
  have hs : Function.Surjective (W.mkQ.comp B) := by
    intro q
    obtain ⟨y, rfl⟩ := W.mkQ_surjective q
    obtain ⟨z, hz⟩ := hreturn y
    change z - E z = y at hz
    refine ⟨C z, ?_⟩
    change W.mkQ (B (C z)) = W.mkQ y
    rw [← hz, hglue, map_add]
    have hzero : W.mkQ (F z) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (hF z)
    rw [hzero, zero_add]
  exact LinearMap.finrank_le_finrank_of_surjective hs

/-- Only the residual jet error has to terminate. The ambient error
can survive indefinitely on already existing genuine sources. The same
boundary interface suffices at every depth; its cost does not multiply. -/
theorem residual_rank_le_eventually_native_interface [FiniteDimensional ℚ K]
    (W : Submodule ℚ Y) (F E : Y →ₗ[ℚ] Y)
    (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (hF : ∀ y, F y ∈ W)
    (hglue : ∀ y, y - E y = F y + B (C y))
    (n : ℕ) (hn : ∀ y, (E ^ n) y ∈ W) :
    Module.finrank ℚ (Y ⧸ W) ≤ Module.finrank ℚ K := by
  have hs : Function.Surjective (W.mkQ.comp B) := by
    intro q
    obtain ⟨y,rfl⟩ := W.mkQ_surjective q
    let z := ∑ j ∈ Finset.range n, (E ^ j) y
    have ht : z - E z = y - (E ^ n) y := finite_jet_telescoping E n y
    rw [hglue] at ht
    have hq := congrArg W.mkQ ht
    have hf0 : W.mkQ (F z) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (hF z)
    have hn0 : W.mkQ ((E ^ n) y) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (hn y)
    rw [map_add,map_sub,hf0,hn0,zero_add,sub_zero] at hq
    exact ⟨C z,hq⟩
  exact LinearMap.finrank_le_finrank_of_surjective hs

/-- The boundary coefficient collision yields a repaired native wave.
This does not require that the original target already be a source. -/
theorem source_birth_of_interface_collision
    [FiniteDimensional ℚ Y] [FiniteDimensional ℚ K]
    (U : Submodule ℚ X) (W : Submodule ℚ Y)
    (e : I → X →ₗ[ℚ] Y) (r : I → Y →ₗ[ℚ] X)
    (hr : ∀ i, W ≤ U.comap (r i))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (F E : Y →ₗ[ℚ] Y) (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (hF : ∀ y, F y ∈ W)
    (hglue : ∀ y, y - E y = F y + B (C y))
    (hreturn : Function.Surjective ((LinearMap.id : Y →ₗ[ℚ] Y) - E))
    (hwidth : Module.finrank ℚ K < Fintype.card I) (x : X) :
    ∃ (c : I → ℚ) (i : I) (z : Y),
      c i ≠ 0 ∧ C z = 0 ∧
      F z = targetWave e x c ∧
      x = (c i)⁻¹ • r i (F z) ∧ x ∈ U := by
  classical
  obtain ⟨S,hS⟩ := (((LinearMap.id : Y →ₗ[ℚ] Y) - E)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hreturn)
  let D := C.comp (S.comp (targetWave e x))
  have hn : ¬ Function.Injective D := by
    intro h
    have hd := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi] at hd
    exact (not_lt_of_ge hd) hwidth
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,b,hab,habne⟩ := hn
  let c := a-b
  have hc : c ≠ 0 := sub_ne_zero.mpr habne
  have hi : ∃ i, c i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hc (funext hn)
  obtain ⟨i,hi⟩ := hi
  let z := S (targetWave e x c)
  have hcz : C z = 0 := by
    change D (a-b) = 0
    rw [map_sub,hab,sub_self]
  have hz : z - E z = targetWave e x c := by
    have h := DFunLike.congr_fun hS (targetWave e x c)
    exact h
  have hFz : F z = targetWave e x c := by
    rw [hglue, hcz, map_zero, add_zero] at hz
    exact hz
  have hx : x = (c i)⁻¹ • r i (F z) := by
    rw [hFz,targetWave_read e r hδ,smul_smul,inv_mul_cancel₀ hi,one_smul]
  refine ⟨c,i,z,hi,hcz,hFz,hx,?_⟩
  rw [hx]
  exact U.smul_mem _ (hr i (hF z))

/-- Permanent-reserve instantiation: repair is a finite-support packet
of independently supplied genuine cycle letters, exactly the native
birth operation in the owner's persistent D-fold. The result is an
explicit original native cycle rather than only quotient membership. -/
theorem native_cycle_of_packet_interface_collision
    {A A0 J : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup A0] [Module ℚ A0]
    [FiniteDimensional ℚ Y] [FiniteDimensional ℚ K]
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (letters : J → A) (packet : Y →ₗ[ℚ] (J →₀ ℚ))
    (e : I → X →ₗ[ℚ] Y) (r : I → Y →ₗ[ℚ] X)
    (nativeRead : I → A →ₗ[ℚ] A0)
    (hnat : ∀ i a, cl0 (nativeRead i a) = r i (cl a))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (E : Y →ₗ[ℚ] Y) (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (hglue : ∀ y, y - E y =
        cl (Finsupp.linearCombination ℚ letters (packet y)) + B (C y))
    (hreturn : Function.Surjective ((LinearMap.id : Y →ₗ[ℚ] Y) - E))
    (hwidth : Module.finrank ℚ K < Fintype.card I) (x : X) :
    ∃ (c : I → ℚ) (i : I) (z : Y),
      c i ≠ 0 ∧ C z = 0 ∧
      cl0 ((c i)⁻¹ • nativeRead i (Finsupp.linearCombination ℚ letters (packet z))) = x := by
  let F := cl.comp ((Finsupp.linearCombination ℚ letters).comp packet)
  have hf : ∀ y, F y ∈ LinearMap.range cl := fun y =>
    ⟨Finsupp.linearCombination ℚ letters (packet y),rfl⟩
  have hr : ∀ i, LinearMap.range cl ≤ (LinearMap.range cl0).comap (r i) := by
    intro i _ hy
    obtain ⟨a,rfl⟩ := hy
    exact ⟨nativeRead i a,hnat i a⟩
  obtain ⟨c,i,z,hi,hcz,_,hx,_⟩ := source_birth_of_interface_collision
    (LinearMap.range cl0) (LinearMap.range cl) e r hr hδ F E B C hf hglue hreturn hwidth x
  refine ⟨c,i,z,hi,hcz,?_⟩
  rw [map_smul,hnat]
  exact hx.symm

/-- Two successive cut repairs preserve the same genuine residual:
only their composite interface needs to have small rank. -/
theorem compose_cut_repair
    (W : Submodule ℚ Y) (A B : Y →ₗ[ℚ] Y)
    (hA : ∀ y, y - A y ∈ W)
    (hB : ∀ y, y - B y ∈ W) :
    ∀ y, y - (B.comp A) y ∈ W := by
  intro y
  have h := W.add_mem (hA y) (hB (A y))
  change y - B (A y) ∈ W
  convert h using 1; abel

/-- A two-cut overlap with zero return forces the entire source sector.
Neither cut individually needs to have zero rank. -/
theorem sources_of_disjoint_cut_returns
    (W : Submodule ℚ Y) (A B : Y →ₗ[ℚ] Y)
    (hA : ∀ y, y - A y ∈ W)
    (hB : ∀ y, y - B y ∈ W)
    (hz : B.comp A = 0) : W = ⊤ := by
  apply top_unique
  intro y _
  have h := compose_cut_repair W A B hA hB y
  simpa [hz] using h

/-- Geometric cut formulation: only the restriction image needs to be
covered by native sources. The kernel of restriction is allowed to be
nonalgebraic, but must come from the boundary interface. -/
theorem cut_kernel_interface_bound {L : Type*} [AddCommGroup L] [Module ℚ L]
    [FiniteDimensional ℚ K]
    (W : Submodule ℚ Y) (R : Y →ₗ[ℚ] L) (B : K →ₗ[ℚ] Y)
    (hlocal : W.map R = LinearMap.range R)
    (hboundary : LinearMap.ker R ≤ LinearMap.range B) :
    Module.finrank ℚ (Y ⧸ W) ≤ Module.finrank ℚ K := by
  have hs : Function.Surjective (W.mkQ.comp B) := by
    intro q
    obtain ⟨y,rfl⟩ := W.mkQ_surjective q
    have hy : R y ∈ W.map R := by
      rw [hlocal]
      exact ⟨y,rfl⟩
    obtain ⟨w,hw,heq⟩ := Submodule.mem_map.mp hy
    have hk : y-w ∈ LinearMap.ker R := by
      change R (y-w)=0
      rw [map_sub,heq,sub_self]
    obtain ⟨k,hk⟩ := hboundary hk
    refine ⟨k,?_⟩
    change W.mkQ (B k)=W.mkQ y
    rw [hk,map_sub]
    have hw0 : W.mkQ w=0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
    rw [hw0,sub_zero]
  exact LinearMap.finrank_le_finrank_of_surjective hs

/-- Saturation only on the residual quotient, not ambient
cohomology, suffices for the exact cardinal ledger. -/
theorem defect_count_of_quotient_complete
    [FiniteDimensional ℚ X] [FiniteDimensional ℚ Y]
    (U : Submodule ℚ X) (W : Submodule ℚ Y)
    (e : I → X →ₗ[ℚ] Y) (r : I → Y →ₗ[ℚ] X)
    (he : ∀ i, U ≤ W.comap (e i)) (hr : ∀ i, W ≤ U.comap (r i))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (hcomplete : ∀ y, y - (∑ i : I, e i (r i y)) ∈ W) :
    Module.finrank ℚ (Y ⧸ W) =
      Fintype.card I * Module.finrank ℚ (X ⧸ U) := by
  have hs : Function.Surjective (quotientEmbed U W e he) := by
    intro q
    obtain ⟨y,rfl⟩ := W.mkQ_surjective q
    refine ⟨fun i => (W.mapQ U (r i) (hr i)) (W.mkQ y),?_⟩
    change (∑ i : I, W.mkQ (e i (r i y))) = W.mkQ y
    rw [← map_sum]
    have hz : W.mkQ (y - (∑ i : I, e i (r i y))) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr (hcomplete y)
    rw [map_sub,sub_eq_zero] at hz
    exact hz.symm
  let E := LinearEquiv.ofBijective (quotientEmbed U W e he)
    ⟨quotientEmbed_injective U W e r he hr hδ,hs⟩
  simpa [Module.finrank_pi_fintype] using E.finrank_eq.symm

/-- Claude-style count obstruction in the owner's exact tag ledger:
two residual-complete read/write decompositions of the same chart with different
cardinalities force the base source residual to vanish. -/
theorem sources_of_unequal_complete_counts
    {J : Type*} [Fintype J] [DecidableEq J]
    [FiniteDimensional ℚ X] [FiniteDimensional ℚ Y]
    (U : Submodule ℚ X) (W : Submodule ℚ Y)
    (e : I → X →ₗ[ℚ] Y) (r : I → Y →ₗ[ℚ] X)
    (f : J → X →ₗ[ℚ] Y) (s : J → Y →ₗ[ℚ] X)
    (he : ∀ i, U ≤ W.comap (e i)) (hr : ∀ i, W ≤ U.comap (r i))
    (hf : ∀ j, U ≤ W.comap (f j)) (hs : ∀ j, W ≤ U.comap (s j))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (hε : ∀ i j x, s i (f j x) = if i=j then x else 0)
    (ha : ∀ y, y - (∑ i : I, e i (r i y)) ∈ W)
    (hb : ∀ y, y - (∑ j : J, f j (s j y)) ∈ W)
    (hne : Fintype.card I ≠ Fintype.card J) :
    U = ⊤ := by
  have h1 := defect_count_of_quotient_complete U W e r he hr hδ ha
  have h2 := defect_count_of_quotient_complete U W f s hf hs hε hb
  have hz : Module.finrank ℚ (X ⧸ U) = 0 := by
    by_contra hn
    exact hne (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) (h1.symm.trans h2))
  have : Subsingleton (X ⧸ U) := Module.finrank_zero_iff.mp hz
  apply top_unique
  intro x _
  exact (Submodule.Quotient.mk_eq_zero U).mp (Subsingleton.elim (U.mkQ x) 0)

#print axioms finite_jet_telescoping
#print axioms residual_rank_le_interface
#print axioms residual_rank_le_eventually_native_interface
#print axioms source_birth_of_interface_collision
#print axioms native_cycle_of_packet_interface_collision
#print axioms cut_kernel_interface_bound
#print axioms sources_of_unequal_complete_counts

end GSTOwnerExoticGluing
