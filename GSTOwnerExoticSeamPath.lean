import GSTOwnerExoticObservableSeam

/-! # The cardinal chain of contracted interior GST lines

The actual conic resolution deposits T_i - T_(i+1), not two disjoint
unrelated world labels. This module proves the path's exact signed
return, naturality for every native class map, and its quotient rank.
The smooth scheme and intersection construction is in the companion
geometric-collision derivation; it is not assumed as a Lean axiom. -/
noncomputable section
open scoped BigOperators
namespace GSTOwnerExoticSeamPath

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The signed path with n contracted edges has n+1 vertex receipts. -/
def deposit : (n : ℕ) → (Fin n → V) → (Fin (n+1) → V)
  | 0, _ => 0
  | n+1, v => Fin.cons (v 0)
      (deposit n (Fin.tail v) - Pi.single (0 : Fin (n+1)) (v 0))

/-- Actual signed prefix return: the i-th edge is the sum of the
first i+1 vertex receipts. Written recursively in owner wave order. -/
def read : (n : ℕ) → (Fin (n+1) → V) → (Fin n → V)
  | 0, _ => 0
  | n+1, w => Fin.cons (w 0)
      (read n (Fin.tail w + Pi.single (0 : Fin (n+1)) (w 0)))

theorem read_deposit (n : ℕ) (v : Fin n → V) :
    read n (deposit n v) = v := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [deposit,read,Fin.cons_zero,Fin.tail_cons,sub_add_cancel,ih,Fin.cons_self_tail]

theorem deposit_injective (n : ℕ) :
    Function.Injective (deposit (V := V) n) :=
  fun a b h => by simpa only [read_deposit] using congrArg (read n) h

/-- Difference columns have zero total charge at the singular seam. -/
theorem deposit_sum_zero (n : ℕ) (v : Fin n → V) :
    ∑ i, deposit n v i = 0 := by
  classical
  induction n with
  | zero => simp [deposit]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp [deposit,Finset.sum_sub_distrib,ih]

/-- Conversely EVERY zero-sum collection of vertex receipts is the
boundary of this exact signed native path. -/
theorem deposit_read_of_sum_zero (n : ℕ) (w : Fin (n+1) → V)
    (hw : ∑ i,w i = 0) : deposit n (read n w) = w := by
  classical
  induction n with
  | zero =>
    funext i
    have hi : i=0 := Fin.eq_zero i
    subst i
    simpa [deposit] using hw.symm
  | succ n ih =>
    let u : Fin (n+1) → V := Fin.tail w + Pi.single (0 : Fin (n+1)) (w 0)
    have hu : ∑ i, u i = 0 := by
      rw [Fin.sum_univ_succ] at hw
      simpa [u,Finset.sum_add_distrib,Fin.tail,add_comm] using hw
    rw [read,deposit,Fin.cons_zero,Fin.tail_cons]
    change Fin.cons (w 0) (deposit n (read n u) - Pi.single (0 : Fin (n+1)) (w 0)) = w
    rw [ih u hu]
    change Fin.cons (w 0) (Fin.tail w + Pi.single (0 : Fin (n+1)) (w 0) -
      Pi.single (0 : Fin (n+1)) (w 0)) = w
    rw [add_sub_cancel_right,Fin.cons_self_tail]

section Natural
variable {W : Type*} [AddCommGroup W] [Module ℚ W]

private theorem map_single (f : V →ₗ[ℚ] W) {ι : Type*} [DecidableEq ι]
    (i j : ι) (v : V) : f (Pi.single (M := fun _ : ι => V) i v j) = Pi.single (M := fun _ : ι => W) i (f v) j := by
  classical
  by_cases h : i=j
  · subst j; simp
  · simp [Ne.symm h]

theorem deposit_natural (f : V →ₗ[ℚ] W) (n : ℕ) (v : Fin n → V) :
    (fun i => f (deposit n v i)) = deposit n (fun i => f (v i)) := by
  classical
  induction n with
  | zero => funext i; simp [deposit]
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [deposit]
    · simp only [deposit,Fin.cons_succ,Pi.sub_apply,map_sub,map_single]
      exact congrArg (fun a => a - Pi.single (M := fun _ : Fin (n+1) => W) (0 : Fin (n+1)) (f (v 0)) j)
        (congrFun (ih (Fin.tail v)) j)

theorem read_natural (f : V →ₗ[ℚ] W) (n : ℕ) (w : Fin (n+1) → V) :
    (fun i => f (read n w i)) = read n (fun i => f (w i)) := by
  classical
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [read]
    · simp only [read,Fin.cons_succ]
      let u : Fin (n+1) → V := Fin.tail w + Pi.single (0 : Fin (n+1)) (w 0)
      have h := congrFun (ih u) j
      have hu : (fun i => f (u i)) =
          Fin.tail (fun i => f (w i)) + Pi.single (0 : Fin (n+1)) (f (w 0)) := by
        funext k
        simp only [u,Pi.add_apply,map_add,map_single,Fin.tail]
      rw [hu] at h
      exact h

/-- An actual auxiliary representative of a signed chain, with
cycle-compatible vertex reads, gives actual original native cycles
for ALL of its edge labels. No quotient selector is used. -/
theorem native_return_all_chain_labels
    {A A0 Y : Type*}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup A0] [Module ℚ A0]
    [AddCommGroup Y] [Module ℚ Y]
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] V) (n : ℕ)
    (r : Fin (n+1) → Y →ₗ[ℚ] V) (R : Fin (n+1) → A →ₗ[ℚ] A0)
    (hnat : ∀ i a, cl0 (R i a) = r i (cl a))
    (v : Fin n → V) (a : A) (hread : ∀ i, r i (cl a) = deposit n v i) :
    ∀ i, cl0 (read n (fun j => R j a) i) = v i := by
  have h : (fun j => cl0 (R j a)) = deposit n v := by
    funext j
    exact (hnat j a).trans (hread j)
  intro i
  have hnat' := congrFun (read_natural cl0 n (fun j => R j a)) i
  rw [h,read_deposit] at hnat'
  exact hnat'

end Natural


/-- Linear form of the explicit path, so its exact finite rank and
the source quotient can be read without introducing new coordinates. -/
def depositLinear (n : ℕ) : (Fin n → V) →ₗ[ℚ] (Fin (n+1) → V) where
  toFun := deposit n
  map_add' a b := by
    funext i
    let u : Fin n → V × V := fun j => (a j,b j)
    have ha := congrFun (deposit_natural (LinearMap.fst ℚ V V) n u) i
    have hb := congrFun (deposit_natural (LinearMap.snd ℚ V V) n u) i
    have hs := congrFun (deposit_natural
      (LinearMap.fst ℚ V V + LinearMap.snd ℚ V V) n u) i
    change (deposit n u i).1 = deposit n a i at ha
    change (deposit n u i).2 = deposit n b i at hb
    change (deposit n u i).1 + (deposit n u i).2 = deposit n (a+b) i at hs
    rw [ha,hb] at hs
    exact hs.symm
  map_smul' t a := by
    funext i
    have h := congrFun (deposit_natural (t • (LinearMap.id : V →ₗ[ℚ] V)) n a) i
    change t • deposit n a i = deposit n (t • a) i at h
    exact h.symm

def totalCharge (n : ℕ) : (Fin (n+1) → V) →ₗ[ℚ] V where
  toFun w := ∑ i,w i
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum]

/-- Exact image, not merely a dimension estimate. -/
theorem range_path_eq_zero_charge (n : ℕ) :
    LinearMap.range (depositLinear (V := V) n) = LinearMap.ker (totalCharge n) := by
  ext w
  constructor
  · rintro ⟨v,rfl⟩
    exact LinearMap.mem_ker.mpr (deposit_sum_zero n v)
  · intro hw
    exact ⟨read n w,deposit_read_of_sum_zero n w (LinearMap.mem_ker.mp hw)⟩

theorem path_rank_exact [FiniteDimensional ℚ V] (n : ℕ) :
    Module.finrank ℚ (LinearMap.range (depositLinear (V := V) n)) =
      n * Module.finrank ℚ V := by
  rw [LinearMap.finrank_range_of_inj (deposit_injective n)]
  simp [Module.finrank_pi_fintype]

/-- No actual source is lost in the signed path quotient: if every
vertex receipt is in the existing source sector, all edge labels
are in it as well, even if that sector is proper. -/
theorem path_source_reflection (U : Submodule ℚ V) (n : ℕ) (v : Fin n → V)
    (h : ∀ i, deposit n v i ∈ U) : ∀ i, v i ∈ U := by
  have hz : deposit n (fun i => U.mkQ (v i)) = 0 := by
    rw [← deposit_natural U.mkQ]
    funext i
    exact (Submodule.Quotient.mk_eq_zero U).mpr (h i)
  have hz' : deposit n (fun i => U.mkQ (v i)) = deposit n (0 : Fin n → V ⧸ U) := by
    change deposit n (fun i => U.mkQ (v i)) = depositLinear n 0
    rw [map_zero]
    exact hz
  have heq := deposit_injective n hz'
  intro i
  exact (Submodule.Quotient.mk_eq_zero U).mp (congrFun heq i)

/-- The repeated conic seam has exactly n copies of the original
defect, for n contracted interiors. -/
theorem quotient_path_rank [FiniteDimensional ℚ V] (U : Submodule ℚ V) (n : ℕ) :
    Module.finrank ℚ (LinearMap.range (depositLinear (V := V ⧸ U) n)) =
      n * Module.finrank ℚ (V ⧸ U) :=
  path_rank_exact n

#print axioms read_deposit
#print axioms deposit_sum_zero
#print axioms deposit_read_of_sum_zero
#print axioms deposit_natural
#print axioms read_natural
#print axioms native_return_all_chain_labels
#print axioms range_path_eq_zero_charge
#print axioms path_rank_exact
#print axioms path_source_reflection
#print axioms quotient_path_rank
end GSTOwnerExoticSeamPath
