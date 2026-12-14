import GSTOwnerCyclotomicCollision
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.ZMod.Basic

/-!
# GST cardinal cyclic jets

The signed collection of component labels is a cyclic augmentation
lattice. Unlike rational averaging, its prime-characteristic finite
differences require no division. The unit leading receipt below is
valid over any commutative ring and survives reduction at every prime.
-/
noncomputable section
namespace GSTOwnerPrimeJetCollision
open scoped BigOperators

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def shift (m : ℕ) : Module.End R (Fin m → V) where
  toFun w i := w ((finRotate m).symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def delta (m : ℕ) : Module.End R (Fin m → V) := shift m - 1

def headPacket (n : ℕ) : V →ₗ[R] (Fin (n+1) → V) :=
  LinearMap.single R (fun _ => V) 0

def jet (n k : ℕ) : V →ₗ[R] (Fin (n+1) → V) :=
  ((delta (R := R) (V := V) (n+1)) ^ k).comp (headPacket n)

theorem jet_succ (n k : ℕ) (v : V) :
    jet (R := R) n (k+1) v = delta (R := R) (n+1) (jet (R := R) n k v) := by
  simp [jet,pow_succ',Module.End.mul_apply]

theorem delta_apply (m : ℕ) (w : Fin m → V) (i : Fin m) :
    delta (R := R) m w i = w ((finRotate m).symm i) - w i := rfl

theorem jet_zero_above (n k : ℕ) (v : V) (i : Fin (n+1))
    (hi : k < i.val) : jet (R := R) n k v i = 0 := by
  induction k generalizing i with
  | zero =>
    have hine : i ≠ 0 := by
      intro h
      subst i
      simp at hi
    simp [jet,headPacket,Pi.single_eq_of_ne hine]
  | succ k ih =>
    rw [jet_succ,delta_apply]
    have hine : i ≠ 0 := by
      intro h
      subst i
      simp at hi
    have hp : k < ((finRotate (n+1)).symm i).val := by
      rw [coe_finRotate_symm_of_ne_zero hine]
      omega
    rw [ih _ hp,ih _ (by omega),sub_self]

/-- The terminal (not wrapped) receipt is a unit in every characteristic. -/
theorem jet_unit_receipt (n k : ℕ) (hk : k < n+1) (v : V) :
    jet (R := R) n k v ⟨k,hk⟩ = v := by
  induction k with
  | zero => simp [jet,headPacket]
  | succ k ih =>
    rw [jet_succ,delta_apply]
    have h : (finRotate (n+1)).symm ⟨k+1,hk⟩ = ⟨k,by omega⟩ := by
      apply (finRotate (n+1)).injective
      rw [Equiv.apply_symm_apply]
      exact (finRotate_of_lt (by omega : k < n)).symm
    rw [h,ih (by omega),jet_zero_above n k v _ (by simp),sub_zero]

theorem total_delta_zero (m : ℕ) (w : Fin m → V) :
    ∑ i, delta (R := R) m w i = 0 := by
  simp only [delta_apply,Finset.sum_sub_distrib]
  rw [Equiv.sum_comp]
  exact sub_self _

theorem positive_jet_charge_zero (n k : ℕ) (v : V) :
    ∑ i, jet (R := R) n (k+1) v i = 0 := by
  simp only [jet_succ]
  exact total_delta_zero _ _

/-- A signed characteristic-free finite jet is already in the
zero-charge path. If it is represented by actual native component
cycles, its unit vertex gives the native class back, not merely
a numerical rank claim. -/
theorem source_of_jet_receipt
    {A : Type*} [AddCommGroup A] [Module R A]
    (cl : A →ₗ[R] V) (n k : ℕ) (hk : k < n+1) (v : V)
    (a : Fin (n+1) → A)
    (ha : ∀ i, cl (a i) = jet (R := R) n k v i) :
    cl (a ⟨k,hk⟩) = v := by
  rw [ha,jet_unit_receipt]

/-- If the first finite jet of a zero-charge seed is killed,
there is no nonzero residual label. No averaging denominator. -/
theorem residual_zero_of_one_jet (n j : ℕ) (hj : j+1 < n+1)
    (v : V) (h : (delta (R := R) (n+1) ^ j) (jet (R := R) n 1 v) = 0) :
    v = 0 := by
  have h' : jet (R := R) n (j+1) v = 0 := by
    simpa [jet,pow_succ,Module.End.mul_apply] using h
  simpa only [jet_unit_receipt n (j+1) hj,Pi.zero_apply] using
    congrFun h' ⟨j+1,hj⟩

open scoped Fin.NatCast in
/-- Cyclic shift at arbitrary cardinal depth. -/
theorem shift_pow_apply (n k : ℕ) (w : Fin (n+1) → V) (i : Fin (n+1)) :
    ((shift (R := R) (n+1)) ^ k) w i = w (i - (k : Fin (n+1))) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply]
    change ((shift (R := R) (n+1)) ^ k) w ((finRotate (n+1)).symm i) = _
    rw [ih,finRotate_symm_apply,Nat.cast_succ,sub_add_eq_sub_sub]
    congr 1
    abel

open scoped Fin.NatCast in
theorem shift_order (n : ℕ) :
    (shift (R := R) (V := V) (n+1)) ^ (n+1) = 1 := by
  ext w i
  simp [shift_pow_apply]

/-- No characteristic-zero average: prime cyclic finite difference
is actually nilpotent on the entire modular component body. -/
theorem prime_nilpotence (n : ℕ) (hp : (n+1).Prime)
    {W : Type*} [AddCommGroup W] [Module (ZMod (n+1)) W] :
    (delta (R := ZMod (n+1)) (V := W) (n+1)) ^ (n+1) = 0 := by
  let T := shift (R := ZMod (n+1)) (V := W) (n+1)
  have hc : Commute T (-1 : Module.End (ZMod (n+1)) (Fin (n+1) → W)) :=
    (Commute.one_right T).neg_right
  have hcast : ((n+1 : ℕ) : Module.End (ZMod (n+1)) (Fin (n+1) → W)) = 0 := by
    apply LinearMap.ext
    intro x
    rw [Module.End.natCast_apply,LinearMap.zero_apply]
    exact ZModModule.char_nsmul_eq_zero _ _
  have hsign : (-1 : Module.End (ZMod (n+1)) (Fin (n+1) → W)) ^ (n+1) = -1 := by
    rcases hp.eq_two_or_odd' with h | h
    · have hh := congrArg (fun k : ℕ => (-1 : Module.End (ZMod (n+1)) (Fin (n+1) → W)) ^ k) h
      rw [hh]
      have hsq : (-1 : Module.End (ZMod (n+1)) (Fin (n+1) → W)) ^ 2 = 1 := by
        apply LinearMap.ext
        intro x
        simp [pow_two]
      rw [hsq]
      have hz : (2 : Module.End (ZMod (n+1)) (Fin (n+1) → W)) = 0 := by
        exact (congrArg (fun k : ℕ => (k : Module.End (ZMod (n+1)) (Fin (n+1) → W))) h).symm.trans hcast
      have he : (1 : Module.End (ZMod (n+1)) (Fin (n+1) → W)) + 1 = 0 := by
        simpa [one_add_one_eq_two] using hz
      exact eq_neg_of_add_eq_zero_left he
    · exact Odd.neg_one_pow (α := Module.End (ZMod (n+1)) (Fin (n+1) → W)) h
  change (T-1) ^ (n+1) = 0
  rw [sub_eq_add_neg,hc.add_pow_prime_eq hp,hcast,zero_mul,zero_mul,zero_mul,add_zero,hsign]
  change shift (R := ZMod (n+1)) (V := W) (n+1) ^ (n+1) + -1 = 0
  rw [shift_order,add_neg_cancel]

/-- Recursive prime-power cardinal waves, including characteristic
two, using a single characteristic parameter and arbitrary chart size. -/
theorem prime_power_nilpotence (n ell r : ℕ) (hp : ell.Prime)
    (hm : n+1 = ell^r) {W : Type*} [AddCommGroup W] [Module (ZMod ell) W] :
    (delta (R := ZMod ell) (V := W) (n+1)) ^ (n+1) = 0 := by
  let S := Module.End (ZMod ell) (Fin (n+1) → W)
  let T : S := shift (n+1)
  have hcast : (ell : S) = 0 := by
    apply LinearMap.ext
    intro x
    rw [Module.End.natCast_apply,LinearMap.zero_apply]
    exact ZModModule.char_nsmul_eq_zero _ _
  have hcomm : Commute (-1 : S) 1 := Commute.one_right _
  have hsg : (-1 : S) ^ (ell^r) = -1 := by
    have h := hcomm.add_pow_prime_pow_eq hp r
    rw [neg_add_cancel,zero_pow (pow_ne_zero _ hp.ne_zero),one_pow,
      hcast,zero_mul,zero_mul,zero_mul,add_zero] at h
    exact eq_neg_iff_add_eq_zero.mpr h.symm
  have hT : T ^ (ell^r) = 1 := by
    rw [← hm]
    exact shift_order n
  change (T-1) ^ (n+1) = 0
  calc
    (T-1) ^ (n+1) = (T-1) ^ (ell^r) := congrArg (fun k : ℕ => (T-1)^k) hm
    _ = 0 := by
      rw [sub_eq_add_neg,(Commute.one_right T).neg_right.add_pow_prime_pow_eq hp r,
        hcast,zero_mul,zero_mul,zero_mul,add_zero,hT,hsg,add_neg_cancel]

theorem jet_comp_power (n a b : ℕ) (v : V) :
    (delta (R := R) (n+1) ^ a) (jet (R := R) n b v) =
      jet (R := R) n (a+b) v := by
  simp [jet,pow_add,Module.End.mul_apply]

/-- The upper cardinal jet table uses descending receipt addresses.
Its diagonal is the literal identity, over any coefficient ring. -/
def highJets (n c : ℕ) : (Fin c → V) →ₗ[R] (Fin (n+1) → V) :=
  ∑ i : Fin c, (jet (R := R) n (n-i.val)).comp (LinearMap.proj i)

theorem highJets_apply (n c : ℕ) (v : Fin c → V) (i : Fin (n+1)) :
    highJets (R := R) n c v i = ∑ k : Fin c, jet (R := R) n (n-k.val) (v k) i := by
  simp [highJets,LinearMap.sum_apply,Finset.sum_apply]

theorem highJets_injective (n c : ℕ) (hc : c ≤ n+1) :
    Function.Injective (highJets (R := R) (V := V) n c) := by
  intro a b hab
  let v := a-b
  have hz : highJets (R := R) n c v = 0 := by
    change highJets (R := R) n c (a-b)=0
    rw [map_sub,hab,sub_self]
  have hv : ∀ i : Fin c, v i=0 := by
    intro i
    induction i using Fin.strong_induction_on with
    | h i ih =>
      let t : Fin (n+1) := ⟨n-i.val,by omega⟩
      have hs := congrFun hz t
      rw [highJets_apply] at hs
      rw [Finset.sum_eq_single i] at hs
      · change jet (R := R) n (n-i.val) (v i) ⟨n-i.val,by omega⟩ = 0 at hs
        rwa [jet_unit_receipt] at hs
      · intro k _ hk
        by_cases hki : k < i
        · rw [ih k hki,map_zero,Pi.zero_apply]
        · apply jet_zero_above
          change n-k.val < n-i.val
          have hik : i.val < k.val := by
            have : i < k := lt_of_le_of_ne (le_of_not_gt hki) (Ne.symm hk)
            exact this
          omega
      · simp
  exact sub_eq_zero.mp (funext hv)

section NativeBatch
variable {A : Type*} [AddCommGroup A] [Module R A]

theorem jet_natural (cl : A →ₗ[R] V) (n k : ℕ) (a : A) :
    (fun i => cl (jet (R := R) n k a i)) = jet (R := R) n k (cl a) := by
  induction k with
  | zero =>
    funext i
    by_cases hi : i=0
    · subst i; simp [jet,headPacket]
    · simp [jet,headPacket,Pi.single_eq_of_ne hi]
  | succ k ih =>
    funext i
    simp only [jet_succ,delta_apply,map_sub]
    rw [← congrFun ih ((finRotate (n+1)).symm i),← congrFun ih i]

theorem highJets_natural (cl : A →ₗ[R] V) (n c : ℕ) (a : Fin c → A) :
    (fun i => cl (highJets (R := R) n c a i)) =
      highJets (R := R) n c (fun j => cl (a j)) := by
  funext i
  simp only [highJets_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact congrFun (jet_natural cl n (n-j.val) (a j)) i

/-- One actual batch of component reads for a triangular high-jet
packet recovers EVERY input class separately. Apply this over
the residue ring after the actual native read, not to a formal
cohomology selector. -/
theorem all_sources_of_one_jet_batch (cl : A →ₗ[R] V)
    (n c : ℕ) (hc : c ≤ n+1) (v : Fin c → V) (a : Fin (n+1) → A)
    (ha : ∀ i, cl (a i) = highJets (R := R) n c v i) :
    ∀ j, v j ∈ LinearMap.range cl := by
  let q := (LinearMap.range cl).mkQ
  have hzero : highJets (R := R) n c (fun j => q (v j)) = 0 := by
    rw [← highJets_natural q n c v]
    funext i
    rw [← ha i]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a i,rfl⟩
  have hv : (fun j => q (v j)) = 0 :=
    highJets_injective n c hc (by simpa only [map_zero] using hzero)
  intro j
  apply (Submodule.Quotient.mk_eq_zero _).mp
  exact congrFun hv j

end NativeBatch

section Rank
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W]

theorem highJets_rank (n c : ℕ) (hc : c ≤ n+1) :
    Module.finrank K (LinearMap.range (highJets (R := K) (V := W) n c)) =
      c * Module.finrank K W := by
  rw [LinearMap.finrank_range_of_inj (highJets_injective n c hc),Module.finrank_pi_fintype]
  simp

/-- The modular tail contains at least the indicated number of
independent whole-world labels. This proof does not even need
prime characteristic or nilpotence. -/
theorem jet_power_rank_lower (n a : ℕ) (ha : a ≤ n+1) :
    (n+1-a) * Module.finrank K W ≤
      Module.finrank K (LinearMap.range ((delta (R := K) (V := W) (n+1)) ^ a)) := by
  let c := n+1-a
  have hsub : LinearMap.range (highJets (R := K) (V := W) n c) ≤
      LinearMap.range ((delta (R := K) (V := W) (n+1)) ^ a) := by
    rintro y ⟨v,rfl⟩
    refine ⟨∑ i : Fin c, jet (R := K) n (n-i.val-a) (v i),?_⟩
    rw [map_sum]
    change _ = (∑ i : Fin c, (jet (R := K) n (n-i.val)).comp (LinearMap.proj i)) v
    simp only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [jet_comp_power]
    have he : a+(n-i.val-a)=n-i.val := by
      have hi := i.isLt
      dsimp [c] at hi
      omega
    rw [he]
  have h := Submodule.finrank_mono hsub
  rw [highJets_rank n c (by dsimp [c];omega)] at h
  exact h

/-- An independent bounded jet rank would annihilate the whole
source quotient rather than merely one test direction. -/
theorem residual_rank_zero_of_small_jet (n a : ℕ) (ha : a < n+1)
    (hsmall : Module.finrank K (LinearMap.range
      ((delta (R := K) (V := W) (n+1)) ^ a)) < n+1-a) :
    Module.finrank K W = 0 := by
  have hlow := jet_power_rank_lower (K := K) (W := W) n a ha.le
  by_contra hn
  have hpos : 1 ≤ Module.finrank K W := Nat.one_le_iff_ne_zero.mpr hn
  have hm := Nat.mul_le_mul_left (n+1-a) hpos
  rw [mul_one] at hm
  omega

/-- Exact tail dimensions once the one whole cardinal period is
nilpotent. The complementary backwards jets are independent kernel
letters. This leaves no possible hidden smaller Jordan block. -/
theorem jet_power_rank_exact (n a : ℕ) (ha : a ≤ n+1)
    (hnil : (delta (R := K) (V := W) (n+1)) ^ (n+1) = 0) :
    Module.finrank K (LinearMap.range ((delta (R := K) (V := W) (n+1)) ^ a)) =
      (n+1-a) * Module.finrank K W := by
  have hsub : LinearMap.range (highJets (R := K) (V := W) n a) ≤
      LinearMap.ker ((delta (R := K) (V := W) (n+1)) ^ a) := by
    rintro x ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change ((delta (R := K) (V := W) (n+1)) ^ a) ((∑ i : Fin a, (jet (R := K) n (n-i.val)).comp (LinearMap.proj i)) v) = 0
    simp only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [jet_comp_power]
    have hei : n+1 ≤ a+(n-i.val) := by
      have hi := i.isLt
      omega
    have hsum : a+(n-i.val)=(n+1)+(a+(n-i.val)-(n+1)) := by omega
    rw [hsum,jet,pow_add,hnil,zero_mul,LinearMap.zero_comp,LinearMap.zero_apply]
  have hker := Submodule.finrank_mono hsub
  rw [highJets_rank n a ha] at hker
  have hrange := jet_power_rank_lower (K := K) (W := W) n a ha
  have hdim := (((delta (R := K) (V := W) (n+1)) ^ a)).finrank_range_add_finrank_ker
  rw [Module.finrank_pi_fintype] at hdim
  simp at hdim
  have hs : (n+1-a)*Module.finrank K W + a*Module.finrank K W =
      (n+1)*Module.finrank K W := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

/-- The zero-charge seam is the complete finite-difference range,
not a selected subspace or an assumption of a cycle source. -/
def totalCharge (n : ℕ) : (Fin (n+1) → W) →ₗ[K] W where
  toFun w := ∑ i,w i
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' t a := by simp [Finset.smul_sum]

omit [FiniteDimensional K W] in
theorem totalCharge_surjective (n : ℕ) :
    Function.Surjective (totalCharge (K := K) (W := W) n) := by
  intro w
  refine ⟨Pi.single 0 w,?_⟩
  simp [totalCharge]

theorem augmentation_range (n : ℕ) :
    LinearMap.range (delta (R := K) (V := W) (n+1)) =
      LinearMap.ker (totalCharge (K := K) (W := W) n) := by
  have hsub : LinearMap.range (delta (R := K) (V := W) (n+1)) ≤
      LinearMap.ker (totalCharge (K := K) (W := W) n) := by
    rintro x ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact total_delta_zero _ _
  apply Submodule.eq_of_le_of_finrank_le hsub
  have hlo := jet_power_rank_lower (K := K) (W := W) n 1 (by omega)
  rw [pow_one] at hlo
  simp at hlo
  have hs := (totalCharge (K := K) (W := W) n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (totalCharge_surjective n),finrank_top,
    Module.finrank_pi_fintype] at hs
  simp at hs
  have hs' : (n+1)*Module.finrank K W = n*Module.finrank K W + Module.finrank K W := by
    simp [Nat.add_mul]
  rw [hs'] at hs
  omega

end Rank

#print axioms shift_order
#print axioms prime_nilpotence
#print axioms prime_power_nilpotence
#print axioms jet_power_rank_exact
#print axioms augmentation_range
#print axioms all_sources_of_one_jet_batch
#print axioms highJets_injective
#print axioms highJets_rank
#print axioms jet_power_rank_lower
#print axioms residual_rank_zero_of_small_jet
#print axioms jet_unit_receipt
#print axioms positive_jet_charge_zero
#print axioms source_of_jet_receipt
#print axioms residual_zero_of_one_jet
end GSTOwnerPrimeJetCollision
