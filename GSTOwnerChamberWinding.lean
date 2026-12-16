import GSTOwnerPrimitiveCollision
import GSTOwnerGradedDefectAmplification
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-! # GST cardinal chamber winding

Two genuine algebraic chamber decompositions may transport a residual
with different graded charges. The winding theorem cancels the residual
when the return charge is unequal. Evaluation at positive integral
cardinality preserves a nonnegative residual and admits a signed
multi-chamber collision certificate. The surgery interval identities
track all exceptional directions without discarding an opposing chart.
The geometric applicability of the chamber equations is separate. -/
noncomputable section
open scoped BigOperators
namespace GSTOwnerChamberWinding
open Polynomial

abbrev Charge := Polynomial ℚ

def interval (a n : ℕ) : Charge :=
  ∑ i ∈ Finset.range n, X ^ (a+i)

@[simp] theorem interval_zero (a : ℕ) : interval a 0 = 0 := by simp [interval]

theorem interval_append (a n m : ℕ) :
    interval a n + interval (a+n) m = interval a (n+m) := by
  unfold interval
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  omega

theorem interval_head (a n : ℕ) :
    X ^ a + interval (a+1) n = interval a (n+1) := by
  simpa [interval, Nat.add_comm n 1] using interval_append a 1 n

/-- Length blocks may encode arbitrary multiplicities of normal weights. -/
def weightBlocks : ℕ → List ℕ → Charge
  | _, [] => 0
  | a, m::ms => interval a m + weightBlocks (a+m) ms

theorem weightBlocks_exact (a : ℕ) (ms : List ℕ) :
    weightBlocks a ms = interval a ms.sum := by
  induction ms generalizing a with
  | nil => simp [weightBlocks]
  | cons m ms ih =>
    simp only [weightBlocks,List.sum_cons,ih]
    exact interval_append a m ms.sum

/-- When zero normal weights exist, their fixed blowup contributes
the entire missing interior, between the negative and positive blocks. -/
theorem surgery_with_zero (n z p : ℕ) (hz : 0 < z) :
    interval 1 n + interval (n+1) (z-1) + interval (n+z) p =
      interval 1 (n+z+p-1) := by
  have h1 : 1+n = n+1 := by omega
  rw [← h1,interval_append]
  have h2 : 1+(n+(z-1)) = n+z := by omega
  rw [← h2,interval_append]
  congr 1
  omega

/-- With no zero normal weight, the original fixed component must
be subtracted exactly once. This signed correction prevents a fake
surplus when the two exceptional weight blocks meet. -/
theorem surgery_without_zero (n p : ℕ) (hc : 0 < n+p) :
    interval 1 n + interval n p - X ^ n = interval 1 (n+p-1) := by
  by_cases hp : 0 < p
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [← interval_head n k]
    have h1 : n+1 = 1+n := by omega
    rw [h1]
    have hh := interval_append 1 n k
    have he : n+(k+1)-1 = n+k := by omega
    rw [he,← hh]
    ring
  · have hp0 : p = 0 := by omega
    subst p
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [interval_zero,add_zero]
    have hh := interval_append 1 k 1
    have hs : interval (1+k) 1 = X^(k+1) := by simp [interval,Nat.add_comm]
    rw [hs] at hh
    rw [← hh]
    simp

/-- Actual consecutive chart returns multiply their charges. -/
theorem winding_transport (P Q D : ℕ → Charge) (n : ℕ)
    (h : ∀ i < n, P i * D i = Q i * D (i+1)) :
    (∏ i ∈ Finset.range n, P i) * D 0 =
      (∏ i ∈ Finset.range n, Q i) * D n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun i hi => h i (by omega))
    have hn := h n (by omega)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc
      _ = P n * ((∏ i ∈ Finset.range n, P i) * D 0) := by ring
      _ = P n * ((∏ i ∈ Finset.range n, Q i) * D n) := by rw [hprev]
      _ = (∏ i ∈ Finset.range n, Q i) * (P n * D n) := by ring
      _ = (∏ i ∈ Finset.range n, Q i) * (Q n * D (n+1)) := by rw [hn]
      _ = _ := by ring

/-- An unequal closed winding annihilates the entire graded defect,
not merely its evaluation in one degree. -/
theorem winding_birth (P Q D : ℕ → Charge) (n : ℕ)
    (h : ∀ i < n, P i * D i = Q i * D (i+1))
    (hclose : D n = D 0)
    (hasym : (∏ i ∈ Finset.range n, P i) ≠ ∏ i ∈ Finset.range n, Q i) :
    D 0 = 0 := by
  have he := winding_transport P Q D n h
  rw [hclose] at he
  have hz : ((∏ i ∈ Finset.range n, P i) - ∏ i ∈ Finset.range n, Q i) * D 0 = 0 := by
    rw [sub_mul,he,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hasym)

/-- A cardinal value retains every nonnegative finite-grade defect. -/
def defectValue (B m : ℕ) (d : ℕ → ℕ) : ℚ :=
  ∑ k ∈ Finset.range (m+1), (d k : ℚ) * (B : ℚ)^k

theorem defectValue_nonneg (B m : ℕ) (d : ℕ → ℕ) :
    0 ≤ defectValue B m d := by
  unfold defectValue
  positivity

theorem defectValue_zero (B m : ℕ) (hB : 0 < B) (d : ℕ → ℕ)
    (h : defectValue B m d = 0) :
    ∀ k ≤ m, d k = 0 := by
  intro k hk
  unfold defectValue at h
  have hs := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.range (m+1)) => by positivity :
      ∀ i ∈ Finset.range (m+1), 0 ≤ (d i : ℚ) * (B : ℚ)^i)).mp h
  have hzero := hs k (Finset.mem_range.mpr (by omega))
  have hp : 0 < (B : ℚ)^k := by positivity
  have hcast := (mul_eq_zero.mp hzero).resolve_right (ne_of_gt hp)
  exact_mod_cast hcast

/-- A signed combination of genuine chamber collisions with strictly
positive net charge proves every nonnegative defect zero. No individual
source in the unknown sector is assumed. -/
theorem positive_chamber_birth {I J : Type*} [Fintype I] [Fintype J]
    (M : I → J → ℚ) (d : J → ℚ) (hd : ∀ j, 0 ≤ d j)
    (h : ∀ i, ∑ j, M i j * d j = 0) (c : I → ℚ)
    (hpos : ∀ j, 0 < ∑ i, c i * M i j) :
    ∀ j, d j = 0 := by
  classical
  have hz : ∑ j, (∑ i, c i * M i j) * d j = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc,← Finset.mul_sum,h,mul_zero,Finset.sum_const_zero]
  intro j
  have hn : ∀ j' ∈ (Finset.univ : Finset J),
      0 ≤ (∑ i, c i * M i j') * d j' :=
    fun j' _ => mul_nonneg (le_of_lt (hpos j')) (hd j')
  have he := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz j (Finset.mem_univ j)
  exact (mul_eq_zero.mp he).resolve_left (ne_of_gt (hpos j))

theorem graded_chamber_birth {I J : Type*} [Fintype I] [Fintype J]
    (B m : ℕ) (hB : 0 < B) (M : I → J → ℚ)
    (d : J → ℕ → ℕ)
    (h : ∀ i, ∑ j, M i j * defectValue B m (d j) = 0)
    (c : I → ℚ) (hpos : ∀ j, 0 < ∑ i, c i * M i j) :
    ∀ j k, k ≤ m → d j k = 0 := by
  have hz := positive_chamber_birth M (fun j => defectValue B m (d j))
    (fun _ => defectValue_nonneg _ _ _) h c hpos
  intro j
  exact defectValue_zero B m hB (d j) (hz j)

/-- Same-X native source extraction from the graded chamber certificate.
The actual cycle class maps remain unchanged. -/
theorem chamber_native_source {I J : Type*} [Fintype I] [Fintype J]
    {A H : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Module ℚ (A j)]
    [∀ j, AddCommGroup (H j)] [∀ j, Module ℚ (H j)]
    [∀ j, FiniteDimensional ℚ (H j)]
    (cl : ∀ j, A j →ₗ[ℚ] H j)
    (M : I → J → ℚ) (c : I → ℚ)
    (h : ∀ i, ∑ j, M i j *
      (Module.finrank ℚ (H j ⧸ LinearMap.range (cl j)) : ℚ) = 0)
    (hpos : ∀ j, 0 < ∑ i, c i * M i j) :
    ∀ j, Function.Surjective (cl j) := by
  have hz := positive_chamber_birth M
    (fun j => (Module.finrank ℚ (H j ⧸ LinearMap.range (cl j)) : ℚ))
    (fun _ => by positivity) h c hpos
  intro j
  have hn : Module.finrank ℚ (H j ⧸ LinearMap.range (cl j)) = 0 := by
    exact_mod_cast hz j
  have htop : LinearMap.range (cl j) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have he := (LinearMap.range (cl j)).finrank_quotient_add_finrank
    omega
  exact LinearMap.range_eq_top.mp htop

/-- One-sided chamber budgets suffice: the certified signed weights are
nonnegative when only upper bounds, not equalities, are available. -/
theorem positive_budget_birth {I J : Type*} [Fintype I] [Fintype J]
    (M : I → J → ℚ) (d : J → ℚ) (hd : ∀ j, 0 ≤ d j)
    (h : ∀ i, ∑ j, M i j * d j ≤ 0) (c : I → ℚ)
    (hc : ∀ i, 0 ≤ c i)
    (hpos : ∀ j, 0 < ∑ i, c i * M i j) :
    ∀ j, d j = 0 := by
  classical
  have hsum : ∑ j, (∑ i, c i * M i j) * d j ≤ 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc,← Finset.mul_sum]
    exact Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hc i) (h i))
  have hn : ∀ j' ∈ (Finset.univ : Finset J),
      0 ≤ (∑ i, c i * M i j') * d j' :=
    fun j' _ => mul_nonneg (le_of_lt (hpos j')) (hd j')
  have hz := le_antisymm hsum (Finset.sum_nonneg hn)
  intro j
  have he := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz j (Finset.mem_univ j)
  exact (mul_eq_zero.mp he).resolve_left (ne_of_gt (hpos j))

/-- Rotation through a common auxiliary carrier: if the complementary
chart and the already known base terms are native, the SAME original
class has an actual native representative. This is the owner graded
deposit/read identity with no source hypothesis on the original chart. -/
theorem rotation_native_return
    {A H B K Y : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup H] [Module ℚ H] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup K] [Module ℚ K] [AddCommGroup Y] [Module ℚ Y]
    (cl : A →ₗ[ℚ] H) (cl' : B →ₗ[ℚ] K)
    (e : H →ₗ[ℚ] Y) (r : Y →ₗ[ℚ] H)
    (e' : K →ₗ[ℚ] Y) (r' : Y →ₗ[ℚ] K)
    (readNative : B →ₗ[ℚ] A)
    (hcompat : ∀ w, cl (readNative w) = r (e' (cl' w)))
    (hret : ∀ x, r (e x) = x)
    (hbase : ∀ x, r (e x - e' (r' (e x))) ∈ LinearMap.range cl)
    (x : H) (hsource : r' (e x) ∈ LinearMap.range cl') :
    x ∈ LinearMap.range cl := by
  obtain ⟨w,hw⟩ := hsource
  obtain ⟨z,hz⟩ := hbase x
  refine ⟨z+readNative w,?_⟩
  rw [map_add,hz,hcompat,hw,map_sub,hret]
  abel

/-- A single asymmetric shift already kills an isolated residual. -/
theorem isolated_chamber_birth (a b : ℕ) (hab : a ≠ b) (D : Charge)
    (h : X^a * D = X^b * D) : D = 0 := by
  have hz : (X^a-X^b) * D = 0 := by rw [sub_mul,h,sub_self]
  have hpow : (X : Charge)^a ≠ X^b := by
    intro he
    have hd := congrArg Polynomial.natDegree he
    exact hab (by simpa using hd)
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hpow)

/-! The active odd-rank linear parity gadget is genuinely invertible
on both copies plus the scalar slot; this does not claim preservation
of the original geometric zero equations. -/
section Parity
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def oddBlock (Q : V →ₗ[K] V) (t : K) (x : V × V × K) : V × V × K :=
  (Q x.1 + t • x.2.1, t • x.1, t * x.2.2)

def oddUnblock (Q : V →ₗ[K] V) (t : K) (x : V × V × K) : V × V × K :=
  (t⁻¹ • x.2.1, t⁻¹ • (x.1 - Q (t⁻¹ • x.2.1)), t⁻¹ * x.2.2)

theorem oddBlock_left (Q : V →ₗ[K] V) {t : K} (ht : t ≠ 0) :
    Function.LeftInverse (oddUnblock Q t) (oddBlock Q t) := by
  intro x
  rcases x with ⟨x,y,z⟩
  simp [oddBlock,oddUnblock,smul_smul,ht]

theorem oddBlock_right (Q : V →ₗ[K] V) {t : K} (ht : t ≠ 0) :
    Function.RightInverse (oddUnblock Q t) (oddBlock Q t) := by
  intro x
  rcases x with ⟨x,y,z⟩
  simp [oddBlock,oddUnblock,smul_smul,ht]

theorem oddBlock_zero (Q : V →ₗ[K] V) (x : V × V × K) :
    oddBlock Q 0 x = (Q x.1,0,0) := by simp [oddBlock]

end Parity

#print axioms weightBlocks_exact
#print axioms surgery_with_zero
#print axioms surgery_without_zero
#print axioms winding_birth
#print axioms graded_chamber_birth
#print axioms chamber_native_source
#print axioms isolated_chamber_birth
#print axioms positive_budget_birth
#print axioms rotation_native_return
#print axioms oddBlock_left
#print axioms oddBlock_right
#print axioms oddBlock_zero
end GSTOwnerChamberWinding
