import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/-! Arithmetic and linear checks for the special-cut source obstruction.
This does not formalize its blowup, weak Lefschetz or local geometry. -/

open scoped BigOperators

namespace GSTSpecialCutDefectBudget

theorem conormal_rank_drop_coefficient (p d : ℚ) :
    ((p + 1) * p / 2 - (p + 1) * d + d^2) -
      (p - 1) * (p + 1 - d) + p * (p - 1) / 2 = (d - 1)^2 := by
  ring

theorem primitive_self_pairing (d v : ℚ) (hd : d ≠ 0) :
    (1 - v) / d - 2 / d + d * (1 / d)^2 = -v / d := by
  field_simp
  ring

theorem cubic_plane_checkpoint :
    ((3 : ℚ) - 1)^2 = 4 ∧
      ((1 - (1 - 3)^3) / 3 : ℚ) - 1 / 3 = 8 / 3 := by
  norm_num

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem inherited_span_cannot_detect (read : V →ₗ[ℚ] ℚ) (known : Set V)
    (h : ∀ z ∈ known, read z = 0) (x : V) (hx : x ∈ Submodule.span ℚ known) :
    read x = 0 := by
  have hb : Submodule.span ℚ known ≤ LinearMap.ker read :=
    Submodule.span_le.mpr fun z hz => LinearMap.mem_ker.mpr (h z hz)
  exact LinearMap.mem_ker.mp (hb hx)

/-- Pairing-generated sources fixed by a reflection cannot produce a
nonzero sign channel. This is the rational linear separation used in
the orthogonal K3 determinant-source theorem. -/
theorem sign_channel_not_in_fixed_span
    (rho : V →ₗ[ℚ] V) (known : Set V)
    (hfixed : ∀ x ∈ known, rho x = x) (z : V)
    (hz : z ≠ 0) (hsign : rho z = -z) :
    z ∉ Submodule.span ℚ known := by
  intro hmem
  have hs : Submodule.span ℚ known ≤ LinearMap.ker (rho - LinearMap.id) := by
    apply Submodule.span_le.mpr
    intro x hx
    apply LinearMap.mem_ker.mpr
    change rho x - x = 0
    rw [hfixed x hx, sub_self]
  have hk := LinearMap.mem_ker.mp (hs hmem)
  change rho z - z = 0 at hk
  have heq : z = -z := (sub_eq_zero.mp hk).symm.trans hsign
  have hadd : z + z = 0 := calc
    z + z = -z + z := congrArg (fun w => w + z) heq
    _ = 0 := neg_add_cancel z
  have htwo : (2 : ℚ) • z = 0 := by
    rw [two_smul, hadd]
  apply hz
  calc
    z = (1 / 2 : ℚ) • ((2 : ℚ) • z) := by
      rw [smul_smul]
      norm_num
    _ = 0 := by rw [htwo, smul_zero]

/-- A genuine cycle operator projecting to a line with a nonzero period
extracts a native representative of that line's generator. -/
theorem extract_native_line {C : Type*} [AddCommGroup C] [Module ℚ C]
    (cl : C →ₗ[ℚ] V) (P : C →ₗ[ℚ] C)
    (proj : V →ₗ[ℚ] V) (period : V →ₗ[ℚ] ℚ)
    (z : V) (hline : ∀ v, ∃ a : ℚ, proj v = a • z)
    (hcomm : ∀ c, cl (P c) = proj (cl c))
    (hperiod : ∀ v, period (proj v) = period v)
    (c : C) (hc : period (cl c) ≠ 0) :
    ∃ witness : C, cl witness = z := by
  obtain ⟨a, ha⟩ := hline (cl c)
  have hne : a ≠ 0 := by
    intro hab
    apply hc
    rw [← hperiod (cl c), ha, hab, zero_smul, map_zero]
  refine ⟨a⁻¹ • P c, ?_⟩
  rw [map_smul, hcomm, ha, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Independent size blocks must pay the triangular length budget. -/
theorem ordered_sizes_lower (a : ℕ → ℕ) (h0 : 1 ≤ a 0)
    (hstep : ∀ i, a i < a (i + 1)) : ∀ i, i + 1 ≤ a i := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    have h := hstep i
    omega

theorem triangular_sum_double (d : ℕ) :
    (∑ i ∈ Finset.range d, (i + 1)) * 2 = d * (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, ih]
    ring

theorem distinct_incidence_length_budget (a : ℕ → ℕ) (d n : ℕ)
    (h0 : 1 ≤ a 0) (hstep : ∀ i, a i < a (i + 1))
    (hn : (∑ i ∈ Finset.range d, a i) ≤ n) :
    d * (d + 1) ≤ 2 * n := by
  have hl : (∑ i ∈ Finset.range d, (i + 1)) ≤ ∑ i ∈ Finset.range d, a i :=
    Finset.sum_le_sum fun i _ => ordered_sizes_lower a h0 hstep i
  calc
    d * (d + 1) = (∑ i ∈ Finset.range d, (i + 1)) * 2 :=
      (triangular_sum_double d).symm
    _ ≤ n * 2 := Nat.mul_le_mul_right 2 (hl.trans hn)
    _ = 2 * n := Nat.mul_comm n 2

theorem picard_one_threshold : (21 : ℕ) * 22 / 2 = 231 := by decide

#print axioms distinct_incidence_length_budget
#print axioms picard_one_threshold

#print axioms sign_channel_not_in_fixed_span
#print axioms extract_native_line

#print axioms conormal_rank_drop_coefficient
#print axioms primitive_self_pairing
#print axioms cubic_plane_checkpoint
#print axioms inherited_span_cannot_detect

end GSTSpecialCutDefectBudget

namespace GSTCMNormOneSource

variable {E : Type*} [Field E] [CharZero E]

/-- The norm-one subgroup, viewed as a multiplicatively closed source set. -/
def normOne (σ : E ≃+* E) : Submonoid E where
  carrier := {x | x * σ x = 1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change x * σ x = 1 at hx
    change y * σ y = 1 at hy
    change (x * y) * σ (x * y) = 1
    rw [map_mul]
    calc
      (x * y) * (σ x * σ y) = (x * σ x) * (y * σ y) := by ring
      _ = 1 := by rw [hx, hy, mul_one]

/-- Cayley transformation: anti-invariant elements produce norm-one sources. -/
theorem cayley_norm_one (σ : E ≃+* E) (b : E) (hb : σ b = -b) :
    (1 + b) / (1 - b) ∈ normOne σ := by
  have hne : b ≠ 1 := by
    intro h
    rw [h, map_one] at hb
    norm_num at hb
  have hnneg : b ≠ -1 := by
    intro h
    rw [h, map_neg, map_one] at hb
    norm_num at hb
  have hd : 1 - b ≠ 0 := sub_ne_zero.mpr hne.symm
  have hn : 1 + b ≠ 0 := by
    intro h
    apply hnneg
    linear_combination h
  change ((1 + b) / (1 - b)) * σ ((1 + b) / (1 - b)) = 1
  rw [map_div₀, map_add, map_sub, map_one, hb]
  rw [sub_neg_eq_add, ← sub_eq_add_neg]
  field_simp <;> ring

/-- A rational field of geometric endomorphisms containing every norm-one
source must contain every anti-invariant element, by inverse Cayley. -/
theorem anti_mem (σ : E ≃+* E) (S : IntermediateField ℚ E)
    (hS : ∀ u ∈ normOne σ, u ∈ S) (b : E) (hb : σ b = -b) : b ∈ S := by
  let u := (1+b)/(1-b)
  have hu : u ∈ S := hS u (cayley_norm_one σ b hb)
  have hd : 1-b ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    rw [← h, map_one] at hb
    norm_num at hb
  have hv : u+1 ≠ 0 := by
    intro h
    dsimp [u] at h
    have he : (2 : E) = 0 := by
      field_simp [hd] at h
      linear_combination h
    exact (by norm_num : (2 : E) ≠ 0) he
  have he : (u-1)/(u+1) = b := by
    apply (div_eq_iff hv).mpr
    dsimp [u]
    field_simp [hd] <;> ring
  rw [← he]
  exact S.div_mem (S.sub_mem hu S.one_mem) (S.add_mem hu S.one_mem)

/-- One nonzero anti-invariant direction, together with norm-one sources,
generates the entire field. No geometry is asserted by this field lemma. -/
theorem norm_one_field_top (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (b : E) (hb : σ b = -b) (hbne : b ≠ 0)
    (S : IntermediateField ℚ E) (hS : ∀ u ∈ normOne σ, u ∈ S) :
    ∀ x : E, x ∈ S := by
  intro x
  have ha : x - σ x ∈ S := anti_mem σ S hS _ (by rw [map_sub, hσ]; ring)
  have hc : (x + σ x) * b ∈ S := anti_mem σ S hS _ (by
    rw [map_mul, map_add, hσ, hb]
    ring)
  have hsum : x + σ x ∈ S := by
    have h := S.div_mem hc (anti_mem σ S hS b hb)
    rwa [mul_div_cancel_right₀ _ hbne] at h
  have htwo : (2 : E) ∈ S := by
    simpa only [one_add_one_eq_two] using S.add_mem S.one_mem S.one_mem
  have hx := S.div_mem (S.add_mem hsum ha) htwo
  have he : (x + σ x + (x - σ x)) / 2 = x := by ring
  rwa [he] at hx

/-- In an algebraic extension, the rational linear span of norm-one
elements already is a field: its generators are multiplicatively closed.
Consequently the actual norm-one isometry sources span the whole CM field. -/
theorem norm_one_span_top [Algebra.IsAlgebraic ℚ E]
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (b : E) (hb : σ b = -b) (hbne : b ≠ 0) :
    Submodule.span ℚ (normOne σ : Set E) = ⊤ := by
  let A := Algebra.adjoin ℚ (normOne σ : Set E)
  have hA : A.IsAlgebraic := fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  let S : IntermediateField ℚ E := hA.toIntermediateField
  have hS : ∀ u ∈ normOne σ, u ∈ S := by
    intro u hu
    exact Algebra.subset_adjoin hu
  have ht := norm_one_field_top σ hσ b hb hbne S hS
  have he : A = ⊤ := eq_top_iff.mpr fun x _ => ht x
  have hspan : A.toSubmodule = Submodule.span ℚ (normOne σ : Set E) := by
    rw [Algebra.adjoin_eq_span, (normOne σ).closure_eq]
  rw [← hspan, he] <;> rfl

/-- The norm-one generation theorem discharges the endomorphism readout
of a native cycle-class map. When its kernel is already covered by native
cycles (e.g. divisor words on K3 x K3), actual sources for norm-one
isometries suffice for the entire Hodge fiber. -/
theorem norm_one_native_cover [Algebra.IsAlgebraic ℚ E]
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x)
    (b : E) (hb : σ b = -b) (hbne : b ≠ 0)
    {C V : Type*} [AddCommGroup C] [Module ℚ C]
    [AddCommGroup V] [Module ℚ V]
    (cl : C →ₗ[ℚ] V) (read : V →ₗ[ℚ] E)
    (hker : LinearMap.ker read ≤ LinearMap.range cl)
    (hsource : ∀ u ∈ normOne σ, ∃ c : C, read (cl c) = u) :
    ∀ v : V, ∃ c : C, cl c = v := by
  have hle : Submodule.span ℚ (normOne σ : Set E) ≤
      LinearMap.range (read.comp cl) :=
    Submodule.span_le.mpr fun u hu => by
      obtain ⟨c, hc⟩ := hsource u hu
      exact ⟨c, hc⟩
  rw [norm_one_span_top σ hσ b hb hbne] at hle
  intro v
  obtain ⟨c, hc⟩ := hle (show read v ∈ (⊤ : Submodule ℚ E) from trivial)
  change read (cl c) = read v at hc
  have hz : v - cl c ∈ LinearMap.ker read := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub, hc, sub_self]
  obtain ⟨d, hd⟩ := hker hz
  refine ⟨d+c, ?_⟩
  rw [map_add, hd, sub_add_cancel]

/-- The totally-real (identity involution) isometry route collapses to signs. -/
theorem selfadjoint_isometry_sign (a : E) (h : a*a = 1) : a = 1 ∨ a = -1 := by
  have hz : (a-1)*(a+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hz with hl | hr
  · left
    exact sub_eq_zero.mp hl
  · right
    linear_combination hr

#print axioms norm_one_native_cover
#print axioms norm_one_span_top
#print axioms norm_one_field_top
#print axioms selfadjoint_isometry_sign

end GSTCMNormOneSource

namespace GSTGlobalSingularDefect

variable {A B C P : Type*}
  [AddCommGroup A] [Module ℚ A]
  [AddCommGroup B] [Module ℚ B]
  [AddCommGroup C] [Module ℚ C]
  [AddCommGroup P] [Module ℚ P]

/-- The complementary period readout factors through the genuine global
defect when the inherited channel is its exact kernel. This is a linear
statement, not an assertion of geometric existence of the defect. -/
theorem defect_kernel_le_period_kernel
    (inc : A →ₗ[ℚ] B) (δ : B →ₗ[ℚ] C) (period : B →ₗ[ℚ] P)
    (hexact : LinearMap.ker δ ≤ LinearMap.range inc)
    (hvanish : ∀ a, period (inc a) = 0) :
    LinearMap.ker δ ≤ LinearMap.ker period := by
  intro b hb
  obtain ⟨a, ha⟩ := hexact hb
  apply LinearMap.mem_ker.mpr
  rw [← ha]
  exact hvanish a

/-- Rank-nullity makes the exact defect a bound on the period rank. -/
theorem defect_rank_bound [FiniteDimensional ℚ B] [FiniteDimensional ℚ C]
    (δ : B →ₗ[ℚ] C) (period : B →ₗ[ℚ] P)
    (h : LinearMap.ker δ ≤ LinearMap.ker period) :
    Module.finrank ℚ (LinearMap.range period) ≤ Module.finrank ℚ C := by
  have hk := Submodule.finrank_mono h
  have hd := δ.finrank_range_add_finrank_ker
  have hr := period.finrank_range_add_finrank_ker
  have hb := Submodule.finrank_mono (show LinearMap.range δ ≤ (⊤ : Submodule ℚ C) from le_top)
  rw [finrank_top] at hb
  omega

/-- Negative orientation monodromy kills the rational invariant line. -/
theorem sign_loop_forces_zero (a : ℚ) (h : -a = a) : a = 0 := by
  linarith

/-- At a split transverse node the determinant degree is twice the
normal determinant degree, equal to the rank times twist degree. -/
theorem normal_hessian_degree (p m h c : ℚ)
    (hh : h ≠ 0) (hp : p ≠ 0) (he : 2*c = 2*p*m*h) :
    m = c / (p*h) := by
  apply (eq_div_iff (mul_ne_zero hp hh)).2
  linear_combination -he / 2

/-- The sharp model exhibits a negative strict-transform curve degree. -/
theorem nonnef_sharp_model (m : ℚ) (p : ℕ) (hm : 0 < m) :
    m * m^p - 2 * m^(p+1) < 0 := by
  rw [pow_succ]
  nlinarith [pow_pos hm p, mul_pos hm (pow_pos hm p)]

/-- Affine Leray terms fit the semismall defect budget. -/
theorem semismall_leray_budget (a j s t n δ : ℕ)
    (ha : a ≤ s) (hj : j ≤ 2*t) (hδ : 2*t+s ≤ n+δ) :
    a+j ≤ n+δ := by omega

/-- The complementary degree is strictly inside the weak-Lefschetz range
when the contraction defect is at most the primitive carry length. -/
theorem semismall_restriction_budget (n p δ : ℕ)
    (hp : 2 ≤ p) (hn : 2*p ≤ n) (hδ : δ ≤ n-2*p) :
    2*p-2 < n-δ-1 := by omega

#print axioms semismall_leray_budget
#print axioms semismall_restriction_budget
#print axioms defect_kernel_le_period_kernel
#print axioms defect_rank_bound
#print axioms sign_loop_forces_zero
#print axioms normal_hessian_degree
#print axioms nonnef_sharp_model

end GSTGlobalSingularDefect

namespace GSTSharpNodalCompletion

/-- The second determinantal rank stratum lies outside the middle and
near-middle ambient dimensions. The geometric transversality input is
separate from this codimension calculation. -/
theorem deeper_rank_stratum_excluded (n p : ℕ)
    (hn : n ≤ 2*p+1) : n < 2*(p+1) := by omega

/-- Three transverse codimension-p centers cannot meet in middle degree. -/
theorem triple_center_excluded (n p : ℕ)
    (hp : 0 < p) (hn : n = 2*p) : n < 3*p := by omega

/-- Primitive periods ignore the ample shift of a purified native
K₀ source. -/
theorem shifted_center_period
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (read : V →ₗ[ℚ] ℚ) (z ample : V) (lam q : ℚ)
    (hample : read ample = 0) (hlam : lam ≠ 0) (hz : read z ≠ 0) :
    read (lam • z + q • ample) ≠ 0 := by
  rw [map_add, map_smul, map_smul, hample, smul_zero, add_zero]
  exact mul_ne_zero hlam hz

/-- Primitive annihilation survives an ample polarization correction
on a blowup if the exceptional product is zero. The actual exceptional
Gysin identity is a geometric input to this algebraic lemma. -/
theorem polarization_correction
    {A B : Type*} [CommRing A] [CommRing B]
    (pull : A →+* B) (α h : A) (E a b : B)
    (hprim : α * h = 0) (hexc : pull α * E = 0) :
    pull α * (a * pull h - b * E) = 0 := by
  have hp : pull α * pull h = 0 := by
    rw [← map_mul, hprim, map_zero]
  calc
    pull α * (a * pull h - b * E) =
        a * (pull α * pull h) - b * (pull α * E) := by ring
    _ = 0 := by rw [hp, hexc, mul_zero, mul_zero, sub_zero]

/-- Primitive orthogonality removes the mixed terms in the self
intersection of a shifted center. -/
theorem shifted_center_self_period
    (lam q z2 h2 : ℚ) (mixed : ℚ) (hm : mixed = 0) :
    lam^2*z2 + 2*lam*q*mixed + q^2*h2 = lam^2*z2 + q^2*h2 := by
  rw [hm]
  ring

#print axioms deeper_rank_stratum_excluded
#print axioms triple_center_excluded
#print axioms shifted_center_period
#print axioms polarization_correction
#print axioms shifted_center_self_period

end GSTSharpNodalCompletion

namespace GSTRelativeThimbleControl

variable {ι V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Composition of the rank-one relative Picard–Lefschetz differences
along a nonempty sequence. The genuine geometric identities are proved
separately; this checks the exact scalar and path normalization. -/
def pathAction (t : ι → V) (φ : ι → V →ₗ[ℚ] ℚ)
    (i : ι) (l : List ι) (x : V) : V :=
  match l with
  | [] => φ i x • t i
  | j :: js => φ i (pathAction t φ j js x) • t i

def pathCoeff (t : ι → V) (φ : ι → V →ₗ[ℚ] ℚ)
    (i : ι) (l : List ι) : ℚ :=
  match l with
  | [] => 1
  | j :: js => φ i (t j) * pathCoeff t φ j js

def pathEnd (i : ι) (l : List ι) : ι :=
  match l with
  | [] => i
  | j :: js => pathEnd j js

def pathNonzero (t : ι → V) (φ : ι → V →ₗ[ℚ] ℚ)
    (i : ι) (l : List ι) : Prop :=
  match l with
  | [] => True
  | j :: js => φ i (t j) ≠ 0 ∧ pathNonzero t φ j js

theorem pathAction_formula (t : ι → V) (φ : ι → V →ₗ[ℚ] ℚ)
    (i : ι) (l : List ι) (x : V) :
    pathAction t φ i l x = (pathCoeff t φ i l * φ (pathEnd i l) x) • t i := by
  induction l generalizing i with
  | nil => simp [pathAction, pathCoeff, pathEnd]
  | cons j js ih =>
    rw [pathAction, pathCoeff, pathEnd, ih j, map_smul, smul_eq_mul]
    congr 1 <;> ring

theorem pathCoeff_ne_zero (t : ι → V) (φ : ι → V →ₗ[ℚ] ℚ)
    (i : ι) (l : List ι) (h : pathNonzero t φ i l) :
    pathCoeff t φ i l ≠ 0 := by
  induction l generalizing i with
  | nil => simp [pathCoeff]
  | cons j js ih =>
    change φ i (t j) ≠ 0 ∧ pathNonzero t φ j js at h
    rw [pathCoeff]
    exact mul_ne_zero h.1 (ih j h.2)

/-- Every nonzero-edge path gives an exact rank-one endpoint action,
not merely a nonzero signal or an arbitrary finite rank experiment. -/
theorem normalized_pathAction (t : ι → V) (φ : ι → V →ₗ[ℚ] ℚ)
    (i : ι) (l : List ι) (x : V) (h : pathNonzero t φ i l) :
    (pathCoeff t φ i l)⁻¹ • pathAction t φ i l x = φ (pathEnd i l) x • t i := by
  rw [pathAction_formula, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ (pathCoeff_ne_zero t φ i l h), one_mul]

/-- The exact exceptional cancellation for a spread along linear
projection. Only the ring identity is formalized here; the vanishing
of the exceptional product is derived geometrically in the note. -/
theorem primitive_spread_power {R : Type*} [CommRing R]
    (z a b : R) (hz : z * b = 0) (r : ℕ) :
    z * (a + b)^r = z * a^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      z * (a + b)^(r+1) = (z * (a + b)^r) * (a + b) := by rw [pow_succ]; ring
      _ = (z * a^r) * (a + b) := by rw [ih]
      _ = z * (a^r * a) + (z * b) * a^r := by ring
      _ = z * a^(r+1) := by rw [hz, zero_mul, add_zero, pow_succ]

#print axioms pathAction_formula
#print axioms pathCoeff_ne_zero
#print axioms normalized_pathAction
#print axioms primitive_spread_power

end GSTRelativeThimbleControl


namespace GSTStableBaseLocus

/-- A restriction readout factoring through the jet quotient cannot
exceed its actual finite-dimensional capacity. Geometry is separate. -/
theorem packet_capacity
    {V J W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup J] [Module ℚ J] [FiniteDimensional ℚ J]
    [AddCommGroup W] [Module ℚ W]
    (jet : V →ₗ[ℚ] J) (res : V →ₗ[ℚ] W) (lower q s : ℕ)
    (h : LinearMap.ker jet ≤ LinearMap.ker res)
    (hmin : lower ≤ Module.finrank ℚ (LinearMap.range res))
    (hcap : Module.finrank ℚ J ≤ q * s) :
    lower ≤ q * s :=
  hmin.trans ((GSTGlobalSingularDefect.defect_rank_bound jet res h).trans hcap)

/-- A strict incidence density gap forbids an effective restriction
for every positive tensor power. -/
theorem all_power_density_contradiction (k budget nodes mult : ℚ)
    (hk : 0 < k) (hgap : budget < 2 * nodes)
    (hbound : 2 * k * nodes ≤ mult)
    (heff : 0 ≤ k * budget - mult) : False := by
  have h := mul_lt_mul_of_pos_left hgap hk
  nlinarith only [h, hbound, heff]

/-- Exact plane-in-fourfold calibration for the nodal density gap. -/
theorem codim_two_density_gap (a b : ℚ) (ha : 0 ≤ a) (hb : 1 ≤ b) :
    0 < 2*(a^2+a*b+b^2)-(a+1)*(a+b) := by
  have h₁ : 0 ≤ a*(a+b-1) := mul_nonneg ha (by linarith)
  have h₂ : 0 < b*(2*b-1) := mul_pos (by linarith) (by linarith)
  nlinarith only [h₁, h₂]

#print axioms packet_capacity
#print axioms all_power_density_contradiction
#print axioms codim_two_density_gap

end GSTStableBaseLocus


namespace GSTSmoothDegeneracySource

/-- Exact finite source extraction: a nonzero readout of a rational
combination forces a nonzero readout on an actual contributing source. -/
theorem finite_readout_nonzero {V ι : Type*}
    [AddCommGroup V] [Module ℚ V]
    (read : V →ₗ[ℚ] ℚ) (s : Finset ι) (w : ι → ℚ) (z : ι → V)
    (h : read (∑ i ∈ s, w i • z i) ≠ 0) :
    ∃ i ∈ s, read (z i) ≠ 0 := by
  classical
  by_cases hx : ∃ i ∈ s, read (z i) ≠ 0
  · exact hx
  · exfalso
    apply h
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hz : read (z i) = 0 := by
      by_contra hn
      exact hx ⟨i, hi, hn⟩
    rw [map_smul, hz, smul_zero]

/-- Twists differing by an ample-factor term preserve primitive pairing. -/
theorem primitive_twist_mod_ample {R : Type*} [CommRing R]
    (alpha h u v : R) (hprim : alpha * h = 0) :
    alpha * (u + h*v) = alpha*u := by
  rw [mul_add, ← mul_assoc, hprim, zero_mul, add_zero]

/-- Second degeneracy stratum cannot occur in dimension <= 2p+1
when transverse to the rank stratification. This is arithmetic only. -/
theorem next_rank_stratum_excluded (n p : ℕ) (hn : n ≤ 2*p+1) :
    n < 2*(p+1) := by omega

/-- Exact degree-two virtual Chern extrapolation at -1. -/
theorem virtual_second_chern (a b c d : ℚ) :
    3*b - 3*(b+a*c+d) + (b+2*a*c+2*d+c^2) =
      b-a*c-d+c^2 := by ring

#print axioms finite_readout_nonzero
#print axioms primitive_twist_mod_ample
#print axioms next_rank_stratum_excluded
#print axioms virtual_second_chern

end GSTSmoothDegeneracySource


namespace GSTSignedLocalWord

/-- Every relation coefficient can be replayed by a signed weight
if the common test vector has nonzero evaluation at every node.
Clearing the rational denominators yields actual integer loop powers
in the separate geometric proof. -/
theorem signed_relation_replay {ι E : Type*}
    [AddCommGroup E] [Module ℚ E]
    (s : Finset ι) (t : ι → E) (c ev : ι → ℚ)
    (hne : ∀ i ∈ s, ev i ≠ 0) :
    (∑ i ∈ s, ((c i / ev i) * ev i) • t i) =
      ∑ i ∈ s, c i • t i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [div_mul_cancel₀ _ (hne i hi)]

/-- A positive weighted vanishing-cycle matrix has no hidden
null vector with a nonzero positively weighted evaluation. -/
theorem positive_weight_kernel {ι : Type*}
    (s : Finset ι) (k ev : ι → ℚ)
    (hk : ∀ i ∈ s, 0 ≤ k i)
    (h : ∑ i ∈ s, k i * (ev i)^2 = 0) :
    ∀ i ∈ s, 0 < k i → ev i = 0 := by
  classical
  intro i hi hp
  have hnon : ∀ j ∈ s, 0 ≤ k j * (ev j)^2 :=
    fun j hj => mul_nonneg (hk j hj) (sq_nonneg _)
  have hb := Finset.single_le_sum hnon hi
  rw [h] at hb
  by_contra hn
  have hs : 0 < (ev i)^2 := by
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hm := mul_pos_of_neg_of_neg hlt hlt
      simpa only [pow_two] using hm
    · exact pow_pos hgt 2
  exact (not_lt_of_ge hb) (mul_pos hp hs)

#print axioms signed_relation_replay
#print axioms positive_weight_kernel

end GSTSignedLocalWord
