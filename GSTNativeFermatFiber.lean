import GSTNativeFermatJoin

/-! DOT's join on the two charts and the full ordinary coordinate fiber.
Source coordinates use t=s=1. The target is represented up to one
common nonzero scale. -/
noncomputable section
namespace GSTNativeFermatJoin
open Polynomial

variable {ι : Type*}

/-- Transition between the two canceled representatives, including r = 0.
The scalar v acts on every coordinate of the second representative. -/
theorem chart_overlap {K : Type*} [Field K]
    (u v x₁ x₂ phase : K) (y : ι → K) (hu : v*u = 1) :
    (v*x₁,v*x₂,fun i => phase * y i) =
      v • (x₁,x₂,fun i => (phase*u)*y i) := by
  have e : ∀ i, phase * y i = v * ((phase*u)*y i) := by
    intro i
    calc
      _ = (v*u) * (phase * y i) := by rw [hu,one_mul]
      _ = _ := by ring
  exact Prod.ext rfl (Prod.ext rfl (funext e))

abbrev Source (ι : Type*) := ℂ × ℂ × (ι → ℂ)

variable [Fintype ι]

def ordinary (d : ℕ) (phase x₁ x₂ : ℂ) (y : ι → ℂ) (z : Source ι) : Prop :=
  z.1 ^ d + z.2.1 ^ d = 1 ∧ (∑ i, z.2.2 i ^ d) = 1 ∧
    ∃ a : ℂ, a ≠ 0 ∧ z.1 = a*x₁ ∧ z.2.1 = a*x₂ ∧ ∀ i, phase*z.2.2 i = a*y i

/-- No root or preimage list is supplied. The two normalized source
equations and the common target scaling are checked in both directions. -/
theorem ordinary_fiber (d : ℕ) (hd : 0 < d) (phase x₁ x₂ : ℂ) (y : ι → ℂ)
    (hp : phase ^ d = -1)
    (target : x₁ ^ d + x₂ ^ d + (∑ i, y i ^ d) = 0)
    (live : x₁ ^ d + x₂ ^ d ≠ 0) :
    ∃ U : Finset (Source ι), U.card = d ∧ ∀ z, z ∈ U ↔ ordinary d phase x₁ x₂ y z := by
  classical
  let S := x₁ ^ d + x₂ ^ d
  have hs : S ≠ 0 := live
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq S⁻¹ hd
  have hr0 : r ≠ 0 := by
    intro h
    rw [h,zero_pow hd.ne'] at hr
    exact inv_ne_zero hs hr.symm
  have hp0 : phase ≠ 0 := by
    intro h
    rw [h,zero_pow hd.ne'] at hp
    exact (neg_ne_zero.mpr one_ne_zero) hp.symm
  let lift : ℂ → Source ι := fun w =>
    ((r*w)*x₁,(r*w)*x₂,fun i => ((r*w)/phase)*y i)
  have inj : Function.Injective lift := by
    intro v w h
    have h₁ : r*v*x₁ = r*w*x₁ := congrArg Prod.fst h
    have h₂ : r*v*x₂ = r*w*x₂ := congrArg (fun z : Source ι => z.2.1) h
    apply mul_left_cancel₀ hr0
    by_cases h0 : x₁ = 0
    · have hn : x₂ ≠ 0 := by
        intro h'
        exact live (by simp only [h0,h',zero_pow hd.ne',zero_add])
      exact mul_right_cancel₀ hn h₂
    · exact mul_right_cancel₀ h0 h₁
  refine ⟨(nthRootsFinset d (1 : ℂ)).image lift,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inj]
    exact (Complex.isPrimitiveRoot_exp d hd.ne').card_nthRootsFinset
  intro z
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hw1 := (mem_nthRootsFinset hd (1 : ℂ)).mp hw
    have scale : (r*w)^d * S = 1 := by rw [mul_pow,hr,hw1,mul_one,inv_mul_cancel₀ hs]
    have ha : r*w ≠ 0 := by
      intro h
      rw [h,zero_pow hd.ne',zero_mul] at scale
      exact zero_ne_one scale
    refine ⟨?_,?_,r*w,ha,rfl,rfl,?_⟩
    · change ((r*w)*x₁)^d + ((r*w)*x₂)^d = 1
      rw [mul_pow (r*w) x₁,mul_pow (r*w) x₂,← mul_add]
      exact scale
    · change (∑ i, (((r*w)/phase)*y i)^d) = 1
      have hy : (∑ i, y i ^ d) = -S := eq_neg_of_add_eq_zero_right target
      rw [sum_pow_scale,div_pow,hp,hy]
      rw [div_neg, div_one, neg_mul_neg]
      exact scale
    · intro i
      change phase * (((r*w)/phase)*y i) = (r*w)*y i
      rw [← mul_assoc,mul_div_cancel₀ _ hp0]
  · rintro ⟨hx,_,a,_,h₁,h₂,hy⟩
    rw [h₁,h₂,mul_pow a x₁,mul_pow a x₂,← mul_add] at hx
    have ha : a ^ d = S⁻¹ := by
      apply mul_right_cancel₀ hs
      rw [inv_mul_cancel₀ hs]
      exact hx
    have e : r*(a/r) = a := mul_div_cancel₀ _ hr0
    refine ⟨a/r,(mem_nthRootsFinset hd (1 : ℂ)).mpr ?_,?_⟩
    · rw [div_pow,ha,hr,div_self (inv_ne_zero hs)]
    · apply Prod.ext
      · change r*(a/r)*x₁ = z.1
        rw [e,h₁]
      apply Prod.ext
      · change r*(a/r)*x₂ = z.2.1
        rw [e,h₂]
      funext i
      change (r*(a/r)/phase)*y i = z.2.2 i
      apply mul_left_cancel₀ hp0
      rw [e,← mul_assoc,mul_div_cancel₀ _ hp0,hy]

#print axioms chart_overlap
#print axioms ordinary_fiber
end GSTNativeFermatJoin
end
