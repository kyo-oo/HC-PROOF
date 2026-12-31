import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic

/-! Sign-free finite horizontal correction for actual relative Čech chains.
The horizontal/vertical exactness receipts must be proved geometrically;
this theorem does not assume any prescribed Hodge direction or class. -/
noncomputable section
namespace GSTNativeCechStaircase
variable (C : ℕ→ℕ→Type*) [∀ r k,AddCommGroup (C r k)] [∀ r k,Module ℚ (C r k)]
variable (h : ∀ r k,C (r+1) k →ₗ[ℚ] C r k)
variable (d : ∀ r k,C r (k+1) →ₗ[ℚ] C r k)
variable (hh : ∀ r k (x:C (r+2) k), h r k (h (r+1) k x)=0)
variable (dd : ∀ r k (x:C r (k+2)), d r k (d r (k+1) x)=0)
variable (hd : ∀ r k (x:C (r+1) (k+1)), h r k (d (r+1) k x)=d r k (h r (k+1) x))
variable (hex : ∀ r k (x:C (r+1) k),h r k x=0→∃ a:C (r+2) k,h (r+1) k a=x)
variable (M : ℕ) (v0 : ∀ r, Function.Surjective (d r 0))
variable (vex : ∀ r k, k+1<M→∀ x:C r (k+1),d r k x=0→∃ a:C r (k+2),d r (k+1) a=x)

include hh dd hd hex v0 vex in
/-- If the horizontal image of a chain is vertically closed, correct
it inside its horizontal kernel to a genuinely vertically closed lift.
Only vertical exactness in lower degree is used. -/
theorem adjust_closed : ∀ k<M,∀ r (x:C (r+1) (k+1)),h r k (d (r+1) k x)=0 →
    ∃ y:C (r+2) (k+1), d (r+1) k (x-h (r+1) (k+1) y)=0 := by
  intro k
  induction k with
  | zero =>
    intro hk r x hx
    obtain ⟨a,ha⟩ := hex r 0 _ hx
    obtain ⟨y,hy⟩ := v0 (r+2) a
    refine ⟨y,?_⟩
    rw [map_sub,←hd (r+1) 0 y,hy,ha,sub_self]
  | succ k ih =>
    intro hk r x hx
    obtain ⟨a,ha⟩ := hex r (k+1) _ hx
    have ha0 : h (r+1) k (d (r+2) k a)=0 := by
      rw [hd (r+1) k a,ha,dd]
    obtain ⟨u,hu⟩ := ih (by omega) (r+1) a ha0
    let a' := a-h (r+2) (k+1) u
    have hha : h (r+1) (k+1) a' = d (r+1) (k+1) x := by
      change h (r+1) (k+1) (a-h (r+2) (k+1) u)=_
      rw [map_sub,ha,hh,sub_zero]
    obtain ⟨y,hy⟩ := vex (r+2) k hk a' hu
    refine ⟨y,?_⟩
    rw [map_sub,←hd (r+1) (k+1) y,hy,hha,sub_self]

variable (A : ℕ→Type*) [∀ k,AddCommGroup (A k)] [∀ k,Module ℚ (A k)]
variable (aug : ∀ k,C 0 k→ₗ[ℚ] A k) (dA : ∀ k,A (k+1)→ₗ[ℚ] A k)
variable (haSurj : ∀ k,Function.Surjective (aug k))
variable (haComm : ∀ k (x:C 0 (k+1)),aug k (d 0 k x)=dA k (aug (k+1) x))
variable (haExact : ∀ k (x:C 0 k),aug k x=0→∃ z:C 1 k,h 0 k z=x)
variable (haZero : ∀ k (x:C 1 k),aug k (h 0 k x)=0)

include hh dd hd hex v0 vex haSurj haComm haExact haZero in
/-- A true augmented cycle lifts to a closed local chain at degree ≤ M;
local relative homology below M is sufficient. In critical degree the
closed lift decomposes using genuine disk generators, separately. -/
theorem lift_closed (k : ℕ) (hk:k<M) (z:A (k+1)) (hz:dA k z=0) :
    ∃ x:C 0 (k+1),aug (k+1) x=z ∧ d 0 k x=0 := by
  obtain ⟨x,hx⟩ := haSurj (k+1) z
  have hx0 : aug k (d 0 k x)=0 := by rw [haComm,hx,hz]
  obtain ⟨a,ha⟩ := haExact k _ hx0
  cases k with
  | zero =>
    obtain ⟨y,hy⟩ := v0 1 a
    refine ⟨x-h 0 1 y,?_,?_⟩
    · rw [map_sub,hx,haZero,sub_zero]
    · rw [map_sub,←hd 0 0 y,hy,ha,sub_self]
  | succ j =>
    have ha0 : h 0 j (d 1 j a)=0 := by rw [hd 0 j a,ha,dd]
    obtain ⟨u,hu⟩ := adjust_closed C h d hh dd hd hex M v0 vex j (by omega) 0 a ha0
    let a' := a-h 1 (j+1) u
    have hha : h 0 (j+1) a'=d 0 (j+1) x := by
      change h 0 (j+1) (a-h 1 (j+1) u)=_
      rw [map_sub,ha,hh,sub_zero]
    obtain ⟨y,hy⟩ := vex 1 j hk a' hu
    refine ⟨x-h 0 (j+2) y,?_,?_⟩
    · rw [map_sub,hx,haZero,sub_zero]
    · rw [map_sub,←hd 0 (j+1) y,hy,hha,sub_self]

include C h d hh dd hd hex v0 vex aug haSurj haComm haExact haZero in
/-- Below the cutoff the original augmented cycle actually bounds. -/
theorem augmented_relative_exact (k : ℕ) (hk:k+1<M) (z:A (k+1)) (hz:dA k z=0) :
    ∃ y:A (k+2),dA (k+1) y=z := by
  obtain ⟨x,hx,hx0⟩ := lift_closed C h d hh dd hd hex M v0 vex A aug dA haSurj haComm haExact haZero k (by omega) z hz
  obtain ⟨y,hy⟩ := vex 0 k hk x hx0
  refine ⟨aug (k+2) y,?_⟩
  rw [←haComm,hy,hx]

include hh dd hd hex v0 vex haSurj haComm haExact in
/-- All actual relations between closed local lifts in the critical
relative degree come from genuine local boundaries and closed overlap
chains. No exactness at or above critical degree is assumed. -/
theorem critical_relations (k : ℕ) (hk : k<M) (c : C 0 (k+1)) (hc : d 0 k c=0)
    (b : A (k+2)) (hb : aug (k+1) c=dA (k+1) b) :
    ∃ B : C 0 (k+2), ∃ a : C 1 (k+1), d 1 k a=0 ∧ c=d 0 (k+1) B+h 0 (k+1) a := by
  obtain ⟨B,hB⟩ := haSurj (k+2) b
  have h0 : aug (k+1) (c-d 0 (k+1) B)=0 := by
    rw [map_sub,hb,haComm,hB,sub_self]
  obtain ⟨a,ha⟩ := haExact (k+1) _ h0
  have haz : h 0 k (d 1 k a)=0 := by
    rw [hd 0 k a,ha,map_sub,hc,dd,sub_zero]
  obtain ⟨y,hy⟩ := adjust_closed C h d hh dd hd hex M v0 vex k hk 0 a haz
  let a' := a-h 1 (k+1) y
  refine ⟨B,a',hy,?_⟩
  have hea : h 0 (k+1) a'=c-d 0 (k+1) B := by
    change h 0 (k+1) (a-h 1 (k+1) y)=_
    rw [map_sub,ha,hh,sub_zero]
  rw [hea]
  abel
#print axioms critical_relations
#print axioms adjust_closed
#print axioms lift_closed
#print axioms augmented_relative_exact
end GSTNativeCechStaircase
