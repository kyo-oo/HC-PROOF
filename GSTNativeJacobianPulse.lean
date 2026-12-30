import Mathlib

/-! Actual Jacobian generator operations for the native monic graph pulse.
The derivative product rule supplies the rows; local geometry, length, and
original-X cohomological/physical reads are independently required. -/
namespace GSTNativeJacobianPulse
variable {R I : Type*} [CommRing R]

def jacIdeal (f : R) (g : I → R) : Ideal R :=
  Ideal.span ({f} ∪ Set.range g)

theorem value_mem (f : R) (g : I → R) : f ∈ jacIdeal f g := by
  exact Ideal.subset_span (Or.inl (Set.mem_singleton_iff.mpr rfl))

theorem row_mem (f : R) (g : I → R) (i : I) : g i ∈ jacIdeal f g := by
  exact Ideal.subset_span (Or.inr ⟨i,rfl⟩)

theorem unit_jacIdeal (f u v : R) (g a : I → R) (hv : u*v=1) :
    jacIdeal (u*f) (fun i => u*g i+a i*f) = jacIdeal f g := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    rcases hz with hz | hz
    · have h : z=u*f := by simpa using hz
      subst z
      exact (jacIdeal f g).mul_mem_left u (value_mem f g)
    · rcases hz with ⟨i,rfl⟩
      exact (jacIdeal f g).add_mem
        ((jacIdeal f g).mul_mem_left u (row_mem f g i))
        ((jacIdeal f g).mul_mem_left (a i) (value_mem f g))
  · let J := jacIdeal (u*f) (fun i => u*g i+a i*f)
    have hf : f ∈ J := by
      have h := J.mul_mem_left v (value_mem (u*f) (fun i => u*g i+a i*f))
      have he : v*(u*f)=f := by
        calc
          v*(u*f)=(u*v)*f := by ring
          _=f := by rw [hv,one_mul]
      simpa only [he] using h
    apply Ideal.span_le.mpr
    intro z hz
    rcases hz with hz | hz
    · have h : z=f := by simpa using hz
      subst z
      exact hf
    · rcases hz with ⟨i,rfl⟩
      have hd := J.sub_mem (row_mem (u*f) (fun j => u*g j+a j*f) i)
        (J.mul_mem_left (a i) hf)
      have h := J.mul_mem_left v hd
      have he : v*((u*g i+a i*f)-a i*f)=g i := by
        calc
          _=(u*v)*g i := by ring
          _=g i := by rw [hv,one_mul]
      simpa only [he] using h

theorem axis_power_ideal (t u v : R) (w : ℕ) (hv : u*v=1) :
    jacIdeal (t^(w+1)) (fun _ : Unit => u*t^w) = Ideal.span ({t^w} : Set R) := by
  let J := jacIdeal (t^(w+1)) (fun _ : Unit => u*t^w)
  let L := Ideal.span ({t^w} : Set R)
  have ht : t^w ∈ L := Ideal.subset_span (Set.mem_singleton_iff.mpr rfl)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    rcases hz with hz | hz
    · have h : z=t^(w+1) := by simpa using hz
      subst z
      rw [pow_succ, mul_comm (t^w) t]
      exact L.mul_mem_left t ht
    · rcases hz with ⟨i,rfl⟩
      exact L.mul_mem_left u ht
  · apply Ideal.span_le.mpr
    intro z hz
    have hz' : z=t^w := by simpa using hz
    subst z
    have h := J.mul_mem_left v (row_mem (t^(w+1)) (fun _ : Unit => u*t^w) ())
    have he : v*(u*t^w)=t^w := by
      calc
        v*(u*t^w)=(u*v)*t^w := by ring
        _=t^w := by rw [hv,one_mul]
    simpa only [he] using h

end GSTNativeJacobianPulse
