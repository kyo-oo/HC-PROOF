import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Tactic.Ring

/-! Actual Jacobian generator operations for the native monic graph pulse.
The derivative product rule supplies the rows; local geometry, length, and
original-X cohomological/physical reads are independently required. -/
open scoped BigOperators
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
      change g i ∈ J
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
    change t^w ∈ J
    simpa only [he] using h


theorem scaled_rows_span (g u v : I → R)
    (hv : ∀ i, u i * v i = 1) :
    Ideal.span (Set.range (fun i => u i * g i)) = Ideal.span (Set.range g) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (Ideal.span (Set.range g)).mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let J := Ideal.span (Set.range (fun i => u i * g i))
    have h : v i * (u i * g i) ∈ J :=
      J.mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩)
    have he : v i * (u i * g i) = g i := by
      calc
        _ = (u i * v i) * g i := by ring
        _ = g i := by rw [hv i, one_mul]
    change g i ∈ J
    simpa only [he] using h

theorem jacIdeal_eq_rows (f : R) (g : I → R)
    (hf : f ∈ Ideal.span (Set.range g)) :
    jacIdeal f g = Ideal.span (Set.range g) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    rcases hz with hz|hz
    · have h : z = f := by simpa using hz
      subst z
      exact hf
    · exact Ideal.subset_span hz
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact row_mem f g i

theorem scaled_jacIdeal_eq_rows (f : R) (g u v : I → R)
    (hv : ∀ i, u i * v i = 1)
    (hf : f ∈ Ideal.span (Set.range g)) :
    jacIdeal f (fun i => u i * g i) = Ideal.span (Set.range g) := by
  have hrows := scaled_rows_span g u v hv
  have hf' : f ∈ Ideal.span (Set.range (fun i => u i * g i)) := by rwa [hrows]
  rw [jacIdeal_eq_rows f (fun i => u i * g i) hf', hrows]

/-- The explicit derivative rows of a diagonal polynomial normal potential
generate the exact normal power ideal. Actual coordinate and length
comparisons are separate. -/
theorem diagonal_potential_jacIdeal [Fintype I] (g : I → R) (a : I → ℕ) (v : I → R)
    (ha : ∀ i, 1 ≤ a i) (hv : ∀ i, (a i : R) * v i = 1) :
    jacIdeal (∑ i, (g i)^(a i))
      (fun i => (a i : R) * (g i)^(a i-1)) =
        Ideal.span (Set.range (fun i => (g i)^(a i-1))) := by
  classical
  apply scaled_jacIdeal_eq_rows _ _ (fun i => (a i : R)) v hv
  apply Submodule.sum_mem
  intro i hi
  have hs : g i ^ (a i-1) ∈ Ideal.span (Set.range (fun i => g i ^ (a i-1))) :=
    Ideal.subset_span ⟨i,rfl⟩
  have hai := ha i
  have he : a i = (a i-1)+1 := by omega
  have hh : g i ^ (a i) = g i * g i ^ (a i-1) := by
    conv_lhs => rw [he,pow_succ']
  rw [hh]
  exact (Ideal.span (Set.range (fun i => g i ^ (a i-1)))).mul_mem_left _ hs

/-- Transport the actual generator ideal along a chart ring map. -/
theorem map_jacIdeal {S : Type*} [CommRing S] (φ : R →+* S) (f : R) (g : I → R) :
    Ideal.map φ (jacIdeal f g) = jacIdeal (φ f) (fun i => φ (g i)) := by
  unfold jacIdeal
  rw [Ideal.map_span]
  apply congrArg Ideal.span
  ext z
  simp [eq_comm]

/-- Equality of global ideals can be checked on an actual finite principal-open cover. -/
theorem ideals_eq_on_away_cover {S : Finset R}
    (hS : Ideal.span (S : Set R) = ⊤) (J K : Ideal R)
    (h : ∀ f ∈ S, J.map (algebraMap R (Localization.Away f)) =
                    K.map (algebraMap R (Localization.Away f))) : J = K := by
  calc
    J = ⨅ f ∈ S, (J.map (algebraMap R (Localization.Away f))).under R :=
      IsLocalization.ideal_eq_iInf_under_map_away hS J
    _ = ⨅ f ∈ S, (K.map (algebraMap R (Localization.Away f))).under R := by
      apply iInf_congr
      intro f
      apply iInf_congr
      intro hf
      rw [h f hf]
    _ = K := (IsLocalization.ideal_eq_iInf_under_map_away hS K).symm


/-- Verified unit and product-rule transformations on a genuine principal
cover give equality of full global affine ideals, preserving multiplicity. -/
theorem jacIdeal_eq_on_away_cover {S : Finset R}
    (hS : Ideal.span (S : Set R) = ⊤) (f h : R) (g k : I → R)
    (hlocal : ∀ s ∈ S, ∃ (u v : Localization.Away s)
        (a : I → Localization.Away s),
      u*v=1 ∧ algebraMap R _ h = u * algebraMap R _ f ∧
      ∀ i, algebraMap R _ (k i) = u * algebraMap R _ (g i) + a i * algebraMap R _ f) :
    jacIdeal h k = jacIdeal f g := by
  apply ideals_eq_on_away_cover hS
  intro s hs
  obtain ⟨u,v,a,hu,hval,hrows⟩ := hlocal s hs
  rw [map_jacIdeal, map_jacIdeal, hval]
  have he : (fun i => algebraMap R (Localization.Away s) (k i)) =
      fun i => u * algebraMap R (Localization.Away s) (g i) + a i * algebraMap R (Localization.Away s) f := funext hrows
  rw [he]
  exact unit_jacIdeal _ u v _ a hu

end GSTNativeJacobianPulse
