module

public import GSTPermanentDivisionWave
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Independent target readings and the native cycle output

Use any target basis. Take as observations the handwritten live support
together with any additional addresses. A failure outside the window is
kept distinct from a permanent failure inside it.
-/

public noncomputable section
namespace GSTPermanentDivision

universe u v w a
variable {D : Type u} {H : Type v} {I : Type w} {A : Type a}
  [AddCommGroup H] [Module ℚ H] [AddCommGroup A] [Module ℚ A]

variable (birth : Packet D →ₗ[ℚ] A) (cl : A →ₗ[ℚ] H)
  (b : Module.Basis I ℚ H) (S : Finset I) (x : H)

/-- A full equality, a detectable leak outside S, or a failed channel
inside S that persists for *every* alternative native packet agreeing
on T. The leak is in the actual cycle read when S covers the target. -/
def Outcome (T : Finset I) (z : A) : Prop :=
  cl z = x ∨
  ((∀ i ∈ S, b.coord i (cl z) = b.coord i x) ∧
    ∃ j, j ∉ S ∧ b.coord j (cl z) ≠ 0) ∨
  ∃ i ∈ S, b.coord i (cl z) ≠ b.coord i x ∧
    ∀ a : Packet D, (∀ j ∈ T, b.coord j (cl (birth a)) = b.coord j x) →
      b.coord i (cl (birth a)) = b.coord i (cl z)

theorem source_wave (cover : (b.repr x).support ⊆ S) :
    ∃ (T : Finset I) (U : Finset D) (L B : H →ₗ[ℚ] Packet D),
      Landing (cl.comp birth) b.coord S x T U L ∧
      Wired (cl.comp birth) b.coord S x T.card L B ∧
      (L x).support.card ≤ S.card ∧
      (∃ m : ℕ, 0 < m ∧ ∃ z : D →₀ ℤ, ∀ d, (z d : ℚ) = (m : ℚ) * L x d) ∧
      cl (birth (jet (cl.comp birth) B x T.card)) = cl (birth (L x)) ∧
      (∀ k : ℕ, (defect (cl.comp birth) B)^[T.card+k] x = x - cl (birth (L x))) ∧
      Outcome birth cl b S x T (birth (L x)) := by
  classical
  obtain ⟨T,U,L,h⟩ := navigate (cl.comp birth) b.coord S x
  obtain ⟨B,w⟩ := h.trace.wire
  refine ⟨T,U,L,B,h,w,h.cost x,integral_packet _,w.jet_lands x,?_,?_⟩
  · intro k
    rw [w.stable, defect_apply, LinearMap.comp_apply]
  · by_cases exactRead : cl (birth (L x)) = x
    · exact Or.inl exactRead
    right
    by_cases miss : ∃ i ∈ S, b.coord i (cl (birth (L x))) ≠ b.coord i x
    · obtain ⟨i,hi,hm⟩ := miss
      exact Or.inr ⟨i,hi,hm,h.rigid hi⟩
    left
    have agree : ∀ i ∈ S, b.coord i (cl (birth (L x))) = b.coord i x :=
      fun i hi => Classical.byContradiction fun e => miss ⟨i,hi,e⟩
    refine ⟨agree, ?_⟩
    by_contra leak
    apply exactRead
    apply sub_eq_zero.mp
    apply b.forall_coord_eq_zero_iff.mp
    intro j
    rw [map_sub, sub_eq_zero]
    by_cases hj : j ∈ S
    · exact agree j hj
    · have hz : b.coord j x = 0 := by
        rw [Module.Basis.coord_apply]
        exact Classical.byContradiction fun hn => hj (cover (Finsupp.mem_support_iff.mpr hn))
      rw [hz]
      exact Classical.byContradiction fun hn => leak ⟨j,hj,hn⟩

theorem all_channels [Fintype I] :
    ∃ (T : Finset I) (U : Finset D) (L B : H →ₗ[ℚ] Packet D),
      Landing (cl.comp birth) b.coord Finset.univ x T U L ∧
      Wired (cl.comp birth) b.coord Finset.univ x T.card L B ∧
      (∀ k : ℕ, (defect (cl.comp birth) B)^[T.card+k] x = 0 ↔
          cl (birth (L x)) = x) ∧
      (cl (birth (L x)) = x ↔ ∃ a : Packet D, cl (birth a) = x) := by
  obtain ⟨T,U,L,h⟩ := navigate (cl.comp birth) b.coord Finset.univ x
  obtain ⟨B,w⟩ := h.trace.wire
  refine ⟨T,U,L,B,h,w,?_,(h.full ?_).1⟩
  · intro k
    rw [w.stable, defect_apply, LinearMap.comp_apply, sub_eq_zero, eq_comm]
  · exact fun y hy => b.forall_coord_eq_zero_iff.mp (fun i => hy i (Finset.mem_univ i))

/-- A single frozen wave works on all sources and all targets. The
same n ticks kill every native read. Every other target has a nonzero
fixed remainder, and the active window needs no enlargement. -/
theorem simultaneous [Fintype I] :
    ∃ (T : Finset I) (U : Finset D) (L B : H →ₗ[ℚ] Packet D),
      Landing (cl.comp birth) b.coord Finset.univ x T U L ∧
      Wired (cl.comp birth) b.coord Finset.univ x T.card L B ∧
      (∀ a : Packet D, (defect (cl.comp birth) B)^[T.card] (cl (birth a)) = 0) ∧
      (∀ y : H, ∀ k : ℕ,
         (defect (cl.comp birth) B)^[T.card+k] y = 0 ↔
           ∃ a : Packet D, cl (birth a) = y) ∧
      (∀ y : H, ∀ a : Packet D, cl (birth a) = y →
         cl (birth (L y)) = y ∧ (L y).support ⊆ U) ∧
      (∀ i : I, i ∉ T → ∀ a : Packet D, cl (birth a) ≠ b i) := by
  classical
  obtain ⟨T,U,L,h⟩ := navigate (cl.comp birth) b.coord Finset.univ x
  obtain ⟨B,w⟩ := h.trace.wire
  have kill (a : Packet D) : defect (cl.comp birth) L (cl (birth a)) = 0 :=
    b.forall_coord_eq_zero_iff.mp (fun i => h.invariant (Finset.mem_univ i) a)
  have replay (a : Packet D) : cl (birth (L (cl (birth a)))) = cl (birth a) := by
    have e := kill a
    rw [defect_apply, LinearMap.comp_apply, sub_eq_zero] at e
    exact e.symm
  refine ⟨T,U,L,B,h,w,?_,?_,?_,?_⟩
  · intro a
    rw [w.wave.2, kill]
  · intro y k
    rw [w.stable]
    constructor
    · intro e
      rw [defect_apply, LinearMap.comp_apply, sub_eq_zero] at e
      exact ⟨L y, e.symm⟩
    · rintro ⟨a,rfl⟩
      exact kill a
  · rintro _ a rfl
    refine ⟨replay a, ?_⟩
    intro d hd
    exact Classical.byContradiction fun hn =>
      Finsupp.mem_support_iff.mp hd (h.localize _ d hn)
  · intro i hi a ha
    have hl : L (b i) = 0 := by
      apply h.silent
      intro j hj
      have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
      simp [Module.Basis.coord_apply, Ne.symm hne]
    have he := replay a
    rw [ha, hl, map_zero, map_zero] at he
    have hz := congrArg (fun y => b.repr y i) he
    simp at hz

/-- Every unused basis vector is already fixed by a *single* tick.
Thus no later increase of the wave budget can erase one. -/
theorem termination_or_fixed [Fintype I] :
    ∃ (T : Finset I) (U : Finset D) (L B : H →ₗ[ℚ] Packet D),
      Landing (cl.comp birth) b.coord Finset.univ x T U L ∧
      Wired (cl.comp birth) b.coord Finset.univ x T.card L B ∧
      ((T = Finset.univ ∧ ∀ y, cl (birth (L y)) = y) ∨
        ∃ i : I, i ∉ T ∧ (∀ a : Packet D, cl (birth a) ≠ b i) ∧
          (∀ n : ℕ, (defect (cl.comp birth) B)^[n] (b i) = b i)) := by
  classical
  obtain ⟨T,U,L,B,h,w,_,_,_,miss⟩ := simultaneous birth cl b x
  refine ⟨T,U,L,B,h,w,?_⟩
  by_cases full : T = Finset.univ
  · left
    refine ⟨full, ?_⟩
    intro y
    have he : defect (cl.comp birth) L y = 0 :=
      b.forall_coord_eq_zero_iff.mp (fun i => h.pin y i (by rw [full]; exact Finset.mem_univ _))
    rw [defect_apply, LinearMap.comp_apply, sub_eq_zero] at he
    exact he.symm
  right
  have unused : ∃ i, i ∉ T := by
    by_contra empty
    exact full (Finset.eq_univ_of_forall fun i => Classical.byContradiction fun hi =>
      empty ⟨i,hi⟩)
  obtain ⟨i,hi⟩ := unused
  refine ⟨i,hi,miss i hi,?_⟩
  have hl : L (b i) = 0 := by
    apply h.silent
    intro j hj
    have hne : j ≠ i := fun e => hi (e ▸ hj)
    simp [Module.Basis.coord_apply, hne]
  have hb := w.wave.1 (b i)
  rw [defect_apply, hl, map_zero, sub_zero] at hb
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, defect_apply, hb, map_zero, sub_zero]

#print axioms termination_or_fixed
#print axioms simultaneous
#print axioms source_wave
#print axioms all_channels
end GSTPermanentDivision
