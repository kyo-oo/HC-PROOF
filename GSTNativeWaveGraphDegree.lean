import GSTNativeWaveIIExteriorBirth
import GSTNativeMixedSurviveRectangle
import Mathlib.Tactic

/-! Actual graph degree and physical boundaries must be independently
authenticated on original-X chains. -/
namespace GSTNativeWaveGraphDegree
abbrev Grade := ℤ × ℤ
def graphGrade (d : ℤ) : Grade := (1,d)
def primitiveUnit (d : ℤ) : Grade := (-d,d)
def primitiveContrast (a b : Grade) : Grade :=
  (a.1-b.1-(a.2-b.2), a.2-b.2-(a.1-b.1))
theorem graph_primitive (a b : ℤ) :
    primitiveContrast (graphGrade a) (graphGrade b) = primitiveUnit (a-b) := by
  simp [primitiveContrast, graphGrade, primitiveUnit]
theorem primitive_ample_zero (d : ℤ) :
    (primitiveUnit d).1 + (primitiveUnit d).2 = 0 := by simp [primitiveUnit]
def sameSurfacePairing (a b : Grade) : ℤ := a.1*b.2 + a.2*b.1
theorem primitive_square (d : ℤ) :
    sameSurfacePairing (primitiveUnit d) (primitiveUnit d) = -2*d^2 := by
  unfold sameSurfacePairing primitiveUnit
  ring
open GSTNativeWaveIIExteriorBirth in
def centeredExteriorGrade (j t i : ℕ) : Grade :=
  let a := graphGrade (W (3^(2*j)*11) t i)
  let b := graphGrade (W (3^(2*j)*2) t i)
  let c := graphGrade (W (3^(2*j)*9) t i)
  let u := graphGrade (W (3^(2*j)*19) t i)
  let v := graphGrade (W (3^(2*j)*1) t i)
  let w := graphGrade (W (3^(2*j)*18) t i)
  let e := graphGrade 0
  (4*(a.1-b.1-c.1)+3*(u.1-v.1-w.1)+7*e.1,
   4*(a.2-b.2-c.2)+3*(u.2-v.2-w.2)+7*e.2)
theorem centeredExterior_exact (j t i : ℕ) :
    centeredExteriorGrade j t i = (0,GSTNativeWaveIIExteriorBirth.exteriorShift j t i) := by
  norm_num [centeredExteriorGrade, graphGrade, GSTNativeWaveIIExteriorBirth.exteriorShift]
theorem translated_primitive_birth (j t i : ℕ) (ht : t ≤ 2) :
    primitiveContrast (centeredExteriorGrade j t i) (0,0) =
      if t=2 ∧ i=j+2 then primitiveUnit 4 else primitiveUnit 0 := by
  rw [centeredExterior_exact, GSTNativeWaveIIExteriorBirth.translated_exterior_all j t i ht]
  by_cases h : t=2 ∧ i=j+2 <;> simp [h, primitiveContrast, primitiveUnit]
open GSTNativeMixedSurviveRectangle GSTNativeSurviveBoundaryCollision in
def sourcePayload (bs : List Bool) : ℤ :=
  mixed (energy bs) (6*bs.length) - boundary (energy bs) (6*bs.length)
theorem sourcePayload_exact (bs : List Bool) :
    sourcePayload bs = 4032*Int.ofNat (GSTNativeSurviveBoundaryCollision.code bs) := by
  unfold sourcePayload
  rw [GSTNativeMixedSurviveRectangle.actual_source, GSTNativeSurviveBoundaryCollision.all_sources]
  ring
theorem survive_primitive_exact (bs cs : List Bool) :
    primitiveContrast (graphGrade (sourcePayload bs)) (graphGrade (sourcePayload cs)) =
      primitiveUnit (4032*(Int.ofNat (GSTNativeSurviveBoundaryCollision.code bs) -
        Int.ofNat (GSTNativeSurviveBoundaryCollision.code cs))) := by
  simp only [graph_primitive, sourcePayload_exact]
  congr 1
  ring
open GSTNativeMixedSurviveRectangle GSTNativeSurviveBoundaryCollision in
theorem survive_equal_trace_distinct_grade (bs cs : List Bool)
    (hl : bs.length=cs.length) (hne : bs≠cs) :
    boundary (energy bs) (6*bs.length) = boundary (energy cs) (6*cs.length) ∧
    primitiveContrast (graphGrade (sourcePayload bs)) (graphGrade (sourcePayload cs)) ≠ (0,0) := by
  have hb := equal_boundaries bs cs hl
  refine ⟨hb, ?_⟩
  intro h
  rw [graph_primitive] at h
  have hy := congrArg Prod.snd h
  change sourcePayload bs - sourcePayload cs = 0 at hy
  unfold sourcePayload at hy
  apply mixed_sources_distinct bs cs hl hne
  omega
theorem physical_read_conserved {C W : Type*} [AddCommGroup C] [AddCommGroup W]
    (d : W →+ C) (read : C →+ Grade) (annihilate : ∀ w, read (d w) = 0)
    (w : W) (start finish : C) (h : d w = start-finish) :
    read start = read finish := by
  have h' := congrArg read h
  rw [annihilate, map_sub] at h'
  exact sub_eq_zero.mp h'.symm
/-- Arithmetic exterior birth cannot itself be identified with a literal
closed geometric time-film preserving independent periods. -/
theorem no_closed_time_birth {C W : Type*} [AddCommGroup C] [AddCommGroup W]
    (d : W →+ C) (read : C →+ Grade) (annihilate : ∀ w, read (d w) = 0)
    (w : W) (before after : C) (j : ℕ)
    (hb : read before = primitiveContrast (centeredExteriorGrade j 1 (j+2)) (0,0))
    (ha : read after = primitiveContrast (centeredExteriorGrade j 2 (j+2)) (0,0))
    (h : d w = after-before) : False := by
  have hcon := physical_read_conserved d read annihilate w after before h
  rw [ha,hb,translated_primitive_birth j 2 (j+2) (by decide),
    translated_primitive_birth j 1 (j+2) (by decide)] at hcon
  norm_num [primitiveUnit] at hcon
end GSTNativeWaveGraphDegree
