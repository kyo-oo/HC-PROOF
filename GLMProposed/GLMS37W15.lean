/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W15)
B.15 — The TRANSPORT LAW for exceptional classes to native codimension cycles (abstract content of DOT
`gst-auto-runs/2027-01-01-0953-ist.md` §1: "V = π_*M^p is actual weighted p-cycle").  `E` cohomology on `B`,
`F` on `X`, `C` native codim-p cycles on `X`; `π : E →ₗ[ℚ] F` pushforward, `cl : C →ₗ[ℚ] F` cycle-class map,
`q : F →ₗ[ℚ] ℚ` detector.  Nothing here constructs `π`, `cl`, `πC` or a blow-up (W09).
Owner spine law, quoted: `pushforward_naturality : ∀ p : Nat, ∀ f : V.X ⟶ V.X, GeometricPushforwardNaturality V H p f`
(`GSTClassicalHodgeGeometricCycleClassSpine.lean:69`), whose field `naturality` (`…PrimitivePushforwardNaturality.lean:55`)
is `H.cycleClass p (smoothProjectiveNativePushforward V f p Z) = cohomologyPushforward (H.cycleClass p Z)`, i.e.
`cl ∘ πC = π ∘ clB` for ENDOMORPHISMS `f : V.X ⟶ V.X` only.  A blow-up `π : B → V.X` is not one; its cross-scheme
pushforward is the supplied field `SchemeBlowupGysin.native` (`GSTUniversalChowRetractToTarget.lean:453`).
-/
import Mathlib

namespace GLMS37W15

variable {E F C : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
  [AddCommGroup C] [Module ℚ C]

/-- (a) The reading of a transported class is the reading of the pushed family. -/
theorem reading_transport (π : E →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (v : E) :
    q (π v) = (q.comp π) v := rfl

/-- (a) The pushed family `{π v | v ∈ S}` spans no more than the image of the span. -/
theorem transport_linear (π : E →ₗ[ℚ] F) (S : Set E) :
    Submodule.span ℚ ((⇑π) '' S) ≤ Submodule.map π (Submodule.span ℚ S) := by
  refine' Submodule.span_le.2 ?_
  rintro x ⟨v, hv, rfl⟩
  exact Submodule.mem_map_of_mem (Submodule.subset_span hv)

/-- (b) `π v = c • cl Z` ⇒ the transported reading is `c` times that of `Z`
(DOT's norm identity is the case `c = ±1`). -/
theorem transport_of_existing (π : E →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] F)
    (v : E) (c : ℚ) (Z : C) (h : π v = c • cl Z) : q (π v) = c * q (cl Z) := by
  simp only [h, map_smul, smul_eq_mul]

/-- (b) Unit weight: the transported class is `q`-visible exactly when the existing cycle is. -/
theorem transport_visible_of_unit_weight (π : E →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] F)
    (v : E) (c : ℚ) (Z : C) (hc : c ≠ 0) (h : π v = c • cl Z) :
    q (π v) ≠ 0 ↔ q (cl Z) ≠ 0 := by
  rw [transport_of_existing π q cl v c Z h]
  constructor
  · intro h0 h1; exact h0 (mul_eq_zero.2 (Or.inr h1))
  · intro h1 h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hc
    · exact h1 h

/-- (b) Weighted form ("weighted p-cycle"): the reading is the weighted sum of readings. -/
theorem transport_of_weighted (π : E →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] F)
    {ι : Type*} (s : Finset ι) (v : E) (c : ι → ℚ) (Z : ι → C)
    (h : π v = ∑ i ∈ s, c i • cl (Z i)) : q (π v) = ∑ i ∈ s, c i * q (cl (Z i)) := by
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

/-- (c) If the pushforward lands in the native image, it adds no range. -/
theorem transport_range_le (π : E →ₗ[ℚ] F) (cl : C →ₗ[ℚ] F)
    (h : ∀ v : E, ∃ (c : ℚ) (Z : C), π v = c • cl Z) :
    LinearMap.range π ≤ LinearMap.range cl := by
  intro x hx; obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
  obtain ⟨c, Z, hZ⟩ := h v
  exact LinearMap.mem_range.mpr ⟨c • Z, by rw [LinearMap.map_smul]; exact hZ.symm⟩

/-- (b) ... hence the pushed family adds nothing to the native image. -/
theorem transport_adds_nothing_to_span (π : E →ₗ[ℚ] F) (cl : C →ₗ[ℚ] F)
    (h : ∀ v : E, ∃ (c : ℚ) (Z : C), π v = c • cl Z) :
    Submodule.span ℚ (Set.range (fun v : E => π v)) ≤ LinearMap.range cl := by
  refine' Submodule.span_le.2 ?_
  rintro x ⟨v, rfl⟩
  exact transport_range_le π cl h (LinearMap.mem_range.mpr ⟨v, rfl⟩)

/-- (c) Genuine iff: the transport is onto the native image exactly when every native class
is transported.  Without the right-hand side the converse of `transport_range_le` fails. -/
theorem transport_surjectivity_iff (π : E →ₗ[ℚ] F) (cl : C →ₗ[ℚ] F) :
    LinearMap.range cl ≤ LinearMap.range π ↔ ∀ Z : C, ∃ v : E, π v = cl Z := by
  constructor
  · intro h Z
    exact LinearMap.mem_range.mp (h (LinearMap.mem_range.mpr ⟨Z, rfl⟩))
  · intro h x hx; obtain ⟨Z, rfl⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr (h Z)

/-- (c) For the acceptance target: a class obtained by transport is read by `q` only if
some existing native cycle already is. -/
theorem transport_visible_to_native (π : E →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] F)
    (h : ∀ v : E, ∃ (c : ℚ) (Z : C), π v = c • cl Z) :
    (∃ v : E, q (π v) ≠ 0) → ∃ Z : C, q (cl Z) ≠ 0 := by
  rintro ⟨v, hv⟩; obtain ⟨c, Z, hZ⟩ := h v
  refine ⟨Z, fun h0 => hv ?_⟩
  rw [transport_of_existing π q cl v c Z hZ, h0, mul_zero]

/-- (c) Detector form of "adds nothing": a detector killing every native class (an atomic
separator, `GSTClassicalHodgeAtomicAnnihilator.lean`) kills every transported class. -/
theorem transport_killed_by_separator (π : E →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] F)
    (h : ∀ v : E, ∃ (c : ℚ) (Z : C), π v = c • cl Z) (hq : ∀ Z : C, q (cl Z) = 0) :
    ∀ v : E, q (π v) = 0 := by
  intro v; obtain ⟨c, Z, hZ⟩ := h v
  rw [transport_of_existing π q cl v c Z hZ, hq Z, mul_zero]

/-- (c) With every native class transported, `q`-visibility of transport and of native cycles
coincide. -/
theorem transport_visible_iff (π : E →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] F)
    (h : ∀ v : E, ∃ (c : ℚ) (Z : C), π v = c • cl Z)
    (hs : LinearMap.range cl ≤ LinearMap.range π) :
    (∃ v : E, q (π v) ≠ 0) ↔ ∃ Z : C, q (cl Z) ≠ 0 := by
  constructor
  · exact transport_visible_to_native π q cl h
  · rintro ⟨Z, hZ⟩
    obtain ⟨v, hv⟩ := (transport_surjectivity_iff π cl).mp hs Z
    exact ⟨v, by rw [hv]; exact hZ⟩

/-- (d) NATURALITY SQUARE (the owner's spine law): with a native pushforward `πC` of cycles
and cycle classes `clB` on the source, `cl (πC Z) = π (clB Z)` for every cycle `Z` on `B`. -/
theorem naturality_square {CB : Type*} [AddCommGroup CB] [Module ℚ CB]
    (π : E →ₗ[ℚ] F) (cl : C →ₗ[ℚ] F) (clB : CB →ₗ[ℚ] E) (πC : CB →ₗ[ℚ] C)
    (hsq : ∀ Z : CB, cl (πC Z) = π (clB Z)) (Z : CB) :
    cl (πC Z) = π (clB Z) := hsq Z

/-- (d) Under the square every transported cycle class is the class of the pushed cycle:
the transport lands in the native image with weight `1`. -/
theorem naturality_lands_in_native_image {CB : Type*} [AddCommGroup CB] [Module ℚ CB]
    (π : E →ₗ[ℚ] F) (cl : C →ₗ[ℚ] F) (clB : CB →ₗ[ℚ] E) (πC : CB →ₗ[ℚ] C)
    (hsq : ∀ Z : CB, cl (πC Z) = π (clB Z)) :
    ∀ Z : CB, ∃ (c : ℚ) (Z' : C), π (clB Z) = c • cl Z' := by
  intro Z; refine ⟨1, πC Z, ?_⟩
  rw [← naturality_square π cl clB πC hsq Z, one_smul]

/-- (d) ... so the transported cycle classes add nothing to the native image. -/
theorem naturality_adds_nothing_to_span {CB : Type*} [AddCommGroup CB] [Module ℚ CB]
    (π : E →ₗ[ℚ] F) (cl : C →ₗ[ℚ] F) (clB : CB →ₗ[ℚ] E) (πC : CB →ₗ[ℚ] C)
    (hsq : ∀ Z : CB, cl (πC Z) = π (clB Z)) :
    Submodule.span ℚ (Set.range (fun Z : CB => π (clB Z))) ≤ LinearMap.range cl := by
  refine' Submodule.span_le.2 ?_
  rintro x ⟨Z, rfl⟩
  obtain ⟨c, Z', hc⟩ := naturality_lands_in_native_image π cl clB πC hsq Z
  exact LinearMap.mem_range.mpr ⟨c • Z', by rw [LinearMap.map_smul]; exact hc.symm⟩

/-- (d) ... and a `q`-visible transported cycle class is the class of a `q`-visible native
cycle, namely the pushed cycle. -/
theorem naturality_visible_to_native {CB : Type*} [AddCommGroup CB] [Module ℚ CB]
    (π : E →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] F) (clB : CB →ₗ[ℚ] E) (πC : CB →ₗ[ℚ] C)
    (hsq : ∀ Z : CB, cl (πC Z) = π (clB Z)) :
    (∃ Z : CB, q (π (clB Z)) ≠ 0) → ∃ Z' : C, q (cl Z') ≠ 0 := by
  rintro ⟨Z, hZ⟩
  exact ⟨πC Z, by rw [hsq Z]; exact hZ⟩

#print axioms reading_transport
#print axioms transport_linear
#print axioms transport_of_existing
#print axioms transport_visible_of_unit_weight
#print axioms transport_of_weighted
#print axioms transport_range_le
#print axioms transport_adds_nothing_to_span
#print axioms transport_surjectivity_iff
#print axioms transport_visible_to_native
#print axioms transport_killed_by_separator
#print axioms transport_visible_iff
#print axioms naturality_square
#print axioms naturality_lands_in_native_image
#print axioms naturality_adds_nothing_to_span
#print axioms naturality_visible_to_native

end GLMS37W15
