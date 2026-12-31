import GSTQuantaFluxEscape
import GSTQuantaFluxSourceWindow
import GSTNativePacketGlue

/-! Research draft: full imported-dependency compile pending; only the core linear arguments were separately Lean-checked.
The actual two ordered correspondence compositions act on the original
seed, and the existing Quanta-Flux compiler schedules the detected order.
No old-orbit commutation, cyclicity, or privately chosen challenger seed is
used. A supplied nonzero residual read is essential; it is not constructed. -/

noncomputable section
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeCycleOperatorNaturality
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTNativeCodimensionCyclePresentation GSTClassicalHodgeAtomicSpan
open GSTClassicalHodgeAtomicAnnihilator GSTCompactNativeCyclePresentation
open GSTClassicalHodgePointNormalForm

namespace GSTSConstructionField.QuantaFlux
open Wave

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
variable {p : ℕ}


def orderedCycle
    (C F G : RealizedCorrespondenceKrylovCertificate V H p) :
    codimensionCycles V.X p :=
  (realizedWordPair F.word).cycleOperator
    ((realizedWordPair G.word).cycleOperator C.seedCycle)

theorem orderedCycle_class
    (C F G : RealizedCorrespondenceKrylovCertificate V H p) :
    H.cycleClass p (orderedCycle C F G) =
      (F.hodgeOperator (G.hodgeOperator C.seed)).val := by
  unfold orderedCycle
  rw [(realizedWordPair F.word).cycleClass_cycleOperator,
      (realizedWordPair G.word).cycleClass_cycleOperator]
  rfl

theorem native_residual_order
    (C F G : RealizedCorrespondenceKrylovCertificate V H p)
    (ell : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (live : ell ((F.hodgeOperator (G.hodgeOperator C.seed)).val -
       (G.hodgeOperator (F.hodgeOperator C.seed)).val) ≠ 0) :
    ell (H.cycleClass p (orderedCycle C F G)) ≠ 0 ∨
      ell (H.cycleClass p (orderedCycle C G F)) ≠ 0 := by
  rw [map_sub] at live
  rw [orderedCycle_class C F G, orderedCycle_class C G F]
  by_cases h : ell (F.hodgeOperator (G.hodgeOperator C.seed)).val = 0
  · right
    intro hn
    exact live (by rw [h,hn,sub_zero])
  · exact Or.inl h

/-- For the fiber detector returned by first_or_blind, ordinary rational
linear extension gives a genuine ambient detector; no extra source assumed. -/
theorem residual_fiber_order
    (C F G : RealizedCorrespondenceKrylovCertificate V H p)
    (q : ClassicalHodgeFiber V H p →ₗ[ℚ] ℚ)
    (live : q (F.hodgeOperator (G.hodgeOperator C.seed) -
       G.hodgeOperator (F.hodgeOperator C.seed)) ≠ 0) :
    ∃ ell : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ,
      (∀ x : ClassicalHodgeFiber V H p, ell x.val = q x) ∧
      (ell (H.cycleClass p (orderedCycle C F G)) ≠ 0 ∨
       ell (H.cycleClass p (orderedCycle C G F)) ≠ 0) := by
  obtain ⟨ell, hext⟩ := LinearMap.exists_extend q
  have h (x : ClassicalHodgeFiber V H p) : ell x.val = q x :=
    LinearMap.congr_fun hext x
  refine ⟨ell,h,native_residual_order C F G ell ?_⟩
  simpa only [map_sub,h] using live

/-- A nonzero residual-order detection extracts an actual codimension-p
prime from the original carrier, via the existing atomic range theorem.
It does not identify the prime as the Jacobian scheme of a section. -/
theorem residual_order_detects_atom
    (C F G : RealizedCorrespondenceKrylovCertificate V H p)
    (ell : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (live : ell ((F.hodgeOperator (G.hodgeOperator C.seed)).val -
       (G.hodgeOperator (F.hodgeOperator C.seed)).val) ≠ 0) :
    ∃ x : CodimensionPoint V.X p,
      ell (H.cycleClass p (codimensionPointCycle V.X p x)) ≠ 0 := by
  have hZ : ∃ Z : codimensionCycles V.X p, ell (H.cycleClass p Z) ≠ 0 := by
    rcases native_residual_order C F G ell live with hh | hh
    · exact ⟨orderedCycle C F G,hh⟩
    · exact ⟨orderedCycle C G F,hh⟩
  obtain ⟨Z,hZ⟩ := hZ
  by_contra hnone
  have hkill : AnnihilatesPointCycleClasses p (H.cycleClass p) ell := by
    intro x
    by_contra hn
    exact hnone ⟨x,hn⟩
  have hker := (annihilatesPointCycles_iff_atomicSpan_le_ker
    p (H.cycleClass p) ell).mp hkill
  have hm : H.cycleClass p Z ∈ LinearMap.range (H.cycleClass p) := ⟨Z,rfl⟩
  rw [smoothProjective_cycleClass_range_eq_atomic_span V H p] at hm
  exact hZ (hker hm)

/-- Unlike bare atomic-span existence, this finds a detected atom in the
actual finite support of the already detected ordered native cycle. -/
theorem native_cycle_support_read
    (Z : codimensionCycles V.X p)
    (ell : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (live : ell (H.cycleClass p Z) ≠ 0) :
    ∃ x : CodimensionPoint V.X p,
      (Z.1 : AlgebraicCycle V.X ℚ) x.1 ≠ 0 ∧
      ell (H.cycleClass p (codimensionPointCycle V.X p x)) ≠ 0 := by
  classical
  letI : CompactSpace V.X := smoothProjectiveCompactSpace V
  let φ := presentationOfNativeCycle V.X p Z
  have hround : realizeFiniteCodimensionPresentation V.X p φ = Z :=
    realize_presentationOfNativeCycle V.X p Z
  have hs := linearMap_realizeFiniteCodimensionPresentation V.X p
    (ell.comp (H.cycleClass p)) φ
  change ell (H.cycleClass p (realizeFiniteCodimensionPresentation V.X p φ)) =
    φ.sum (fun x w => w • ell (H.cycleClass p (codimensionPointCycle V.X p x))) at hs
  rw [hround] at hs
  have hit : ∃ x ∈ φ.support,
      ell (H.cycleClass p (codimensionPointCycle V.X p x)) ≠ 0 := by
    by_contra hn
    apply live
    rw [hs]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro x hx
    have hzero : ell (H.cycleClass p (codimensionPointCycle V.X p x)) = 0 := by
      by_contra hh
      exact hn ⟨x,hx,hh⟩
    simp [hzero]
  obtain ⟨x,hx,hr⟩ := hit
  refine ⟨x,?_ ,hr⟩
  have hz := Finsupp.mem_support_iff.mp hx
  change presentationOfNativeCycle V.X p Z x ≠ 0 at hz
  simpa only [presentationOfNativeCycle_apply] using hz

theorem residual_order_support_atom
    (C F G : RealizedCorrespondenceKrylovCertificate V H p)
    (ell : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (live : ell ((F.hodgeOperator (G.hodgeOperator C.seed)).val -
       (G.hodgeOperator (F.hodgeOperator C.seed)).val) ≠ 0) :
    ∃ Z : codimensionCycles V.X p,
      (Z = orderedCycle C F G ∨ Z = orderedCycle C G F) ∧
      ∃ x : CodimensionPoint V.X p,
        (Z.1 : AlgebraicCycle V.X ℚ) x.1 ≠ 0 ∧
        ell (H.cycleClass p (codimensionPointCycle V.X p x)) ≠ 0 := by
  rcases native_residual_order C F G ell live with hh | hh
  · exact ⟨orderedCycle C F G,Or.inl rfl,native_cycle_support_read _ ell hh⟩
  · exact ⟨orderedCycle C G F,Or.inr rfl,native_cycle_support_read _ ell hh⟩

/-- Both D letters are genuine realized correspondence words. -/
def orderLetters (F G : RealizedCorrespondenceKrylovCertificate V H p) :
    Bool → codimensionCycles V.X p →+ codimensionCycles V.X p
  | true => (realizedWordPair F.word).cycleOperator.toAddMonoidHom
  | false => (realizedWordPair G.word).cycleOperator.toAddMonoidHom

def orderTerm (i : Bool) : Term Unit Bool :=
  .act i (.act (!i) (.seed ()))

theorem orderValue_true (C F G : RealizedCorrespondenceKrylovCertificate V H p) :
    value (fun _ : Unit => C.seedCycle) (orderLetters F G) (orderTerm true) =
      orderedCycle C F G := rfl

theorem orderValue_false (C F G : RealizedCorrespondenceKrylovCertificate V H p) :
    value (fun _ : Unit => C.seedCycle) (orderLetters F G) (orderTerm false) =
      orderedCycle C G F := rfl

/-- The prescribed live read hits one fixed honest two-letter program, at
arbitrarily late windows of Astra's actual Quanta-Flux tape. -/
theorem residual_order_window
    (C F G : RealizedCorrespondenceKrylovCertificate V H p)
    (ell : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (live : ell ((F.hodgeOperator (G.hodgeOperator C.seed)).val -
       (G.hodgeOperator (F.hodgeOperator C.seed)).val) ≠ 0)
    (after : ℕ) :
    ∃ i : Bool, ∃ a ≥ after, ∀ m ≥ a+(code (orderTerm i) false true).length,
      ell (H.cycleClass p
        ((drive (fun _ : Unit => C.seedCycle) (orderLetters F G)
          ((code (orderTerm i) false true).map Prod.fst)
          (fun j => row (S m) (a+j)) (0,0)).2)) ≠ 0 := by
  let r := (ell.comp (H.cycleClass p)).toAddMonoidHom
  rcases native_residual_order C F G ell live with h | h
  · refine ⟨true,?_⟩
    apply source_program_window (fun _ : Unit => C.seedCycle)
      (orderLetters F G) r (orderTerm true) _ after
    change ell (H.cycleClass p
      (value (fun _ : Unit => C.seedCycle) (orderLetters F G) (orderTerm true))) ≠ 0
    rw [orderValue_true]
    exact h
  · refine ⟨false,?_⟩
    apply source_program_window (fun _ : Unit => C.seedCycle)
      (orderLetters F G) r (orderTerm false) _ after
    change ell (H.cycleClass p
      (value (fun _ : Unit => C.seedCycle) (orderLetters F G) (orderTerm false))) ≠ 0
    rw [orderValue_false]
    exact h

#print axioms orderedCycle_class
#print axioms native_residual_order
#print axioms residual_fiber_order
#print axioms residual_order_detects_atom
#print axioms residual_order_window
#print axioms native_cycle_support_read
#print axioms residual_order_support_atom

end GSTSConstructionField.QuantaFlux
end
