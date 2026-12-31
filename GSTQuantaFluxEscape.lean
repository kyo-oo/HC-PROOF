import GSTQuantaFluxOrbit

/-! A source from incompatible orders. Starting with the owner's
full-wave commutant idea, force an escape from an arbitrary old orbit.
No prescribed missing class and no dimension bound enter the test. -/
noncomputable section
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeCycleOperatorNaturality
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale

namespace GSTSConstructionField.QuantaFlux

variable {A : Type*} [AddCommGroup A] [Module ℚ A]

def Across (T U : Module.End ℚ A) : Prop := ∀ a, U (T a) = T (U a)

/-- Every reachable address can be obtained by a transformation
commuting with every action that preserves the old tick. -/
theorem central_read (T : Module.End ℚ A) (x : ℕ → A)
    (step : ∀ n, x (n+1) = T (x n)) (y : A)
    (hy : y ∈ Submodule.span ℚ (Set.range x)) :
    ∃ R : Module.End ℚ A, R (x 0) = y ∧ ∀ U, Across T U → Across R U := by
  induction hy using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    induction i with
    | zero => exact ⟨LinearMap.id,rfl,fun _ _ _ => rfl⟩
    | succ i ih =>
      obtain ⟨R,hR,hr⟩ := ih
      refine ⟨T.comp R,by rw [LinearMap.comp_apply,hR,step],?_⟩
      intro U hu a
      rw [LinearMap.comp_apply,LinearMap.comp_apply,hu (R a),hr U hu a]
  | zero => exact ⟨0,rfl,fun U _ _ => map_zero U⟩
  | add a b _ _ ia ib =>
    obtain ⟨R,hR,hr⟩ := ia
    obtain ⟨P,hP,hp⟩ := ib
    refine ⟨R+P,by rw [LinearMap.add_apply,hR,hP],?_⟩
    intro U hu v
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,hr U hu v,hp U hu v]
  | smul q a _ ia =>
    obtain ⟨R,hR,hr⟩ := ia
    refine ⟨q • R,by rw [LinearMap.smul_apply,hR],?_⟩
    intro U hu v
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,hr U hu v]

theorem order_escape (T F G : Module.End ℚ A) (x : ℕ → A)
    (step : ∀ n, x (n+1) = T (x n)) (f : Across T F) (g : Across T G)
    (live : F (G (x 0)) ≠ G (F (x 0))) :
    F (x 0) ∉ Submodule.span ℚ (Set.range x) ∨
    G (x 0) ∉ Submodule.span ℚ (Set.range x) := by
  classical
  by_cases hf : F (x 0) ∈ Submodule.span ℚ (Set.range x)
  · right
    intro hg
    obtain ⟨R,hr,cr⟩ := central_read T x step _ hf
    obtain ⟨P,hp,cp⟩ := central_read T x step _ hg
    have rt : Across T R := fun a => (cr T (fun _ => rfl) a).symm
    apply live
    calc
      _ = F (P (x 0)) := by rw [hp]
      _ = P (F (x 0)) := cp F f _
      _ = P (R (x 0)) := by rw [hr]
      _ = R (P (x 0)) := (cp R rt _).symm
      _ = R (G (x 0)) := by rw [hp]
      _ = G (R (x 0)) := (cr G g _).symm
      _ = _ := by rw [hr]
  exact Or.inl hf

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
  (C F G : RealizedCorrespondenceKrylovCertificate V H p)

/-- The two challenger words act on the OLD native seed. Their private
seeds do not participate. One raw action alone escapes all old windows. -/
theorem native_escape
    (f : Across C.hodgeOperator F.hodgeOperator)
    (g : Across C.hodgeOperator G.hodgeOperator)
    (live : F.hodgeOperator (G.hodgeOperator C.seed) ≠
      G.hodgeOperator (F.hodgeOperator C.seed)) :
    ∃ W : RealizedCorrespondenceKrylovCertificate V H p, (W = F ∨ W = G) ∧
      H.cycleClass p ((realizedWordPair W.word).cycleOperator C.seedCycle) =
        (W.hodgeOperator C.seed).val ∧
      (W.hodgeOperator C.seed ∉ Submodule.span ℚ (Set.range C.hodgeOrbit)) ∧
      (∀ n, ¬ MatchAt C (W.hodgeOperator C.seed) n) ∧
      ∃ q : ClassicalHodgeFiber V H p →ₗ[ℚ] ℚ,
        q (W.hodgeOperator C.seed) ≠ 0 ∧ ∀ i, q (C.hodgeOrbit i) = 0 := by
  have choice : ∃ W : RealizedCorrespondenceKrylovCertificate V H p,
      (W = F ∨ W = G) ∧ W.hodgeOperator C.seed ∉ Submodule.span ℚ (Set.range C.hodgeOrbit) := by
    rcases order_escape C.hodgeOperator F.hodgeOperator G.hodgeOperator C.hodgeOrbit (fun _ => rfl) f g live with a|a
    · exact ⟨F,Or.inl rfl,a⟩
    · exact ⟨G,Or.inr rfl,a⟩
  obtain ⟨W,hw,fresh⟩ := choice
  obtain ⟨q,hq,nonzero⟩ :=
    GSTClassicalHodgeAtomicAnnihilator.exists_linearFunctional_separating_submodule _ _ fresh
  exact ⟨W,hw,(realizedWordPair W.word).cycleClass_cycleOperator C.seedCycle,fresh,
    fun n e => fresh (match_mem C _ n e),q,nonzero,
    fun i => hq _ (Submodule.subset_span ⟨i,rfl⟩)⟩

#print axioms central_read
#print axioms order_escape
#print axioms native_escape
end GSTSConstructionField.QuantaFlux
end
