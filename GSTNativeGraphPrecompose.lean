import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
import GSTClosedImmersionResidueWeight
import GSTSOriginalWord

/-! UNCOMPILED RESEARCH DRAFT — excluded from the verified aggregate.
 Graph-precomposition repair for the actual GST closed-correspondence
license. For a genuine same-X automorphism no composite fiber product has to
be projected to an image: twist the original embedded carrier by the inverse
automorphism in the first factor only. Right residue fields remain literally
unchanged. This does not supply a missing q-visible atom or guarantee
separating geometric degree probes. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTClassicalHodgeProjectiveSelfCorrespondences
open GSTClassicalHodgeProjectivePointTransport
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgeCycleOperatorNaturality
open GSTNativeCodimensionCyclePresentation

namespace GSTNativeGraphPrecompose
variable {V : SmoothProjectiveComplexScheme}
variable (f g : ComplexSchemeEndomorphism V)
variable (hfg : f.hom ≫ g.hom = 𝟙 V.X)
variable (hgf : g.hom ≫ f.hom = 𝟙 V.X)

@[simp, reassoc]
theorem twist_left (a : ComplexSchemeEndomorphism V) :
    twist V a ≫ fst V = fst V ≫ a.hom := by
  exact pullback.lift_fst _ _ _

@[simp, reassoc]
theorem twist_right (a : ComplexSchemeEndomorphism V) :
    twist V a ≫ snd V = snd V := by
  exact pullback.lift_snd _ _ _

/-- Inverse twist of a genuine same-X over-base automorphism. -/
def inverseTwistIso : selfProduct V ≅ selfProduct V where
  hom := twist V g
  inv := twist V f
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,twist_left,← Category.assoc,twist_left,Category.assoc,hgf]
      simp
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,twist_left,← Category.assoc,twist_left,Category.assoc,hfg]
      simp
    · simp

lemma g_f_point (x : V.X) : g.hom (f.hom x) = x := by
  have h := congrArg (fun k => k x) hfg
  rw [Scheme.Hom.comp_apply] at h
  exact h.trans rfl

lemma f_g_point (x : V.X) : f.hom (g.hom x) = x := by
  have h := congrArg (fun k => k x) hgf
  rw [Scheme.Hom.comp_apply] at h
  exact h.trans rfl

/-- The native correspondence carrier is the SAME carrier; only its first
placement is relabelled by the inverse of the actual graph action. -/
def precompose (K : FiniteClosedCorrespondence V) :
    FiniteClosedCorrespondence V where
  carrier := K.carrier
  intoProduct := K.intoProduct ≫ (inverseTwistIso f g hfg hgf).hom
  closedImmersion := by
    letI : IsClosedImmersion K.intoProduct := K.closedImmersion
    infer_instance
  leftFiber_finite x := by
    change {z : K.carrier | ((K.intoProduct ≫ twist V g) ≫ fst V) z = x}.Finite
    rw [Category.assoc,twist_left,← Category.assoc]
    have hs : {z : K.carrier | (K.left ≫ g.hom) z = x} =
        {z : K.carrier | K.left z = f.hom x} := by
      ext z
      simp only [Set.mem_setOf_eq,Scheme.Hom.comp_apply]
      constructor
      · intro e
        calc
          K.left z = f.hom (g.hom (K.left z)) := (f_g_point f g hgf _).symm
          _ = f.hom x := congrArg (fun a => f.hom a) e
      · intro e
        rw [e,g_f_point f g hfg]
    rw [hs]
    exact K.leftFiber_finite (f.hom x)

@[simp]
theorem precompose_left (K : FiniteClosedCorrespondence V) :
    (precompose f g hfg hgf K).left = K.left ≫ g.hom := by
  change (K.intoProduct ≫ twist V g) ≫ fst V = _
  rw [Category.assoc,twist_left,← Category.assoc]

@[simp]
theorem precompose_right (K : FiniteClosedCorrespondence V) :
    (precompose f g hfg hgf K).right = K.right := by
  change (K.intoProduct ≫ twist V g) ≫ snd V = _
  rw [Category.assoc,twist_right]

theorem precompose_fiber (K : FiniteClosedCorrespondence V) (x : V.X) :
    (precompose f g hfg hgf K).leftFiberFinset x =
      K.leftFiberFinset (f.hom x) := by
  classical
  ext z
  rw [mem_leftFiberFinset,mem_leftFiberFinset,precompose_left,Scheme.Hom.comp_apply]
  constructor
  · intro e
    calc
      K.left z = f.hom (g.hom (K.left z)) := (f_g_point f g hgf _).symm
      _ = f.hom x := congrArg (fun a => f.hom a) e
  · intro e
    rw [e,g_f_point f g hfg]

/-- All actual target residue weights remain unchanged; there is no
replacement by abstract matrix entries. -/
theorem precompose_atom_image (K : FiniteClosedCorrespondence V) (p : ℕ)
    (x : CodimensionPoint V.X p) (hx : Order.coheight (f.hom x.1) = p) :
    (precompose f g hfg hgf K).nativePointImage p x =
      K.nativePointImage p ⟨f.hom x.1,hx⟩ := by
  unfold FiniteClosedCorrespondence.nativePointImage FiniteClosedCorrespondence.transition
  rw [precompose_fiber]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  unfold FiniteClosedCorrespondence.targetAtomPresentation
  rw [precompose_right]

/-- The actual automorphism preserves coheight, using both monotone genuine
scheme maps and inverse square laws. -/
theorem automorphism_coheight (x : V.X) :
    Order.coheight (f.hom x) = Order.coheight x := by
  have fm : Monotone (⇑f.hom : V.X → V.X) := f.hom.continuous.specialization_monotone
  have gm : Monotone (⇑g.hom : V.X → V.X) := g.hom.continuous.specialization_monotone
  have reflect {a b : V.X} (e : f.hom a ≤ f.hom b) : a ≤ b := by
    simpa only [g_f_point f g hfg] using gm e
  have fs : StrictMono f.hom := by
    intro a b h
    exact lt_of_le_not_ge (fm h.le) (fun e => (not_le_of_gt h) (reflect e))
  refine (Order.coheight_eq_of_strictMono (⇑f.hom) fs ?_ x).symm
  intro a b hab
  refine ⟨g.hom b,?_,f_g_point f g hgf b⟩
  have hlt : f.hom a < f.hom (g.hom b) := by rw [f_g_point f g hgf]; exact hab
  exact lt_of_le_not_ge (reflect hlt.le) (fun h => (not_le_of_gt hlt) (fm h))

/-- Actual automorphism's right residue degree is exactly one. Reuse the
owner's closed-immersion residue weight theorem (isomorphisms are closed
immersions). -/
theorem automorphism_weight (x : V.X) : pointResidueWeight f.hom x = 1 := by
  let i : V.X ≅ V.X := ⟨f.hom,g.hom,hfg,hgf⟩
  haveI : IsIso f.hom := inferInstanceAs (IsIso i.hom)
  exact GSTClosedImmersionResidueWeight.closedImmersion_pointResidueWeight f.hom
    (inferInstance : IsClosedImmersion f.hom) x

variable {H : HodgeBigradedBettiData V} {p : ℕ}

/-- A genuine graph-realization receipt from the owner's class spine can
be precomposed with every actual realized closed letter, without the
general correspondence-composition gap. -/
def precomposeRealized (R : RealizedFiniteClosedCorrespondence V H p)
    (G : GeometricCycleClassSpine V H) : RealizedFiniteClosedCorrespondence V H p where
  geometry := precompose f g hfg hgf R.geometry
  cohomologyOperator := R.cohomologyOperator.comp
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).cohomologyOperator
  realizes_on_points := by
    intro x
    let y : CodimensionPoint V.X p :=
      ⟨f.hom x.1,(automorphism_coheight f g hfg hgf x.1).trans x.2⟩
    have e := (RealizedFiniteClosedCorrespondence.graphRealized
      (p := p) G f).realizes_on_points x
    change H.cycleClass p ((FiniteClosedCorrespondence.graphCorrespondence f).nativePointImage p x) =
      _ at e
    rw [FiniteClosedCorrespondence.graphCorrespondence_nativePointImage_eq,
      nativePointPushforward_eq f.hom p x y.2,
      automorphism_weight f g hfg hgf x.1,one_smul] at e
    change H.cycleClass p ((precompose f g hfg hgf R.geometry).nativePointImage p x) =
      R.cohomologyOperator ((RealizedFiniteClosedCorrespondence.graphRealized
      (p := p) G f).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)))
    rw [precompose_atom_image f g hfg hgf R.geometry p x y.2,
      R.realizes_on_points,← e]

def precomposeWord (G : GeometricCycleClassSpine V H)
    (W : RealizedCorrespondenceWord V H p) : RealizedCorrespondenceWord V H p :=
  W.map fun (w,R) => (w,precomposeRealized f g hfg hgf R G)

theorem precomposeWord_cohomology (G : GeometricCycleClassSpine V H)
    (W : RealizedCorrespondenceWord V H p) :
    (realizedWordPair (precomposeWord f g hfg hgf G W)).cohomologyOperator =
      (realizedWordPair W).cohomologyOperator.comp
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).cohomologyOperator := by
  induction W with
  | nil => ext x; rfl
  | cons w W ih =>
    obtain ⟨r,R⟩ := w
    change r • (precomposeRealized f g hfg hgf R G).cohomologyOperator +
      (realizedWordPair (precomposeWord f g hfg hgf G W)).cohomologyOperator = _
    rw [ih]
    ext x
    rfl

/-- The finite-sum genuine license is closed under precomposition by an
independently Hodge-compatible actual graph automorphism. This is exactly
the operation needed to pull geometric rank-one source reads back along
native endomorphism words. -/
theorem licensed_precompose (G : GeometricCycleClassSpine V H)
    (A : Module.End ℚ (RationalSingularCohomology H.analytification (2*p)))
    (hA : GSTPermanentDivision.S.licensed H p A)
    (hgraph : (RealizedFiniteClosedCorrespondence.graphRealized
      (p := p) G f).HodgeCompatible) :
    GSTPermanentDivision.S.licensed H p
      (A.comp (RealizedFiniteClosedCorrespondence.graphRealized
      (p := p) G f).cohomologyOperator) := by
  obtain ⟨⟨W,rfl⟩,hpure⟩ := hA
  refine ⟨⟨precomposeWord f g hfg hgf G W,precomposeWord_cohomology
    f g hfg hgf G W⟩,?_⟩
  intro y hy
  exact hpure _ (hgraph ⟨y,hy⟩)

#print axioms precompose_atom_image
#print axioms automorphism_coheight
#print axioms automorphism_weight
#print axioms licensed_precompose
end GSTNativeGraphPrecompose
