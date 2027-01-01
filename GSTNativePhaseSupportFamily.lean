import GSTNativeCommonMaskFamily

/-! Actual source supports, not only multiplicity switches: arbitrary
finite phase masks on the same original geometric chart, with one
common homogeneous degree. Empty mask yields empty actual support.
No Hodge-direction visibility of any selected atom is presumed. -/
noncomputable section
namespace GSTNativePhaseSupportFamily
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeScreenedPencilEncoder GSTNativePaddedPencilScreen
open GSTNativePencilCoefficientModel GSTNativePencilExactSupport
open GSTNativePencilPointMatrices GSTNativePulseCycleAssembly GSTNativeProjectiveScalar
open GSTNativeLinearAxisJacobianSheaf GSTNativeAugmentedAxisCover
open GSTNativeJacobianSmoothGlue GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
open GSTNativeActualPrimeBank GSTNativeGeometricPerturbBank GSTNativeGlobalPerturbBank
open GSTNativeNormalizedGenerator GSTNativeProjectiveBankGenerators GSTNativeActualHomogeneousLength
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
variable {K σ J : Type} [Field K] [CharZero K] [Infinite K] [Fintype σ] [Fintype J]
variable {X : Scheme.{0}} [X.IsSeparated]
variable {e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))} [IsClosedImmersion e]
variable {g : X ⟶ Spec (.of K)} [Smooth g]

/-- First choose one actual chart on the union of all phase masks; choose
one degree above every native local model and every screen-bank bound. -/
theorem common_support_pencils (S : J→Finset X) (p:Nat) (hp:0<p)
    (hgrade:∀ j x,x∈S j→Order.coheight x=p)
    (hover:e≫projectiveBase=g) :
    ∃ (ell:MvPolynomial σ K) (hell:ell.IsHomogeneous 1) (N:Nat)
      (P : ∀ j,PaddedBankPencil e g (S j) (fun _=> (1:K))),
      (∀ j,(P j).ell=ell) ∧ (∀ j,(P j).N=N) := by
  classical
  let T : Finset X := Finset.univ.biUnion S
  have hT : ∀ x∈T,Order.coheight x=p := by
    intro x hx
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
    exact hgrade j x hj
  obtain ⟨ell,hell,hmem,hr⟩ :=
    actual_projective_common_prime_bank X e p hp (fun b:T=>(b:X))
      Subtype.val_injective (fun b=>hT b b.2)
  let inc : ∀ j,S j→T := fun j b => ⟨b,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,b.2⟩⟩
  let a := axes ell
  let ha := axes_homogeneous ell hell
  let U := embeddedU X e ell
  let hU : IsAffineOpen U :=
    (Proj.isAffineOpen_basicOpen _ _ hell zero_lt_one).preimage e
  let P₀ : T→PrimeSpectrum (embeddedA X e ell) := fun b=>hU.primeIdealOf ⟨b,hmem b⟩
  let Q : ∀ j,S j→PrimeSpectrum (embeddedA X e (a none)) := fun j b=>P₀ (inc j b)
  have hpos (j:J) : ∀ b,(Q j b).asIdeal.height≠0 :=
    fun b=>hr.2.2.2 (inc j b)
  have hinc (j:J) : ∀ b k,b≠k→¬(Q j k).asIdeal≤(Q j b).asIdeal := by
    intro b k h
    exact hr.2.2.1 (inc j b) (inc j k) (fun he=>h (Subtype.ext (congrArg (fun v : T => (v:X)) he)))
  choose N₁ hN₁ using fun j=>actual_homogeneous_sheaf_pencil_stable e a ha g hover none
    (Q j) (hinc j) (hpos j) (fun _=>(1:K))
  let B : ∀ j,GeometricBank X e (S j) := fun j=>Classical.choice (exists_geometric_bank X e (S j))
  choose N₂ hN₂ using fun j=>exists_common_degree (B j).d
  let N := max (Finset.univ.sup N₁) (Finset.univ.sup N₂)
  have hNlocal (j:J) : N₁ j≤N :=
    (Finset.le_sup (f:=N₁) (Finset.mem_univ j)).trans (le_max_left _ _)
  have hlarge (j:J) : ∀ i:(B j).equations,4*(B j).d i+1≤N :=
    hN₂ j N ((Finset.le_sup (f:=N₂) (Finset.mem_univ j)).trans (le_max_right _ _))
  choose F G hF hG hstable using fun j=>hN₁ j N (hNlocal j)
  have weights (j:J) :
      ∀ (θ:GSTNativeGlobalPerturbBank.BankIdx (I:=(B j).equations) (σ:=σ)→K)
        (t:K) (b:S j),
      stalkLength (nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N
        (pencilPolynomial (F j) (G j) (perturb (B j).g (B j).d N θ) t)
        (pencilPolynomial_hom (hF j) (hG j)
          (perturb_homogeneous (B j).g (B j).d N (B j).homogeneous (hlarge j) θ) t)) (b:X) =
      if t=(1:K) then 2 else 1 := by
    intro θ t b
    let H:=perturb (B j).g (B j).d N θ
    let hH:=perturb_homogeneous (B j).g (B j).d N (B j).homogeneous (hlarge j) θ
    have hvan : ∀ w:S j,algebraMap (embeddedA X e (a none)) (Localization.AtPrime (Q j w).asIdeal)
          (actualFrac X e (a none) (ha none) N H hH) ∈
        (IsLocalRing.maximalIdeal (Localization.AtPrime (Q j w).asIdeal))^4 := by
      intro w
      have hB : (w:X)∈⋃ x∈S j,closure ({x}:Set X) := by
        exact Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨w.2,subset_closure (by simp)⟩⟩
      exact (B j).preserve N (hlarge j) ell hell hU w (hmem (inc j w)) hB θ
    obtain ⟨hQ,hweights⟩:=hstable j t H hH hvan
    have hpoint : (chart e a ha none).2.fromSpec (Q j b)=(b:X) :=
      hU.fromSpec_primeIdealOf ⟨b,hmem (inc j b)⟩
    have hw:=hweights b
    rw [hpoint] at hw
    exact hw
  let P : ∀ j,PaddedBankPencil e g (S j) (fun _=>(1:K)) := fun j=>
    ⟨ell,hell,fun b=>hmem (inc j b),(B j).equations,(B j).d,(B j).homogeneous,
     (B j).vanishes,(B j).separates,N,hlarge j,F j,G j,hF j,hG j,weights j⟩
  exact ⟨ell,hell,N,P,fun _=>rfl,fun _=>rfl⟩

/-- Every arbitrary finite truth-table of actual same-grade support banks
has one common actual homogeneous degree, chart and reduced pulse family. -/
theorem actual_phase_support_family [IsAlgClosed K] [Uncountable K]
    (S:J→Finset X) (p:Nat) (hp:0<p)
    (hgrade:∀ j x,x∈S j→Order.coheight x=p)
    (hover:e≫projectiveBase=g) :
    ∃ (ell:MvPolynomial σ K) (hell:ell.IsHomogeneous 1) (N:Nat)
      (Q:J→MvPolynomial σ K) (hQ:∀ j,(Q j).IsHomogeneous N),
      ∀ j,let I:=nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N (Q j) (hQ j)
        ((I.support:Set X)=⋃ x∈S j,closure ({x}:Set X)) ∧
        (∀ b:S j,stalkLength I (b:X)=1) ∧
        (pulseCycle I (S j)).support ⊆ {x:X|Order.coheight x=p} ∧
        (∀ x,Order.coheight x=p→stalkLength I x≠⊤ ∧
          pulseCycle I (S j) x=(stalkLength I x).toNat) := by
  classical
  obtain ⟨ell,hell,N,P,hEll,hN⟩:=common_support_pencils S p hp hgrade hover
  have hex : ∀ j,∃ θ:(P j).Params,(P j).Screened θ 0 := by
    intro j
    let U := chart e (axes (P j).ell) (axes_homogeneous (P j).ell (P j).hell)
    letI : ∀ i,Algebra K Γ(X,(U i).1) := fun i=>sectionAlgebra (baseScalar g) (U i).1
    obtain ⟨M⟩:=exists_pencil_coefficient_model g (P j) 0
    obtain ⟨θ,_,hs⟩:=exists_screened_of_pointMatrices (P j) 0
      (actual_pointMatrices_of_model (P j) 0 hover M)
    exact ⟨θ,hs⟩
  choose θ hs using hex
  let Q : J→MvPolynomial σ K := fun j=>
    pencilPolynomial (P j).F (P j).G
      (perturb (fun i:(P j).generators=>(i:MvPolynomial σ K)) (P j).degrees (P j).N (θ j)) 0
  have hQ (j:J) : (Q j).IsHomogeneous N := by
    rw [←hN j]
    exact pencilPolynomial_hom (P j).homogeneousF (P j).homogeneousG
      (perturb_homogeneous _ _ _ (P j).homogeneous (P j).large (θ j)) _
  refine ⟨ell,hell,N,Q,hQ,fun j=>?_⟩
  have he :
      nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N (Q j) (hQ j) =
        (P j).pulse (θ j) 0 := by
    unfold PaddedBankPencil.pulse Q
    simp only [←hN j,←hEll j]
  dsimp only
  rw [he]
  refine ⟨exact_screened_support (P j) (θ j) 0 0 (hs j) (Set.mem_insert _ _),?_,?_⟩
  · intro b
    rw [(P j).stalk_weights (θ j) 0 b]
    simp
  · apply pulseCycle_exact _ _ _ (hgrade j) ((hs j) 0 (Set.mem_insert _ _))
    intro x hx
    rw [(P j).stalk_weights (θ j) 0 ⟨x,hx⟩]
    simp

#print axioms common_support_pencils
#print axioms actual_phase_support_family
end GSTNativePhaseSupportFamily
