import GSTNativeGlobalPencilEncoder

/-! A common original geometric bank, common axis and homogeneous degree
for arbitrary finitely many (possibly noninjective) native switch masks.
The exact global support screen is applied at each designated sample.
No Hodge-class surjectivity or prescribed source is asserted. -/
noncomputable section
namespace GSTNativeCommonMaskFamily
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeScreenedPencilEncoder GSTNativePaddedPencilScreen
open GSTNativePencilCoefficientModel GSTNativePencilExactSupport
open GSTNativePencilPointMatrices GSTNativePulseCycleAssembly GSTNativeProjectiveScalar
open GSTNativeLinearAxisJacobianSheaf GSTNativeAugmentedAxisCover
open GSTNativeJacobianSmoothGlue GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
open GSTNativeActualPrimeBank GSTNativeGeometricPerturbBank GSTNativeGlobalPerturbBank
open GSTNativeNormalizedGenerator GSTNativeProjectiveBankGenerators GSTNativeActualHomogeneousLength
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {K σ J : Type} [Field K] [CharZero K] [Infinite K] [Fintype σ] [Fintype J]
variable {X : Scheme.{0}} [X.IsSeparated]
variable {e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))} [IsClosedImmersion e]
variable {g : X ⟶ Spec (.of K)} [Smooth g]

/-- A shared chart and degree even when the masks have noninjective
switch levels. This hoists the owner's common axis and geometric bank. -/
theorem common_padded_pencils (S : Finset X) (p : ℕ) (hp : 0<p)
    (hgrade : ∀ x∈S,Order.coheight x=p)
    (hover : e ≫ projectiveBase = g) (c : J→S→K) :
    ∃ (ell : MvPolynomial σ K) (hell : ell.IsHomogeneous 1) (N:ℕ)
      (P : ∀ j,PaddedBankPencil e g S (c j)),
      (∀ j,(P j).ell=ell) ∧ (∀ j,(P j).N=N) := by
  classical
  obtain ⟨ell,hell,hmem,hr⟩ :=
    actual_projective_common_prime_bank X e p hp (fun b : S => (b:X))
      Subtype.val_injective (fun b => hgrade b b.2)
  let a := axes ell
  let ha := axes_homogeneous ell hell
  let U := embeddedU X e ell
  let hU : IsAffineOpen U :=
    (Proj.isAffineOpen_basicOpen _ _ hell zero_lt_one).preimage e
  let P₀ : S → PrimeSpectrum (embeddedA X e ell) := fun b => hU.primeIdealOf ⟨b,hmem b⟩
  have hpos : ∀ b,(P₀ b).asIdeal.height≠0 := fun b => hr.2.2.2 b
  have hinc : ∀ b k,b≠k → ¬ (P₀ k).asIdeal ≤ (P₀ b).asIdeal :=
    fun b k h => hr.2.2.1 b k h
  let Q : S → PrimeSpectrum (embeddedA X e (a none)) := P₀
  choose N₁ hN₁ using fun j => actual_homogeneous_sheaf_pencil_stable e a ha g hover none Q hinc hpos (c j)
  obtain ⟨B⟩ := exists_geometric_bank X e S
  obtain ⟨N₂,hN₂⟩ := exists_common_degree B.d
  let N := max (Finset.univ.sup N₁) N₂
  have hlarge : ∀ i:B.equations,4*B.d i+1≤N := hN₂ N (le_max_right _ _)
  have hNj (j:J) : N₁ j≤N :=
    (Finset.le_sup (f:=N₁) (Finset.mem_univ j)).trans (le_max_left _ _)
  choose F G hF hG hstable using fun j => hN₁ j N (hNj j)
  have weights (j:J) :
      ∀ (θ : GSTNativeGlobalPerturbBank.BankIdx (I:=B.equations) (σ:=σ)→K)
        (t:K) (b:S),
      stalkLength (nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N
        (pencilPolynomial (F j) (G j) (perturb B.g B.d N θ) t)
        (pencilPolynomial_hom (hF j) (hG j)
          (perturb_homogeneous B.g B.d N B.homogeneous hlarge θ) t)) (b:X) =
      if t=c j b then 2 else 1 := by
    intro θ t b
    let H:=perturb B.g B.d N θ
    let hH:=perturb_homogeneous B.g B.d N B.homogeneous hlarge θ
    have hvan : ∀ b:S,algebraMap (embeddedA X e (a none)) (Localization.AtPrime (Q b).asIdeal)
          (actualFrac X e (a none) (ha none) N H hH) ∈
        (IsLocalRing.maximalIdeal (Localization.AtPrime (Q b).asIdeal))^4 := by
      intro w
      have hB : (w:X) ∈ ⋃ x∈S,closure ({x}:Set X) := by
        exact Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨w.2,subset_closure (by simp)⟩⟩
      exact B.preserve N hlarge ell hell hU w (hmem w) hB θ
    obtain ⟨hQ,hweights⟩ := hstable j t H hH hvan
    have hpoint : (chart e a ha none).2.fromSpec (Q b) = (b:X) :=
      hU.fromSpec_primeIdealOf ⟨b,hmem b⟩
    have hweight:=hweights b
    rw [hpoint] at hweight
    exact hweight
  let P : ∀ j,PaddedBankPencil e g S (c j) := fun j =>
    ⟨ell,hell,hmem,B.equations,B.d,B.homogeneous,
     B.vanishes,B.separates,N,hlarge,F j,G j,hF j,hG j,weights j⟩
  exact ⟨ell,hell,N,P,fun _=>rfl,fun _=>rfl⟩

/-- State chosen sample at t=0. The existing native screen includes t₀,
so this works even for empty/noninjective masks. -/
theorem common_screened_samples [IsAlgClosed K] [Uncountable K]
    (S : Finset X) (p:ℕ) (hp:0<p) (hgrade:∀ x∈S,Order.coheight x=p)
    (hover:e≫projectiveBase=g) (c:J→S→K) :
    ∃ (ell:MvPolynomial σ K) (hell:ell.IsHomogeneous 1) (N:ℕ)
      (Q:J→MvPolynomial σ K) (hQ:∀ j,(Q j).IsHomogeneous N),
      ∀ j, let I := nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N (Q j) (hQ j)
        ((I.support : Set X)=⋃ x∈S,closure ({x}:Set X)) ∧
        (∀ b:S,stalkLength I (b:X)=if (0:K)=c j b then 2 else 1) ∧
        (pulseCycle I S).support ⊆ {x:X | Order.coheight x=p} ∧
        (∀ x,Order.coheight x=p → stalkLength I x≠⊤ ∧
          pulseCycle I S x=(stalkLength I x).toNat) := by
  classical
  obtain ⟨ell,hell,N,P,hEll,hN⟩:=common_padded_pencils S p hp hgrade hover c
  have hex : ∀ j, ∃ θ:(P j).Params, (P j).Screened θ 0 := by
    intro j
    let U := chart e (axes (P j).ell) (axes_homogeneous (P j).ell (P j).hell)
    letI : ∀ i,Algebra K Γ(X,(U i).1) := fun i=>sectionAlgebra (baseScalar g) (U i).1
    obtain ⟨M⟩:=exists_pencil_coefficient_model g (P j) 0
    obtain ⟨θ,_,hs⟩:=exists_screened_of_pointMatrices (P j) 0
      (actual_pointMatrices_of_model (P j) 0 hover M)
    exact ⟨θ,hs⟩
  choose θ hs using hex
  let Q : J→MvPolynomial σ K := fun j =>
    pencilPolynomial (P j).F (P j).G
      (perturb (fun i:(P j).generators => (i:MvPolynomial σ K)) (P j).degrees (P j).N (θ j)) 0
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
  refine ⟨exact_screened_support (P j) (θ j) 0 0 (hs j) (Set.mem_insert _ _),
    (P j).stalk_weights (θ j) 0,?_⟩
  apply pulseCycle_exact _ _ _ hgrade ((hs j) 0 (Set.mem_insert _ _))
  intro x hx
  rw [(P j).stalk_weights (θ j) 0 ⟨x,hx⟩]
  split <;> simp

#print axioms common_padded_pencils
#print axioms common_screened_samples
end GSTNativeCommonMaskFamily
