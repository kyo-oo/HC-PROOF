import GSTNativePencilCoefficientModel
import GSTNativePencilExactSupport
import GSTNativePencilPointMatrices

/-! Exact finite positive-coheight homogeneous pencil on the same original
smooth projective scheme. The sampled parameters are chosen automatically,
and the actual coherent pulses have the prescribed *whole* closed support.
The pairwise differences of their codimension cycles are genuine atoms.
This is an atom encoder, not a prescribed arbitrary Hodge source theorem. -/
noncomputable section
namespace GSTNativeGlobalPencilEncoder
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeScreenedPencilEncoder GSTNativePaddedPencilScreen
open GSTNativePencilCoefficientModel GSTNativePencilExactSupport
open GSTNativePulseCycleAssembly GSTNativeProjectiveScalar
open GSTNativeLinearAxisJacobianSheaf GSTNativeAugmentedAxisCover
open GSTNativeJacobianSmoothGlue
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
variable {K σ : Type} [Field K] [CharZero K] [Infinite K] [Fintype σ]
variable {X : Scheme.{0}} [X.IsSeparated]
variable {e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))}
  [IsClosedImmersion e]
variable {g : X ⟶ Spec (.of K)} [Smooth g]

/-- Distinct scalar levels for a finite bank and one extra baseline. -/
theorem finite_levels (S : Finset X) :
    ∃ (c : S → K) (t₀ : K), Function.Injective c ∧ ∀ b, t₀ ≠ c b := by
  let eqv := Fintype.equivFin (Option S)
  let L : Option S → K := fun j => ((eqv j).val : K)
  have hL : Function.Injective L := by
    intro a b hab
    apply eqv.injective
    apply Fin.ext
    exact Nat.cast_injective hab
  refine ⟨fun b => L (some b),L none,?_ , ?_⟩
  · intro a b hab
    exact Option.some.inj (hL hab)
  · intro b h
    have he : (none : Option S) = some b := hL h
    simp at he

/-- The complete desired same-X bank encoder statement. Every sampled
hypersurface has one common homogeneous degree; its actual Jacobian
support equals the finite union of closures, and the switched cycles
minus the baseline cycle are the original single-point atoms. -/
def ExactBankEncoder (S : Finset X) (p : ℕ) : Prop :=
  ∃ (c : S → K) (t₀ : K) (P : PaddedBankPencil e g S c) (θ : P.Params),
    Function.Injective c ∧ (∀ b, t₀ ≠ c b) ∧
    P.Screened θ t₀ ∧
    (∀ t ∈ Set.insert t₀ (Set.range c),
      ((P.pulse θ t).support : Set X) = ⋃ w ∈ S, closure ({w} : Set X)) ∧
    (∀ t ∈ Set.insert t₀ (Set.range c),
      (pulseCycle (P.pulse θ t) S).support ⊆ {x : X | Order.coheight x = p} ∧
      ∀ x, Order.coheight x = p →
        stalkLength (P.pulse θ t) x ≠ ⊤ ∧
        (pulseCycle (P.pulse θ t) S) x = (stalkLength (P.pulse θ t) x).toNat) ∧
    (∀ b : S, pulseCycle (P.pulse θ (c b)) S - pulseCycle (P.pulse θ t₀) S =
      Function.locallyFinsuppWithin.single (b : X) (1 : ℚ))

/-- Only the exact local matrix construction is required to deduce all
global geometry and the atom cycle read. -/
theorem global_encoder_of_point_matrices [IsAlgClosed K] [Uncountable K]
    (S : Finset X) (p : ℕ) (hp : 0 < p)
    (hgrade : ∀ x ∈ S, Order.coheight x = p) (hover : e ≫ projectiveBase = g)
    (matrix : ∀ (c : S → K) (t₀ : K) (P : PaddedBankPencil e g S c),
      let U := chart e (axes P.ell) (axes_homogeneous P.ell P.hell)
      letI : ∀ i, Algebra K Γ(X,(U i).1) := fun i => sectionAlgebra (baseScalar g) (U i).1
      ∀ M : SectionModel (E:=K) (pencilSections g P t₀),
        PointMatrices (k:=M.field) P t₀) :
    ExactBankEncoder (e:=e) (g:=g) S p := by
  obtain ⟨c,t₀,hc,ht₀⟩ := finite_levels (K:=K) S
  obtain ⟨P⟩ := exists_padded_bank_pencil (c:=c) (e:=e) (f:=g) p hp hgrade hover
  let U := chart e (axes P.ell) (axes_homogeneous P.ell P.hell)
  letI : ∀ i, Algebra K Γ(X,(U i).1) := fun i => sectionAlgebra (baseScalar g) (U i).1
  obtain ⟨M⟩ := exists_pencil_coefficient_model g P t₀
  obtain ⟨θ,_,hθ⟩ := exists_screened_of_pointMatrices P t₀ (matrix c t₀ P M)
  obtain ⟨hcycle,hdiff⟩ := P.screened_exact θ t₀ p hgrade hc ht₀ hθ
  refine ⟨c,t₀,P,θ,hc,ht₀,hθ,?_,hcycle,hdiff⟩
  intro t ht
  exact exact_screened_support P θ t₀ t hθ ht

/-- In particular the baseline pulse already has multiplicity exactly one
at every designated generic point, not just a recoverable difference. -/
theorem baseline_cycle (S : Finset X) (c : S → K) (t₀ : K)
    (P : PaddedBankPencil e g S c) (θ : P.Params)
    (ht₀ : ∀ b, t₀ ≠ c b) :
    pulseCycle (P.pulse θ t₀) S = bankCycle S (fun _ => 1) := by
  ext x
  by_cases hx : x ∈ S
  · have hlen : stalkLength (P.pulse θ t₀) x = 1 := by
      rw [P.stalk_weights θ t₀ ⟨x,hx⟩, if_neg (ht₀ ⟨x,hx⟩)]
    change bankCycle S (fun x => (stalkLength (P.pulse θ t₀) x).toNat) x =
      bankCycle S (fun _ => 1) x
    simp [bankCycle_apply,hx,hlen]
  · simp [pulseCycle,bankCycle_apply,hx]

/-- A singleton-bank baseline pulse is exactly the individual genuine
algebraic atom. No subtraction and no surrogate cycle class are required. -/
theorem singleton_baseline_atom (x : X) (p : ℕ)
    (h : ExactBankEncoder (e:=e) (g:=g) {x} p) :
    ∃ (c : (↑({x} : Finset X)) → K) (t₀ : K)
      (P : PaddedBankPencil e g {x} c) (θ : P.Params),
      ((P.pulse θ t₀).support : Set X) = closure ({x} : Set X) ∧
      stalkLength (P.pulse θ t₀) x = 1 ∧
      pulseCycle (P.pulse θ t₀) {x} =
        Function.locallyFinsuppWithin.single x (1 : ℚ) := by
  obtain ⟨c,t₀,P,θ,hc,ht₀,hscreen,hsupport,hcycle,hdiff⟩ := h
  refine ⟨c,t₀,P,θ,?_,?_,?_⟩
  · simpa using hsupport t₀ (Set.mem_insert _ _)
  · exact (P.stalk_weights θ t₀ ⟨x,Finset.mem_singleton_self x⟩).trans
      (if_neg (ht₀ ⟨x,Finset.mem_singleton_self x⟩))
  · rw [baseline_cycle _ c t₀ P θ ht₀,bankCycle]
    simp

/-- Explicit intrinsic whole homogeneous unit-pulse certificate for a
positive-coheight point on the given original projective embedding. -/
def WholeUnitPulse (x : X) (p : ℕ) : Prop :=
  ∃ (ell : MvPolynomial σ K) (hell : ell.IsHomogeneous 1)
    (N : ℕ) (F : MvPolynomial σ K) (hF : F.IsHomogeneous N),
    let I := nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N F hF
    ((I.support : Set X) = closure ({x} : Set X)) ∧
    stalkLength I x = 1 ∧
    (∀ y, Order.coheight y = p → stalkLength I y ≠ ⊤ ∧
      pulseCycle I {x} y = (stalkLength I y).toNat) ∧
    pulseCycle I {x} = Function.locallyFinsuppWithin.single x (1 : ℚ)

/-- The actual polynomial certificate is exposed directly, so later
source-law consumers need not reconstruct any pencil data. -/
theorem whole_unit_pulse_of_exact_bank (x : X) (p : ℕ) (hx : Order.coheight x = p)
    (h : ExactBankEncoder (e:=e) (g:=g) {x} p) :
    WholeUnitPulse (e:=e) (g:=g) x p := by
  obtain ⟨c,t₀,P,θ,hsupp,hlen,hcycle⟩ := singleton_baseline_atom x p h
  let H := GSTNativeGlobalPerturbBank.perturb
    (fun i : P.generators => (i : MvPolynomial σ K)) P.degrees P.N θ
  let hH := GSTNativeGlobalPerturbBank.perturb_homogeneous _ _ _
    P.homogeneous P.large θ
  let F := pencilPolynomial P.F P.G H t₀
  let hF := pencilPolynomial_hom P.homogeneousF P.homogeneousG hH t₀
  have hg : ∀ y ∈ ({x} : Finset X), Order.coheight y = p := by
    intro y hy
    simpa [Finset.mem_singleton.mp hy] using hx
  have hI : ((P.pulse θ t₀).support : Set X) ⊆
      ⋃ y ∈ ({x} : Finset X), closure ({y} : Set X) := by
    rw [hsupp]
    simp
  have hfinite : ∀ y ∈ ({x} : Finset X), stalkLength (P.pulse θ t₀) y ≠ ⊤ := by
    intro y hy
    simpa [Finset.mem_singleton.mp hy,hlen]
  have hmeas := (pulseCycle_exact (P.pulse θ t₀) p {x} hg hI hfinite).2
  exact ⟨P.ell,P.hell,P.N,F,hF,hsupp,hlen,hmeas,hcycle⟩

/-- Unconditional actual finite positive-coheight native pencil encoder.
The point matrix and common support screen are derived from the actual
smooth chart models, not supplied as assumptions. -/
theorem actual_global_bank_encoder [IsAlgClosed K] [Uncountable K]
    (S : Finset X) (p : ℕ) (hp : 0 < p)
    (hgrade : ∀ x ∈ S, Order.coheight x = p) (hover : e ≫ projectiveBase = g) :
    ExactBankEncoder (e:=e) (g:=g) S p := by
  refine global_encoder_of_point_matrices S p hp hgrade hover ?_
  intro c t₀ P
  exact GSTNativePencilPointMatrices.actual_pointMatrices_of_model P t₀ hover

/-- Unconditional exact realization of every existing positive-coheight
actual algebraic atom by a single homogeneous unit Jacobian pulse. -/
theorem actual_whole_unit_pulse [IsAlgClosed K] [Uncountable K]
    (x : X) (p : ℕ) (hp : 0 < p) (hx : Order.coheight x = p)
    (hover : e ≫ projectiveBase = g) :
    WholeUnitPulse (e:=e) (g:=g) x p := by
  apply whole_unit_pulse_of_exact_bank x p hx
  apply actual_global_bank_encoder {x} p hp _ hover
  intro y hy
  simpa [Finset.mem_singleton.mp hy] using hx

#print axioms actual_global_bank_encoder
#print axioms actual_whole_unit_pulse

#print axioms whole_unit_pulse_of_exact_bank
#print axioms baseline_cycle
#print axioms singleton_baseline_atom
#print axioms finite_levels
#print axioms global_encoder_of_point_matrices
end GSTNativeGlobalPencilEncoder
