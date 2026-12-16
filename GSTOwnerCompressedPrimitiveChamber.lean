import GSTOwnerOriginalGeometrySubspace
import GSTOwnerPrimeNativeBatch

/-!
# Original-root GST: dimension-compressed primitive chamber

This is the operator part of the codimension-two blowup along disjoint
copies of a smooth divisor in a rational ambient, described in
research/proof-assembly/owner-compressed-chamber/proof.md.

One and the same ambient term appears in each Lefschetz action on an
exceptional address. It cancels exactly on zero-charge cardinal packets.
No inverse Lefschetz correspondence, algebraic preimage of a Hodge target,
or surjectivity of the original cycle class map is assumed.
-/

noncomputable section
open scoped BigOperators
namespace GSTOwnerCompressedPrimitiveChamber
open GSTOwnerOriginalGeometrySubspace

variable {V W : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-- Pointwise physical multiplication on cardinal addresses. -/
def pw (m : ℕ) (K : Module.End ℚ V) :
    Module.End ℚ (Fin m → V) :=
  LinearMap.pi fun i => K.comp (LinearMap.proj i)

@[simp] theorem pw_apply (m : ℕ) (K : Module.End ℚ V)
    (w : Fin m → V) (i : Fin m) : pw m K w i = K (w i) := rfl

theorem pw_pow_apply (m : ℕ) (K : Module.End ℚ V) (s : ℕ)
    (w : Fin m → V) (i : Fin m) :
    ((pw m K)^s) w i = (K^s) (w i) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ',Module.End.mul_apply,pw_apply,ih,
      pow_succ',Module.End.mul_apply]

theorem pw_sum_zero (m : ℕ) (K : Module.End ℚ V)
    (w : Fin m → V) (h : ∑ i, w i = 0) :
    ∑ i, pw m K w i = 0 := by
  simp only [pw_apply,← map_sum,h,map_zero]

/-- The common ambient contribution cancels BEFORE applying any
Lefschetz inverse. Iteration preserves the exact zero-charge sector. -/
theorem primitive_transport_iterate (m : ℕ)
    (K : Module.End ℚ V) (L : Module.End ℚ W)
    (E : (Fin m → V) →ₗ[ℚ] W) (B : V →ₗ[ℚ] W)
    (hfold : ∀ w, L (E w) = E (pw m K w) + B (∑ i, w i))
    (w : Fin m → V) (hz : ∑ i, w i = 0) (s : ℕ) :
    (L^s) (E w) = E (((pw m K)^s) w) := by
  have hzero : ∀ j : ℕ, ∑ i, ((pw m K)^j) w i = 0 := by
    intro j
    simp_rw [pw_pow_apply]
    rw [← map_sum,hz,map_zero]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ',Module.End.mul_apply,ih,hfold,hzero,map_zero,add_zero,
      pow_succ',Module.End.mul_apply]

/-- This proves true primitivity, not merely primitivity modulo
the available algebraic classes. The geometric application chooses the
exponent dictated by the two-dimensional shift of the carrier. -/
theorem primitive_of_zero_charge_packet (m : ℕ)
    (K : Module.End ℚ V) (L : Module.End ℚ W)
    (E : (Fin m → V) →ₗ[ℚ] W) (B : V →ₗ[ℚ] W)
    (hfold : ∀ w, L (E w) = E (pw m K w) + B (∑ i, w i))
    (w : Fin m → V) (hz : ∑ i, w i = 0) (s : ℕ)
    (hp : ∀ i, (K^s) (w i) = 0) :
    (L^s) (E w) = 0 := by
  rw [primitive_transport_iterate m K L E B hfold w hz s]
  have hh : ((pw m K)^s) w = 0 := by
    funext i
    simpa only [pw_pow_apply,Pi.zero_apply] using hp i
  rw [hh,map_zero]

/-- Prime jets commute with every linear root operation, independently
of the cycle class map. -/
theorem map_jet (f : V →ₗ[ℚ] W) (n j : ℕ) (x : V) (i : Fin (n+1)) :
    f (GSTOwnerPrimeJetCollision.jet (R := ℚ) n j x i) =
      GSTOwnerPrimeJetCollision.jet (R := ℚ) n j (f x) i := by
  induction j generalizing i with
  | zero =>
    by_cases hi : i = 0
    · subst i
      simp [GSTOwnerPrimeJetCollision.jet,GSTOwnerPrimeJetCollision.headPacket]
    · simp [GSTOwnerPrimeJetCollision.jet,GSTOwnerPrimeJetCollision.headPacket,
        Pi.single_eq_of_ne hi]
  | succ j ih =>
    rw [GSTOwnerPrimeJetCollision.jet_succ,GSTOwnerPrimeJetCollision.jet_succ,
      GSTOwnerPrimeJetCollision.delta_apply,GSTOwnerPrimeJetCollision.delta_apply,
      map_sub,ih,ih]

/-- Positive jets on a primitive root class are themselves actual
primitive Hodge packets, given the geometric chamber identity. -/
theorem primitive_jet (n j s : ℕ)
    (K : Module.End ℚ V) (L : Module.End ℚ W)
    (E : (Fin (n+1) → V) →ₗ[ℚ] W) (B : V →ₗ[ℚ] W)
    (hfold : ∀ w, L (E w) = E (pw (n+1) K w) + B (∑ i, w i))
    (x : V) (hx : (K^s) x = 0) :
    (L^s) (E (GSTOwnerPrimeJetCollision.jet (R := ℚ) n (j+1) x)) = 0 := by
  apply primitive_of_zero_charge_packet (n+1) K L E B hfold
    _ (GSTOwnerPrimeJetCollision.positive_jet_charge_zero n j x) s
  intro i
  rw [map_jet,hx,map_zero,Pi.zero_apply]

/-- Insert a distinguished balancing address with total charge zero.
No division by cardinality is involved. -/
def signedPacket (n : ℕ) : (Fin n → V) →ₗ[ℚ] (Fin (n+1) → V) where
  toFun x := Fin.cases (-∑ i, x i) x
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Finset.sum_add_distrib,add_comm]
    · rfl
  map_smul' a x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Finset.smul_sum]
    · rfl

@[simp] theorem signedPacket_head (n : ℕ) (x : Fin n → V) :
    signedPacket n x 0 = -∑ i, x i := rfl

@[simp] theorem signedPacket_tail (n : ℕ) (x : Fin n → V) (i : Fin n) :
    signedPacket n x i.succ = x i := rfl

theorem signedPacket_zero_charge (n : ℕ) (x : Fin n → V) :
    ∑ i, signedPacket n x i = 0 := by
  rw [Fin.sum_univ_succ,signedPacket_head]
  simp

def scalarPacket (n : ℕ) (x : V) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → V) :=
  LinearMap.pi fun i => (LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ) x).comp
    (LinearMap.proj i)

@[simp] theorem scalarPacket_apply (n : ℕ) (x : V) (u : Fin n → ℚ) (i : Fin n) :
    scalarPacket n x u i = u i • x := rfl

variable {A C : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup C] [Module ℚ C]
  {cl : A →ₗ[ℚ] V} {cc : C →ₗ[ℚ] W}

/-- General coordinate witness: many independently readable scalar
directions in an observed subspace give a sharp residual lower bound.
The observation need not admit a primitive-preserving readback. -/
theorem observed_coordinate_defect_lower_bound
    {I J : Type*} [Fintype I] [Fintype J]
    (P : PortChart J C W cl cc)
    (S : Submodule ℚ W) [FiniteDimensional ℚ S]
    (x : V) (hx : x ∉ LinearMap.range cl)
    (packet : (I → ℚ) →ₗ[ℚ] (J → V)) (idx : I → J)
    (hcoord : ∀ c i, packet c (idx i) = c i • x)
    (hS : ∀ c, P.enterBetti (packet c) ∈ S) :
    Fintype.card I ≤ Module.finrank ℚ (S ⧸ (LinearMap.range cc).comap S.subtype) := by
  let F : (I → ℚ) →ₗ[ℚ] W := P.enterBetti.comp packet
  let U : Submodule ℚ S := (LinearMap.range cc).comap S.subtype
  let G : (I → ℚ) →ₗ[ℚ] S ⧸ U :=
    U.mkQ.comp (F.codRestrict S hS)
  have hker : ∀ c, G c = 0 → c = 0 := by
    intro c hc
    have hmember : F.codRestrict S hS c ∈ U :=
      (Submodule.Quotient.mk_eq_zero U).mp hc
    have hmember' : P.enterBetti (packet c) ∈ LinearMap.range cc := hmember
    have hall := (P.deposit_source_iff _).mp hmember'
    funext i
    by_contra hci
    have hi : c i • x ∈ LinearMap.range cl := by
      simpa only [hcoord] using hall (idx i)
    have hne : c i ≠ 0 := fun h => hci (by simpa using h)
    have hmul := (LinearMap.range cl).smul_mem (c i)⁻¹ hi
    have hh : x ∈ LinearMap.range cl := by
      simpa [smul_smul,inv_mul_cancel₀ hne] using hmul
    exact hx hh
  have hinj : Function.Injective G := by
    intro a b hab
    have hh : G (a-b)=0 := by rw [map_sub,hab,sub_self]
    exact sub_eq_zero.mp (hker _ hh)
  exact (by simpa [Module.finrank_pi] using
    (LinearMap.finrank_le_finrank_of_injective hinj))

/-- The rank test uses only the observed sector S (e.g. the primitive
grade of the actual chamber). If one primitive root class is missing,
all n independently signed directions survive in its native quotient.
S is not assumed to be preserved by the ordinary port readout. -/
theorem observed_signed_defect_lower_bound (n : ℕ)
    (P : PortChart (Fin (n+1)) C W cl cc)
    (S : Submodule ℚ W) [FiniteDimensional ℚ S]
    (x : V) (hx : x ∉ LinearMap.range cl)
    (hS : ∀ c : Fin n → ℚ,
      P.enterBetti (signedPacket n (scalarPacket n x c)) ∈ S) :
    n ≤ Module.finrank ℚ (S ⧸ (LinearMap.range cc).comap S.subtype) := by
  simpa using observed_coordinate_defect_lower_bound P S x hx
    ((signedPacket n).comp (scalarPacket n x)) Fin.succ
    (fun c i => by simp) hS

/-- A bound on ONLY the observed primitive sector, below the number
of independent signed directions, supplies every requested root
class for which the geometric signed embedding lands in that sector. -/
theorem source_of_small_primitive_defect (n : ℕ)
    (P : PortChart (Fin (n+1)) C W cl cc)
    (S : Submodule ℚ W) [FiniteDimensional ℚ S]
    (x : V)
    (hS : ∀ c : Fin n → ℚ,
      P.enterBetti (signedPacket n (scalarPacket n x c)) ∈ S)
    (hsmall : Module.finrank ℚ (S ⧸ (LinearMap.range cc).comap S.subtype) < n) :
    ∃ z : A, cl z = x := by
  by_contra hn
  have hx : x ∉ LinearMap.range cl := hn
  exact (not_lt_of_ge (observed_signed_defect_lower_bound n P S x hx hS)) hsmall

section RelativeTrace

/-- Signed receipts with one balancing address in each quotient fiber,
not one balancing address across the entire chamber. -/
def groupedPacket (m n : ℕ) (x : V) :
    (Fin m × Fin n → ℚ) →ₗ[ℚ] (Fin m × Fin (n+1) → V) :=
  LinearMap.pi fun ij =>
    (LinearMap.proj ij.2).comp
      ((signedPacket n).comp ((scalarPacket n x).comp
        (LinearMap.pi fun k => LinearMap.proj (ij.1,k))))

@[simp] theorem groupedPacket_tail (m n : ℕ) (x : V)
    (c : Fin m × Fin n → ℚ) (i : Fin m) (j : Fin n) :
    groupedPacket m n x c (i,j.succ) = c (i,j) • x := by
  change signedPacket n (scalarPacket n x (fun k => c (i,k))) j.succ = _
  simp

theorem groupedPacket_fiber_zero (m n : ℕ) (x : V)
    (c : Fin m × Fin n → ℚ) (i : Fin m) :
    ∑ j : Fin (n+1), groupedPacket m n x c (i,j) = 0 := by
  change ∑ j : Fin (n+1),
    signedPacket n (scalarPacket n x (fun k => c (i,k))) j = 0
  exact signedPacket_zero_charge _ _

/-- If the observed sector is the primitive kernel of the actual
finite flat trace, its threshold is the number of independent
nonconstant coordinates in all fibers, not the total carrier rank. -/
theorem observed_grouped_defect_lower_bound (m n : ℕ)
    (P : PortChart (Fin m × Fin (n+1)) C W cl cc)
    (S : Submodule ℚ W) [FiniteDimensional ℚ S]
    (x : V) (hx : x ∉ LinearMap.range cl)
    (hS : ∀ c : Fin m × Fin n → ℚ,
      P.enterBetti (groupedPacket m n x c) ∈ S) :
    m*n ≤ Module.finrank ℚ (S ⧸ (LinearMap.range cc).comap S.subtype) := by
  simpa using observed_coordinate_defect_lower_bound P S x hx
    (groupedPacket m n x) (fun ij => (ij.1,ij.2.succ))
    (fun c ij => groupedPacket_tail m n x c ij.1 ij.2) hS

theorem source_of_small_relative_defect (m n : ℕ)
    (P : PortChart (Fin m × Fin (n+1)) C W cl cc)
    (S : Submodule ℚ W) [FiniteDimensional ℚ S]
    (x : V)
    (hS : ∀ c : Fin m × Fin n → ℚ,
      P.enterBetti (groupedPacket m n x c) ∈ S)
    (hsmall : Module.finrank ℚ (S ⧸ (LinearMap.range cc).comap S.subtype) < m*n) :
    ∃ z : A, cl z = x := by
  by_contra hn
  exact (not_lt_of_ge (observed_grouped_defect_lower_bound m n P S x hn hS)) hsmall

end RelativeTrace

section RootRetraction

/-- Pointwise maps transport the *same* root through a genuine
proper birational normalization return. -/
def coordinateMap {I M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (f : M →ₗ[ℚ] N) :
    (I → M) →ₗ[ℚ] (I → N) := LinearMap.pi fun i => f.comp (LinearMap.proj i)

@[simp] theorem coordinateMap_apply
    {I M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (f : M →ₗ[ℚ] N) (x : I → M) (i : I) :
    coordinateMap f x i = f (x i) := rfl

variable {A0 H0 : Type*} [AddCommGroup A0] [Module ℚ A0]
    [AddCommGroup H0] [Module ℚ H0]

/-- The root lift is not a new hypothesis of algebraic surjectivity.
For a proper birational morphism these fields are the native
pullback, pushforward, projection formula and cycle-class squares. -/
structure RootRetraction (cl0 : A0 →ₗ[ℚ] H0) (cl1 : A →ₗ[ℚ] V) where
  liftNative : A0 →ₗ[ℚ] A
  readNative : A →ₗ[ℚ] A0
  liftBetti : H0 →ₗ[ℚ] V
  readBetti : V →ₗ[ℚ] H0
  nativeReturn : ∀ z, readNative (liftNative z) = z
  bettiReturn : ∀ z, readBetti (liftBetti z) = z
  liftSquare : ∀ z, cl1 (liftNative z) = liftBetti (cl0 z)
  readSquare : ∀ z, cl0 (readNative z) = readBetti (cl1 z)

variable {cl0 : A0 →ₗ[ℚ] H0}

def reRoot {I : Type*} (R : RootRetraction cl0 cl)
    (P : PortChart I C W cl cc) : PortChart I C W cl0 cc where
  enterNative := P.enterNative.comp (coordinateMap R.liftNative)
  exitNative := (coordinateMap R.readNative).comp P.exitNative
  enterBetti := P.enterBetti.comp (coordinateMap R.liftBetti)
  exitBetti := (coordinateMap R.readBetti).comp P.exitBetti
  nativeReturn x := by
    change coordinateMap R.readNative (P.exitNative (P.enterNative
      (coordinateMap R.liftNative x))) = x
    rw [P.nativeReturn]
    funext i
    simp [R.nativeReturn]
  bettiReturn x := by
    change coordinateMap R.readBetti (P.exitBetti (P.enterBetti
      (coordinateMap R.liftBetti x))) = x
    rw [P.bettiReturn]
    funext i
    simp [R.bettiReturn]
  enterSquare x := by
    change cc (P.enterNative (coordinateMap R.liftNative x)) =
      P.enterBetti (coordinateMap R.liftBetti (packetClass cl0 x))
    rw [P.enterSquare]
    congr 1
    funext i
    simp [R.liftSquare]
  exitSquare z := by
    change packetClass cl0 (coordinateMap R.readNative (P.exitNative z)) =
      coordinateMap R.readBetti (P.exitBetti (cc z))
    funext i
    simp [R.readSquare,← P.exitSquare]

/-- Any actual cycle on the compressed chart returns the original
root target, once its one lifted read matches. -/
theorem source_of_lifted_read {I : Type*} [Fintype I] (R : RootRetraction cl0 cl)
    (P : PortChart I C W cl cc) (z : C) (i : I) (x : H0)
    (h : P.exitBetti (cc z) i = R.liftBetti x) :
    ∃ a : A0, cl0 a = x := by
  apply (reRoot R P).source_of_read z i x
  change R.readBetti (P.exitBetti (cc z) i) = x
  rw [h,R.bettiReturn]

end RootRetraction

/-- The stronger full-address primitive law when the common
ambient Gysin kills every iterate of the aggregate. -/
theorem primitive_transport_of_gysin_kernel (m : ℕ)
    (K : Module.End ℚ V) (L : Module.End ℚ W)
    (E : (Fin m → V) →ₗ[ℚ] W) (B : V →ₗ[ℚ] W)
    (hfold : ∀ w, L (E w) = E (pw m K w) + B (∑ i, w i))
    (w : Fin m → V)
    (hker : ∀ j : ℕ, B ((K^j) (∑ i, w i)) = 0) (s : ℕ) :
    (L^s) (E w) = E (((pw m K)^s) w) := by
  have hzero : ∀ j : ℕ, B (∑ i, ((pw m K)^j) w i) = 0 := by
    intro j
    simp_rw [pw_pow_apply]
    rw [← map_sum,hker]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ',Module.End.mul_apply,ih,hfold,hzero,add_zero,
      pow_succ',Module.End.mul_apply]

section LogWave

variable {A V B W : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup W] [Module ℚ W]

/-- A matching terminal residue suffices; there is no requirement
that any other component of the higher cycle be prescribed. -/
theorem source_of_terminal_log_residue (n j : ℕ) (hj : j < n+1)
    (cl : A →ₗ[ℚ] V) (reg : B →ₗ[ℚ] W)
    (ba : B →ₗ[ℚ] (Fin (n+1) → A))
    (bt : W →ₗ[ℚ] (Fin (n+1) → V))
    (hsq : ∀ z i, cl (ba z i) = bt (reg z) i)
    (x : V) (z : B) (h : bt (reg z) ⟨j,hj⟩ = x) :
    ∃ a, cl a = x :=
  ⟨ba z ⟨j,hj⟩, (hsq z ⟨j,hj⟩).trans h⟩

/-- Ordinary higher Betti image iff root source for one nonwrapped
logarithmic wave: injectivity is on actual Tate vectors, and
balanced native tuples lift by explicit higher products.
The two facts are separately justified by localization in the note. -/
theorem ordinary_log_jet_source_iff (n j : ℕ) (hj : j+1 < n+1)
    (cl : A →ₗ[ℚ] V) (reg : B →ₗ[ℚ] W)
    (ba : B →ₗ[ℚ] (Fin (n+1) → A))
    (bt : W →ₗ[ℚ] (Fin (n+1) → V))
    (hsq : ∀ z i, cl (ba z i) = bt (reg z) i)
    (hinj : Function.Injective bt)
    (hbal : ∀ a : Fin (n+1) → A, (∑ i, a i) = 0 → ∃ z, ba z = a)
    (x : V) (g : W)
    (hg : bt g = GSTOwnerPrimeJetCollision.jet (R := ℚ) n (j+1) x) :
    (∃ z, reg z = g) ↔ ∃ a, cl a = x := by
  constructor
  · rintro ⟨z,hz⟩
    apply source_of_terminal_log_residue n (j+1) hj cl reg ba bt hsq x z
    rw [hz,hg,GSTOwnerPrimeJetCollision.jet_unit_receipt]
  · rintro ⟨a,ha⟩
    obtain ⟨z,hz⟩ := hbal (GSTOwnerPrimeJetCollision.jet (R := ℚ) n (j+1) a)
      (GSTOwnerPrimeJetCollision.positive_jet_charge_zero n j a)
    refine ⟨z,hinj ?_⟩
    funext i
    rw [← hsq,hz,hg, map_jet,ha]

end LogWave

/-- A single ordinary higher cycle can serve the whole residual
sector. Only its selected terminal residue columns are required,
not every address or the full Betti class of the proposed wave. -/
theorem source_of_one_modular_log_batch
    {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B]
    (ell c r : ℕ) [Fact ell.Prime] (cl : A →ₗ[ℚ] (Fin c → ℚ))
    (boundary : B →ₗ[ℚ] (Fin r → A)) (z : B)
    (address : Fin c → Fin r) (M : Matrix (Fin c) (Fin c) ℤ)
    (hcl : ∀ i j, cl (boundary z (address j)) i = (M i j : ℚ))
    (hdiag : ∀ i, (M i i : ZMod ell) = 1)
    (htri : ∀ i j, j < i → (M i j : ZMod ell) = 0) :
    Function.Surjective cl :=
  GSTOwnerPrimeNativeBatch.source_of_modular_triangular_reads ell c cl
    (fun j => boundary z (address j)) M hcl hdiag htri

/-- Two compatible geometric read systems produce an increasing
absolute-mass reserve. Any uniformly bounded such reserve has
zero nonnegative persistent unit contribution. -/
theorem bounded_permanent_mass_forces_zero (M U : ℕ → ℚ)
    (hU : Monotone U) (hn : ∀ a, 0 ≤ U a)
    (hstep : ∀ a, M a + U a ≤ M (a+1))
    (B : ℚ) (hbound : ∀ a, M a ≤ B) : ∀ a, U a = 0 := by
  intro a
  have hlin : ∀ k : ℕ, M a + (k : ℚ) * U a ≤ M (a+k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmono : U a ≤ U (a+k) := hU (by omega)
      have hs := hstep (a+k)
      push_cast
      rw [Nat.add_succ]
      linarith
  by_contra hne
  have hpos : 0 < U a := lt_of_le_of_ne (hn a) (Ne.symm hne)
  obtain ⟨k,hk⟩ := exists_nat_gt ((B-M a)/U a)
  have hh : B-M a < (k : ℚ) * U a := (div_lt_iff₀ hpos).mp hk
  have hb := hbound (a+k)
  have hs := hlin k
  linarith

#print axioms bounded_permanent_mass_forces_zero
#print axioms primitive_transport_of_gysin_kernel
#print axioms source_of_terminal_log_residue
#print axioms ordinary_log_jet_source_iff
#print axioms source_of_one_modular_log_batch
#print axioms observed_coordinate_defect_lower_bound
#print axioms observed_grouped_defect_lower_bound
#print axioms source_of_small_relative_defect
#print axioms reRoot
#print axioms source_of_lifted_read
#print axioms primitive_transport_iterate
#print axioms primitive_of_zero_charge_packet
#print axioms map_jet
#print axioms primitive_jet
#print axioms observed_signed_defect_lower_bound
#print axioms source_of_small_primitive_defect
end GSTOwnerCompressedPrimitiveChamber
