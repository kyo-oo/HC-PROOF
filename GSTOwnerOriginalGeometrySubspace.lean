import GSTPersistentDFoldGraphCore
import GSTOwnerExoticNavigation
import GSTOwnerGradedDefectAmplification
import GSTNativeCodimensionCyclePresentation
import GSTVandermondeKrylov
import GSTOwnerPrimeJetCollision
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Original geometry subspace of GST

The root never changes. A finite geometric chart has independent deposits and
reads (the accompanying geometric derivation constructs these via projective
bundles over the actual X). Every rectangular cardinal matrix, including
navigation and wave collisions, is compiled between actual chart modules.

This is the linear/cycle-class part. The geometric realization over a
projective scheme is supplied by the separate proof record, not an axiom of
this module. No target-to-cycle choice is contained in the chart.
-/
noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators Matrix
namespace GSTOwnerOriginalGeometrySubspace

open GSTPersistentDFold

variable {A H : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup H] [Module ℚ H]

/-- The coordinate observation of the same genuine root cycle map. -/
def packetClass {I : Type*} (cl : A →ₗ[ℚ] H) : (I → A) →ₗ[ℚ] (I → H) :=
  LinearMap.pi fun i => cl.comp (LinearMap.proj i)

@[simp] theorem packetClass_apply {I : Type*} (cl : A →ₗ[ℚ] H)
    (x : I → A) (i : I) : packetClass cl x i = cl (x i) := rfl

/-- Actual finite chart. A and H refer to the SAME chosen original geometry.
Carrier native and Hodge maps have independent domains but commute with
cycle class. No surjectivity of cl is requested. -/
structure PortChart (I C K : Type*) [AddCommGroup C] [Module ℚ C]
    [AddCommGroup K] [Module ℚ K] (cl : A →ₗ[ℚ] H) (cc : C →ₗ[ℚ] K) where
  enterNative : (I → A) →ₗ[ℚ] C
  exitNative : C →ₗ[ℚ] (I → A)
  enterBetti : (I → H) →ₗ[ℚ] K
  exitBetti : K →ₗ[ℚ] (I → H)
  nativeReturn : ∀ x, exitNative (enterNative x) = x
  bettiReturn : ∀ x, exitBetti (enterBetti x) = x
  enterSquare : ∀ x, cc (enterNative x) = enterBetti (packetClass cl x)
  exitSquare : ∀ z, packetClass cl (exitNative z) = exitBetti (cc z)

section MatrixCompiler
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Rectangular rational GST operation on finite cardinal addresses,
acting identically on the root value at each address. -/
def packetAct (M : Matrix J I ℚ) : (I → V) →ₗ[ℚ] (J → V) where
  toFun x j := ∑ i, M j i • x i
  map_add' x y := by
    funext j
    simp [smul_add,Finset.sum_add_distrib]
  map_smul' q x := by
    funext j
    simp [Finset.smul_sum,smul_comm (M _ _) q]

@[simp] theorem packetAct_apply (M : Matrix J I ℚ) (x : I → V) (j : J) :
    packetAct M x j = ∑ i, M j i • x i := rfl

theorem packetAct_natural (cl : A →ₗ[ℚ] H) (M : Matrix J I ℚ) (x : I → A) :
    packetClass cl (packetAct M x) = packetAct M (packetClass cl x) := by
  funext j
  simp [map_sum]

theorem packetAct_comp (N : Matrix L J ℚ) (M : Matrix J I ℚ) (x : I → V) :
    packetAct N (packetAct M x) = packetAct (N*M) x := by
  funext l
  simp only [packetAct_apply,Matrix.mul_apply,Finset.smul_sum,smul_smul,Finset.sum_smul]
  exact Finset.sum_comm

theorem packetAct_one [DecidableEq I] (x : I → V) :
    packetAct (1 : Matrix I I ℚ) x = x := by
  funext i
  rw [packetAct_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · simp

end MatrixCompiler

section CentralFold
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Forward/backward physical fold on the central anti-diagonal of
the two geometric projective slots. No wrap at either boundary. -/
def forward (n : ℕ) : Module.End ℚ (Fin (n+1) → V) where
  toFun x i := if h : 0 < i.val then x ⟨i.val-1,by omega⟩ else 0
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' q x := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply]
    split_ifs <;> simp

def backward (n : ℕ) : Module.End ℚ (Fin (n+1) → V) where
  toFun x i := if h : i.val < n then x ⟨i.val+1,by omega⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : i.val < n <;> simp [h]
  map_smul' q x := by
    funext i
    by_cases h : i.val < n <;> simp [h]

theorem forward_pow (n k : ℕ) (x : Fin (n+1) → V) (i : Fin (n+1)) :
    ((forward n)^k) x i = if h : k ≤ i.val then x ⟨i.val-k,by omega⟩ else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (if h : 0 < i.val then ((forward n)^k) x ⟨i.val-1,by omega⟩ else 0) = _
    by_cases hi : 0 < i.val
    · rw [dif_pos hi,ih]
      by_cases hk : k+1 ≤ i.val
      · rw [dif_pos (by omega : k ≤ i.val-1),dif_pos hk]
        congr 1
        apply Fin.ext
        change i.val-1-k=i.val-(k+1)
        omega
      · rw [dif_neg (by omega : ¬ k ≤ i.val-1),dif_neg hk]
    · rw [dif_neg hi,dif_neg (by omega : ¬ k+1 ≤ i.val)]

theorem backward_pow (n k : ℕ) (x : Fin (n+1) → V) (i : Fin (n+1)) :
    ((backward n)^k) x i = if h : i.val+k ≤ n then x ⟨i.val+k,by omega⟩ else 0 := by
  induction k generalizing i with
  | zero => simp only [pow_zero,Module.End.one_apply,Nat.add_zero,dif_pos (Nat.le_of_lt_succ i.isLt)]
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (if h : i.val < n then ((backward n)^k) x ⟨i.val+1,by omega⟩ else 0) = _
    by_cases hi : i.val < n
    · rw [dif_pos hi,ih]
      by_cases hk : i.val+(k+1) ≤ n
      · rw [dif_pos (by omega : i.val+1+k ≤ n),dif_pos hk]
        congr 1
        apply Fin.ext
        change i.val+1+k=i.val+(k+1)
        omega
      · rw [dif_neg (by omega : ¬ i.val+1+k ≤ n),dif_neg hk]
    · rw [dif_neg hi,dif_neg (by omega : ¬ i.val+(k+1) ≤ n)]

/-- The zero-port projector is a *word* of the physical folds, not a
coordinate oracle or a new hypothesis. -/
def bottom (n : ℕ) : Module.End ℚ (Fin (n+1) → V) :=
  1 - forward n * backward n

theorem bottom_apply (n : ℕ) (x : Fin (n+1) → V) (i : Fin (n+1)) :
    bottom n x i = if i=0 then x 0 else 0 := by
  change x i - (forward n (backward n x)) i = _
  by_cases hi : i=0
  · subst i
    change x 0 - (if h : 0 < (0 : Fin (n+1)).val then
      backward n x ⟨(0 : Fin (n+1)).val-1,by omega⟩ else 0) = _
    simp
  · have hp : 0 < i.val := by
      by_contra hh
      apply hi
      apply Fin.ext
      change i.val = 0
      omega
    have hb : i.val-1<n := by omega
    change x i - (if h : 0 < i.val then backward n x ⟨i.val-1,by omega⟩ else 0) = _
    rw [dif_pos hp,if_neg hi]
    change x i - (if h : i.val-1<n then x ⟨i.val-1+1,by omega⟩ else 0) = 0
    rw [dif_pos hb]
    have he : (⟨i.val-1+1,by omega⟩ : Fin (n+1)) = i := by
      apply Fin.ext
      change i.val-1+1=i.val
      omega
    rw [he,sub_self]

/-- All cardinal matrix units are explicit finite curvature words. -/
def unitWord (n : ℕ) (i j : Fin (n+1)) : Module.End ℚ (Fin (n+1) → V) :=
  (forward n)^i.val * bottom n * (backward n)^j.val

theorem unitWord_apply (n : ℕ) (i j l : Fin (n+1)) (x : Fin (n+1) → V) :
    unitWord n i j x l = if l=i then x j else 0 := by
  simp only [unitWord,Module.End.mul_apply,forward_pow,bottom_apply,backward_pow]
  by_cases hl : i.val ≤ l.val
  · rw [dif_pos hl]
    by_cases he : l=i
    · subst l
      have hj : ¬ n < j.val := by omega
      simp [hj]
    · have hn : (⟨l.val-i.val,by omega⟩ : Fin (n+1))≠0 := by
        intro h
        apply he
        apply Fin.ext
        have hv := congrArg Fin.val h
        simp at hv
        omega
      simp [hn,he]
  · have he : l≠i := fun h => hl (h ▸ le_rfl)
    simp [hl,he]

/-- One nonzero navigation constant can route every port. The two
folds realize the transport to that live port and back. -/
def navigation (n : ℕ) (κ : Fin (n+1) → ℚ) : Module.End ℚ (Fin (n+1) → V) where
  toFun x i := κ i • x i
  map_add' x y := by funext i; exact smul_add _ _ _
  map_smul' q x := by funext i; exact smul_comm _ _ _

theorem one_live_navigation (n : ℕ) (κ : Fin (n+1) → ℚ)
    (k i j : Fin (n+1)) (hk : κ k ≠ 0) (x : Fin (n+1) → V) :
    (κ k)⁻¹ • (unitWord n i k (navigation n κ (unitWord n k j x))) =
      unitWord n i j x := by
  funext l
  simp only [Pi.smul_apply,unitWord_apply,navigation,LinearMap.coe_mk,AddHom.coe_mk]
  by_cases he : l=i
  · simp [he,smul_smul,hk]
  · simp [he]

end CentralFold

section AllWeights

/-- The genuine projective slots have enough space for EVERY original
grade at one fixed auxiliary degree n+B. No weight-zero identification. -/
def portAddress (n B : ℕ) (p : Fin (n+1)) (j : Fin B) :
    Fin (n+B+1) × Fin (n+B+1) :=
  (⟨j.val,by omega⟩,⟨n+B-p.val-j.val,by omega⟩)

theorem port_address_grade (n B : ℕ) (p : Fin (n+1)) (j : Fin B) :
    p.val + (portAddress n B p j).1.val + (portAddress n B p j).2.val = n+B := by
  change p.val+j.val+(n+B-p.val-j.val)=n+B
  omega

theorem port_address_injective (n B : ℕ) :
    Function.Injective (fun x : Fin (n+1) × Fin B => portAddress n B x.1 x.2) := by
  intro a b h
  have hj : a.2.val=b.2.val := congrArg (fun z => z.1.val) h
  have hk : (portAddress n B a.1 a.2).2.val =
      (portAddress n B b.1 b.2).2.val := congrArg (fun z => z.2.val) h
  have ha := port_address_grade n B a.1 a.2
  have hb := port_address_grade n B b.1 b.2
  apply Prod.ext
  · apply Fin.ext
    change a.1.val + a.2.val + (portAddress n B a.1 a.2).2.val = n+B at ha
    change b.1.val + b.2.val + (portAddress n B b.1 b.2).2.val = n+B at hb
    omega
  · exact Fin.ext hj

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- One actual cycle packet, one actual fold, all heterogeneous source
letters. The letters need NOT be a basis or even independent. The
geometric application assigns different codimension ports. -/
theorem fold_packet_atom {n : ℕ} (Z : Fin n → V) (T : Module.End ℚ V)
    (lam : Fin n → ℚ) (hlam : Function.Injective lam)
    (hdiag : ∀ i, T (Z i)=lam i • Z i) (j : Fin n) :
    ∑ k : Fin n, GSTVandermondeKrylov.scaledAdjugateRow lam (fun _ => 1) j k •
      ((T^(k.val)) (∑ i, Z i)) = Z j := by
  classical
  have horbit : ∀ k : ℕ, (T^k) (∑ i, Z i) = ∑ i, lam i^k • Z i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',Module.End.mul_apply,ih,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,hdiag,smul_smul,pow_succ]
  simp_rw [horbit,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hc (i : Fin n) : ∑ k : Fin n,
      GSTVandermondeKrylov.scaledAdjugateRow lam (fun _ => 1) j k * lam i^k.val =
        if j=i then 1 else 0 := by
    simpa using GSTVandermondeKrylov.fin_coefficients lam
      (fun a b h => hlam h) (fun _ => 1) (fun _ => one_ne_zero) j i
  simp_rw [hc]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi.symm]
  · simp

end AllWeights

namespace PortChart
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {C K C' K' C'' K'' : Type*}
  [AddCommGroup C] [Module ℚ C] [AddCommGroup K] [Module ℚ K]
  [AddCommGroup C'] [Module ℚ C'] [AddCommGroup K'] [Module ℚ K']
  [AddCommGroup C''] [Module ℚ C''] [AddCommGroup K''] [Module ℚ K'']
  {cl : A →ₗ[ℚ] H} {cc : C →ₗ[ℚ] K}
  {cc' : C' →ₗ[ℚ] K'} {cc'' : C'' →ₗ[ℚ] K''}
  (P : PortChart I C K cl cc) (Q : PortChart J C' K' cl cc')
  (S : PortChart L C'' K'' cl cc'')

def compileNative (M : Matrix J I ℚ) : C →ₗ[ℚ] C' :=
  Q.enterNative.comp ((packetAct M).comp P.exitNative)

def compileBetti (M : Matrix J I ℚ) : K →ₗ[ℚ] K' :=
  Q.enterBetti.comp ((packetAct M).comp P.exitBetti)

@[simp] theorem compileNative_apply (M : Matrix J I ℚ) (z : C) :
    P.compileNative Q M z = Q.enterNative (packetAct M (P.exitNative z)) := rfl

@[simp] theorem compileBetti_apply (M : Matrix J I ℚ) (y : K) :
    P.compileBetti Q M y = Q.enterBetti (packetAct M (P.exitBetti y)) := rfl

theorem compile_native_square (M : Matrix J I ℚ) (z : C) :
    cc' (P.compileNative Q M z) = P.compileBetti Q M (cc z) := by
  rw [compileNative_apply,compileBetti_apply,Q.enterSquare,packetAct_natural,P.exitSquare]

theorem read_compile_native (M : Matrix J I ℚ) (z : C) :
    Q.exitNative (P.compileNative Q M z) = packetAct M (P.exitNative z) := by
  rw [compileNative_apply,Q.nativeReturn]

theorem read_compile_betti (M : Matrix J I ℚ) (y : K) :
    Q.exitBetti (P.compileBetti Q M y) = packetAct M (P.exitBetti y) := by
  rw [compileBetti_apply,Q.bettiReturn]

/-- Changes of emergent dimension are genuine coordinate-free rectangular
returns. Composition holds on the entire carrier, including outside
the deposited subspace. -/
theorem compile_native_comp (N : Matrix L J ℚ) (M : Matrix J I ℚ) (z : C) :
    Q.compileNative S N (P.compileNative Q M z) =
      P.compileNative S (N*M) z := by
  rw [compileNative_apply,P.read_compile_native Q,packetAct_comp,compileNative_apply]

theorem compile_betti_comp (N : Matrix L J ℚ) (M : Matrix J I ℚ) (y : K) :
    Q.compileBetti S N (P.compileBetti Q M y) =
      P.compileBetti S (N*M) y := by
  rw [compileBetti_apply,P.read_compile_betti Q,packetAct_comp,compileBetti_apply]

/-- The original-world subspace is the actual range of the deposit,
not the entire carrier. -/
def nativeSector : Submodule ℚ C := LinearMap.range P.enterNative

def bettiSector : Submodule ℚ K := LinearMap.range P.enterBetti

theorem native_projector [DecidableEq I] (z : C) :
    P.compileNative P (1 : Matrix I I ℚ) z = P.enterNative (P.exitNative z) := by
  rw [compileNative_apply,packetAct_one]

theorem betti_projector [DecidableEq I] (y : K) :
    P.compileBetti P (1 : Matrix I I ℚ) y = P.enterBetti (P.exitBetti y) := by
  rw [compileBetti_apply,packetAct_one]

theorem native_projector_idem [DecidableEq I] (z : C) :
    P.compileNative P 1 (P.compileNative P 1 z) = P.compileNative P 1 z := by
  rw [compile_native_comp,MulOneClass.one_mul]

/-- A carrier cycle with just the requested observed coordinate supplies
an actual original cycle. Other degrees/ports can be arbitrary. -/
theorem source_of_read (z : C) (i : I) (x : H)
    (h : P.exitBetti (cc z) i = x) : ∃ a : A, cl a = x := by
  refine ⟨P.exitNative z i,?_⟩
  have hh := congrFun (P.exitSquare z) i
  simpa [h] using hh

/-- Exact same-root preservation: a deposited packet is algebraic iff
all its original coordinates are algebraic. This checks that the
geometry connection itself does not silently declare source existence. -/
theorem deposit_source_iff (x : I → H) :
    P.enterBetti x ∈ LinearMap.range cc ↔ ∀ i, x i ∈ LinearMap.range cl := by
  constructor
  · rintro ⟨z,hz⟩ i
    have hread : P.exitBetti (cc z) i = x i := by rw [hz,P.bettiReturn]
    exact P.source_of_read z i (x i) hread
  · intro hx
    classical
    let a : I → A := fun i => Classical.choose (hx i)
    have ha : packetClass cl a = x := by
      funext i
      exact Classical.choose_spec (hx i)
    exact ⟨P.enterNative a,by rw [P.enterSquare,ha]⟩

/-- Geometric subspace constructed before choosing a target Hodge
vector: D-fold letters must already be actual native geometry. -/
def program {D R : Type*} (M : D → Matrix I I ℚ) (letter : D → R → (I → A)) :
    Program R D C K cc where
  nativeFold d := P.compileNative P (M d)
  bettiFold d := P.compileBetti P (M d)
  source d r := P.enterNative (letter d r)
  naturality d z := P.compile_native_square P (M d) z

theorem program_fold_stays_native {D R : Type*} (M : D → Matrix I I ℚ)
    (letter : D → R → (I → A)) (d : D) (z : C) :
    (P.program M letter).nativeFold d z ∈ P.nativeSector :=
  ⟨packetAct (M d) (P.exitNative z),rfl⟩

theorem program_read_step {D R : Type*} (M : D → Matrix I I ℚ)
    (letter : D → R → (I → A)) (d : D) (s : Sigma R) (u v : C) :
    P.exitNative ((P.program M letter).nativeStep d (s,u,v)).2.2 =
      packetAct (M d) (P.exitNative v) + P.exitNative u +
        Finsupp.linearCombination ℚ (letter d) s := by
  change P.exitNative (P.compileNative P (M d) v + u +
    Finsupp.linearCombination ℚ (fun r => P.enterNative (letter d r)) s) = _
  rw [map_add,map_add,P.read_compile_native P]
  congr 1
  -- finite support of the permanent reserve
  simp only [Finsupp.linearCombination_apply,Finsupp.sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,P.nativeReturn]

end PortChart

section QuotientWindow
variable {I J L V : Type*} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq L]
  [AddCommGroup V] [Module ℚ V]

/-- Algebraic graph push/pull on the exceptional slots of the
actual prime power quotient. No averaging or division here. -/
def compression (f : I → J) : Matrix J I ℚ := fun j i => if f i=j then 1 else 0
def expansion (f : I → J) : Matrix I J ℚ := fun i j => if f i=j then 1 else 0

theorem expansion_apply (f : I → J) (w : J → V) (i : I) :
    packetAct (expansion f) w i = w (f i) := by
  rw [packetAct_apply,Finset.sum_eq_single (f i)]
  · simp [expansion]
  · intro j _ hj
    simp [expansion,Ne.symm hj]
  · simp

theorem compression_apply (f : I → J) (w : I → V) (j : J) :
    packetAct (compression f) w j = ∑ i ∈ Finset.univ.filter (fun i => f i=j), w i := by
  simp [packetAct_apply,compression,Finset.sum_filter]

theorem compression_expansion (f : I → J) (w : J → V) (j : J) :
    packetAct (compression f) (packetAct (expansion f) w) j =
      ((Finset.univ.filter (fun i => f i=j)).card : ℚ) • w j := by
  rw [compression_apply]
  have hh : (∑ i ∈ Finset.univ.filter (fun i => f i=j),
      packetAct (expansion f) w i) =
      ∑ i ∈ Finset.univ.filter (fun i => f i=j), w j := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [expansion_apply,(Finset.mem_filter.mp hi).2]
  rw [hh,Finset.sum_const]
  exact (Nat.cast_smul_eq_nsmul ℚ _ _).symm

theorem compression_matrix_comp (f : I → J) (g : J → L) :
    compression g * compression f = compression (g ∘ f) := by
  ext l i
  rw [Matrix.mul_apply,Finset.sum_eq_single (f i)]
  · simp [compression,Function.comp_apply]
  · intro j _ hj
    simp [compression,Ne.symm hj]
  · simp

theorem expansion_matrix_comp (f : I → J) (g : J → L) :
    expansion f * expansion g = expansion (g ∘ f) := by
  ext i l
  rw [Matrix.mul_apply,Finset.sum_eq_single (f i)]
  · simp [expansion,Function.comp_apply]
  · intro j _ hj
    simp [expansion,Ne.symm hj]
  · simp

end QuotientWindow

section RationalChamber

/-- The exceptional length is fixed by the original geometric
dimension, not by how many prime-power addresses are used. -/
def exceptionalAddress (n r : ℕ) (i : Fin r) (p : Fin (n+1)) :
    Fin r × Fin (n+1) := (i,⟨n-p.val,by omega⟩)

theorem exceptional_address_grade (n r : ℕ) (i : Fin r) (p : Fin (n+1)) :
    p.val + (exceptionalAddress n r i p).2.val + 1 = n+1 := by
  simp [exceptionalAddress]; omega

theorem exceptional_address_injective (n r : ℕ) :
    Function.Injective (fun x : Fin r × Fin (n+1) =>
      exceptionalAddress n r x.1 x.2) := by
  intro a b h
  apply Prod.ext
  · have hh := congrArg (fun z : Fin r × Fin (n+1) => z.1) h
    simpa [exceptionalAddress] using hh
  · apply Fin.ext
    have hh := congrArg (fun z : Fin r × Fin (n+1) => z.2.val) h
    simp [exceptionalAddress] at hh
    omega

/-- For a constant-grade rational chart the coefficient is the
same at every original weight; a single strict budget closes all
weights simultaneously. The geometric blowup formula gives
the unweighted sum of these defects. -/
theorem all_weights_of_constant_grade (n r : ℕ) (D : Fin (n+1) → ℕ)
    (B : ℕ) (hbound : r * (∑ p, D p) ≤ B) (hsmall : B < r) :
    ∀ p, D p=0 := by
  intro p
  by_contra hn
  have hpos : 1 ≤ D p := Nat.one_le_iff_ne_zero.mpr hn
  have hsum : D p ≤ ∑ i, D i :=
    Finset.single_le_sum (f := D) (fun i _ => Nat.zero_le _) (Finset.mem_univ p)
  have hh : r * 1 ≤ r * (∑ i, D i) :=
    Nat.mul_le_mul_left _ (hpos.trans hsum)
  simp only [Nat.mul_one] at hh
  exact (not_lt_of_ge (hh.trans hbound)) hsmall

variable {C K : Type*}
  [AddCommGroup C] [Module ℚ C] [AddCommGroup K] [Module ℚ K]
  {cl : A →ₗ[ℚ] H} {cc : C →ₗ[ℚ] K}

/-- Native root return from the physical prime jet. Only the terminal
component of an actual carrier cycle needs to match; neither the
unobserved coordinates nor the rest of its class are constrained. -/
theorem source_of_physical_jet (n k : ℕ) (hk : k < n+1)
    (P : PortChart (Fin (n+1)) C K cl cc) (alpha : H) (z : C)
    (h : P.exitBetti (cc z) ⟨k,hk⟩ =
      GSTOwnerPrimeJetCollision.jet (R := ℚ) n k alpha ⟨k,hk⟩) :
    ∃ a : A, cl a = alpha := by
  apply P.source_of_read z ⟨k,hk⟩
  exact h.trans (GSTOwnerPrimeJetCollision.jet_unit_receipt n k hk alpha)

/-- Independent cardinal windows may move between completely different
chart carriers and ports without altering the original-X read. In
particular taking target k d to be the owner's decoded residue
address gives precisely the native input of WorldtraceSourceReturn. -/
theorem read_moving_chart_windows
    {D : Type*} (target : ℕ → D → H)
    {Ck Kk : ℕ → Type*}
    [∀ k, AddCommGroup (Ck k)] [∀ k, Module ℚ (Ck k)]
    [∀ k, AddCommGroup (Kk k)] [∀ k, Module ℚ (Kk k)]
    (cck : ∀ k, Ck k →ₗ[ℚ] Kk k)
    (P : ∀ k : ℕ, PortChart (Fin (k+1)) (Ck k) (Kk k) cl (cck k))
    (hw : ∀ k : ℕ, ∃ (z : Ck k) (i : Fin (k+1)) (d : D),
      (P k).exitBetti (cck k z) i = target k d) :
    ∀ k : ℕ, ∃ (y : A) (d : D), cl y = target k d := by
  intro k
  obtain ⟨z,i,d,hd⟩ := hw k
  obtain ⟨y,hy⟩ := (P k).source_of_read z i _ hd
  exact ⟨y,d,hy⟩

end RationalChamber

#print axioms compression_expansion
#print axioms compression_matrix_comp
#print axioms expansion_matrix_comp
#print axioms exceptional_address_injective
#print axioms all_weights_of_constant_grade
#print axioms source_of_physical_jet
#print axioms read_moving_chart_windows

#print axioms port_address_injective
#print axioms fold_packet_atom
#print axioms unitWord_apply
#print axioms one_live_navigation
#print axioms packetAct_comp
#print axioms PortChart.compile_native_comp
#print axioms PortChart.compile_native_square
#print axioms PortChart.deposit_source_iff
#print axioms PortChart.program_read_step
end GSTOwnerOriginalGeometrySubspace
