import GSTSOriginalWord
import GSTClassicalHodgeAtomicAnnihilator

/-!
Fuse coupled rank-one D-folds. Each new fold can act on every earlier
pulse. The inner tests concern the separate incoming reads on the raw
outputs. No orbit minor of the assembled word is supplied.
-/
noncomputable section
namespace GSTSConstructionField.QuantaFlux.Fusion
open GSTPermanentDivision.S.Global
open scoped BigOperators
set_option maxHeartbeats 3000000

variable {H : Type*} [AddCommGroup H] [Module ℚ H]

def budget (n : ℕ) := (∑ i : Fin n, i.val) + 1

/-- Start at one copy. If every positive repetition on the finite grid
failed, DOT's shifted wave would also vanish at zero copies. -/
theorem positive_step {n : ℕ} (z : H) (q : Fin n → H →ₗ[ℚ] ℚ)
    (A B : Module.End ℚ H) (h : receipt z q A ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ budget n ∧ receipt z q (A + (k : ℚ) • B) ≠ 0 := by
  classical
  by_contra no
  have hb := shifted (receipt_bound z q) (A+B)
  have kill : receipt z q (-B + (A+B)) = 0 := by
    refine grid hb {B} ?_ (-B) (Submodule.neg_mem _ (Submodule.subset_span rfl))
    intro w len good
    have eq : w.sum = (w.length : ℚ) • B := by
      clear len
      induction w with
      | nil => simp
      | cons a w ih =>
        have ha : a = B := good a (by simp)
        have hw := ih (fun v hv => good v (List.mem_cons_of_mem _ hv))
        rw [List.sum_cons,ha,hw,List.length_cons,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_comm]
    have atK : receipt z q (A + ((w.length+1 : ℕ) : ℚ) • B) = 0 :=
      Classical.byContradiction fun hn => no
        ⟨w.length+1,Nat.succ_pos _,Nat.succ_le_succ len,hn⟩
    rw [eq,add_left_comm]
    simpa only [Nat.cast_add,Nat.cast_one,add_smul,one_smul] using atK
  apply h
  simpa only [add_left_comm (-B) A B,neg_add_cancel,add_zero] using kill

variable (z : H) (v : ℕ → H) (f : ℕ → H →ₗ[ℚ] ℚ)

def letter (i : ℕ) : Module.End ℚ H := (f i).smulRight (v i)

def fuse (w : ℕ → ℕ) (n : ℕ) : Module.End ℚ H :=
  ∑ i : Fin n, (w i.val : ℚ) • letter v f i.val

def raw (i : ℕ) : H :=
  match i with
  | 0 => z
  | j+1 => v j

def table {n : ℕ} (q : Fin n → H →ₗ[ℚ] ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => q i (raw z v j.val)

def probes (n : ℕ) : Fin n → H →ₗ[ℚ] ℚ := fun i => f i.val

/-- Each column after the seed is expressed through the previous pulse.
The leading row of the coefficient matrix is exactly (1,0,...,0). -/
def coeff (w : ℕ → ℕ) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  Matrix.of fun i j => Fin.cases (if i = 0 then 1 else 0)
    (fun k : Fin n => Fin.cases 0 (fun l : Fin n =>
      (w l.val : ℚ) * f l.val ((fuse v f w n)^[k.val] z)) i) j

theorem factor {n : ℕ} (q : Fin (n+1) → H →ₗ[ℚ] ℚ) (w : ℕ → ℕ) :
    Matrix.of (fun i j : Fin (n+1) => q i ((fuse v f w n)^[j.val] z)) =
      table z v q * coeff z v f w n := by
  ext i j
  rw [Matrix.mul_apply]
  cases j using Fin.cases with
  | zero =>
    simp [coeff,table,raw]
  | succ j =>
    rw [Fin.sum_univ_succ]
    simp only [Matrix.of_apply,coeff,table,Fin.cases_succ,Fin.cases_zero,
      mul_zero,zero_add,Fin.val_succ,raw,Function.iterate_succ_apply']
    unfold fuse
    rw [LinearMap.sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro l hl
    simp only [letter,LinearMap.smul_apply,LinearMap.smulRight_apply,map_smul,
      smul_eq_mul]
    ring

theorem coeff_det (w : ℕ → ℕ) (n : ℕ) :
    (coeff z v f w n).det = (∏ i : Fin n, (w i.val : ℚ)) *
      receipt z (probes f n) (fuse v f w n) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp only [coeff,Matrix.of_apply,Fin.cases_zero,Fin.cases_succ,
    if_true,Fin.val_zero,pow_zero,one_mul,mul_zero,zero_mul,
    Finset.sum_const_zero,add_zero,Fin.succ_zero_eq_one,Fin.zero_succAbove]
  unfold receipt probes
  exact Matrix.det_mul_column (fun i : Fin n => (w i.val : ℚ))
    (Matrix.of fun i j : Fin n => f i.val ((fuse v f w n)^[j.val] z))

theorem transfer {n : ℕ} (q : Fin (n+1) → H →ₗ[ℚ] ℚ) (w : ℕ → ℕ) :
    receipt z q (fuse v f w n) = (table z v q).det *
      ((∏ i : Fin n, (w i.val : ℚ)) * receipt z (probes f n) (fuse v f w n)) := by
  change (Matrix.of fun i j : Fin (n+1) => q i ((fuse v f w n)^[j.val] z)).det = _
  rw [factor,Matrix.det_mul,coeff_det]

theorem fuse_succ (w : ℕ → ℕ) (n : ℕ) :
    fuse v f w (n+1) = fuse v f w n + (w n : ℚ) • letter v f n := by
  unfold fuse
  rw [Fin.sum_univ_castSucc]
  rfl

def weights (n : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ i < n, 0 < w i ∧ w i ≤ budget (i+1)

theorem nonzero {n : ℕ} {w : ℕ → ℕ} (hw : weights n w) :
    (∏ i : Fin n, (w i.val : ℚ)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hw i.val i.isLt).1)

/-- Only incoming measurements of the seed and previous outputs occur
in the hypothesis. A new positive multiplicity keeps the earlier ones. -/
theorem construct (n : ℕ)
    (live : ∀ m : ℕ, 0 < m → m ≤ n → (table z v (probes f m)).det ≠ 0) :
    ∃ w, weights n w ∧ receipt z (probes f n) (fuse v f w n) ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,fun i hi => False.elim (Nat.not_lt_zero _ hi),?_⟩
    simp [receipt]
  | succ n ih =>
    obtain ⟨w,hw,ok⟩ := ih (fun m hm le => live m hm (Nat.le_succ_of_le le))
    have keep : receipt z (probes f (n+1)) (fuse v f w n) ≠ 0 := by
      rw [transfer]
      exact mul_ne_zero (live _ (Nat.succ_pos _) le_rfl) (mul_ne_zero (nonzero hw) ok)
    obtain ⟨k,hk,b,safe⟩ := positive_step z _ _ (letter v f n) keep
    let u := fun i => if i = n then k else w i
    have same : fuse v f u n = fuse v f w n := by
      unfold fuse
      apply Finset.sum_congr rfl
      intro i _
      simp only [u,if_neg (Nat.ne_of_lt i.isLt)]
    refine ⟨u,?_,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
      · simpa only [u,if_neg (Nat.ne_of_lt h)] using hw i h
      · subst i
        simpa only [u,if_true] using And.intro hk b
    · rw [fuse_succ,same,show u n = k by simp [u]]
      exact safe

/-- A common word, fixed for all final readouts. -/
theorem one_fold (n : ℕ)
    (live : ∀ m : ℕ, 0 < m → m ≤ n → (table z v (probes f m)).det ≠ 0) :
    ∃ w, weights n w ∧ ∀ q : Fin (n+1) → H →ₗ[ℚ] ℚ,
      receipt z q (fuse v f w n) ≠ 0 ↔ (table z v q).det ≠ 0 := by
  obtain ⟨w,hw,hit⟩ := construct z v f n live
  refine ⟨w,hw,fun q => ?_⟩
  rw [transfer]
  exact ⟨fun h e => h (by rw [e,zero_mul]),
    fun h => mul_ne_zero h (mul_ne_zero (nonzero hw) hit)⟩

#print axioms positive_step
#print axioms transfer
#print axioms construct
#print axioms one_fold

/-- No final read or basis assumption. Every raw output belongs to
the orbit of the same fused operator. -/
theorem recovery (n : ℕ) (w : ℕ → ℕ) (hw : weights n w)
    (ok : receipt z (probes f n) (fuse v f w n) ≠ 0)
    (q : H →ₗ[ℚ] ℚ)
    (silent : ∀ j : Fin (n+1), q ((fuse v f w n)^[j.val] z) = 0) :
    ∀ i ≤ n, q (raw z v i) = 0 := by
  let Q : Fin (n+1) → H →ₗ[ℚ] ℚ := fun _ => q
  let M := coeff z v f w n
  have hu : IsUnit M.det := by
    unfold M
    rw [coeff_det]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (nonzero hw) ok)
  have zero : table z v Q * M = 0 := by
    unfold M
    rw [← factor]
    ext i j
    exact silent j
  have clear : table z v Q = 0 := by
    calc
      _ = table z v Q * (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv M hu,Matrix.mul_one]
      _ = 0 := by rw [← Matrix.mul_assoc,zero,Matrix.zero_mul]
  intro i hi
  exact congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ => A 0 ⟨i,Nat.lt_succ_of_le hi⟩) clear

#print axioms recovery
end GSTSConstructionField.QuantaFlux.Fusion

namespace GSTSConstructionField.QuantaFlux.Fusion
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeAtomicAnnihilator
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTPermanentDivision.S

variable {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
local notation "E" => RationalSingularCohomology H.analytification (2*p)
local notation "U" => rationalHodgeSubspace (H.hodgeBigrading p)

theorem fuse_licensed (v : ℕ → E) (f : ℕ → E →ₗ[ℚ] ℚ) (w : ℕ → ℕ)
    (n : ℕ) (h : ∀ i < n, licensed H p (letter v f i)) :
    licensed H p (fuse v f w n) := by
  induction n with
  | zero => simpa [fuse] using licensed_zero H p
  | succ n ih =>
    rw [fuse_succ]
    exact licensed_join H p _ _ (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self _)) _

/-- The same original seed, and only the licensed operators, joined with
positive integer multiplicities. All outputs occur in the span of the
first n+1 actual iterates, even when individual links disturb the past. -/
theorem recover_on_X (a : codimensionCycles V.X p) (ha : H.cycleClass p a ∈ U)
    (v : ℕ → E) (f : ℕ → E →ₗ[ℚ] ℚ) (n : ℕ)
    (auth : ∀ i < n, licensed H p (letter v f i))
    (live : ∀ m : ℕ, 0 < m → m ≤ n →
      (table (H.cycleClass p a) v (probes f m)).det ≠ 0) :
    ∃ (C : RealizedCorrespondenceKrylovCertificate V H p) (w : ℕ → ℕ),
      C.seedCycle = a ∧ weights n w ∧
      (realizedWordPair C.word).cohomologyOperator = fuse v f w n ∧
      ∀ i ≤ n, raw (H.cycleClass p a) v i ∈
        Submodule.span ℚ (Set.range (fun j : Fin (n+1) => (C.hodgeOrbit j.val).val)) := by
  obtain ⟨w,hw,ok⟩ := construct (H.cycleClass p a) v f n live
  obtain ⟨⟨W,hW⟩,keep⟩ := fuse_licensed H p v f w n auth
  let C : RealizedCorrespondenceKrylovCertificate V H p :=
    ⟨W,fun x => by rw [hW]; exact keep _ x.property,a,ha⟩
  refine ⟨C,w,rfl,hw,hW,?_⟩
  have tick (j : ℕ) : (C.hodgeOrbit j).val = (fuse v f w n)^[j] (H.cycleClass p a) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',← ih,← hW]
      rfl
  intro i hi
  by_contra miss
  obtain ⟨q,blind,see⟩ := exists_linearFunctional_separating_submodule _ _ miss
  apply see
  refine recovery (H.cycleClass p a) v f n w hw ok q ?_ i hi
  intro j
  rw [← tick]
  exact blind _ (Submodule.subset_span ⟨j,rfl⟩)

#print axioms recover_on_X
end GSTSConstructionField.QuantaFlux.Fusion
fix('FundamentalClassWeightOne',[],{321:'    ((pointCycleProgram p cl).response (fun _ => ()) 1).2'})
fix('C1FinitenessOwnerRoute',[
('      (Z : ∀ q : ℕ, codimensionCycles (GSTQuadricWorld.quadricWorld m).X q),','      ∀ (Z : ∀ q : ℕ, codimensionCycles (GSTQuadricWorld.quadricWorld m).X q),'),
('      (Z_A Z_B : codimensionCycles (GSTQuadricWorld.quadricWorld m).X m),','      ∀ (Z_A Z_B : codimensionCycles (GSTQuadricWorld.quadricWorld m).X m),'),
('  infer_instance\n\n\n\n\n/-- **THE CONVERSION','  infer_instance\n\n/-- **THE CONVERSION')],{
184:'    inferInstance',194:'  change FiniteDimensional ℚ (Fin (chartShape k).holes → ℚ)\n  infer_instance',195:'',196:'',197:'',
351:'      (RationalSingularCohomology GSTTwelvePointHodgeData.twelvePointHodgeData.analytification (2 * 0)) :=',
396:'      (RationalSingularCohomology (GSTFinitePointHodgeData.finitePointHodgeData N).analytification (2 * 0)) :=',
408:'    exact GSTFinitePointHodgeData.zeroFiber_eq_top N'})
