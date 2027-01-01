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
    Finset.sum_const_zero,add_zero]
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

namespace GSTSConstructionField.QuantaFlux.Fusion
section
set_option maxHeartbeats 4000000
variable {H : Type*} [AddCommGroup H] [Module ℚ H]
  (z : H) (v : ℕ → H) (f : ℕ → H →ₗ[ℚ] ℚ)

def prior (n : ℕ) : Submodule ℚ H :=
  Submodule.span ℚ {y | ∃ i < n, raw z v i = y}

theorem prior_mono {n m : ℕ} (h : n ≤ m) : prior z v n ≤ prior z v m := by
  apply Submodule.span_mono
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,lt_of_lt_of_le hi h,rfl⟩

theorem member {i m : ℕ} (h : i < m) : raw z v i ∈ prior z v m :=
  Submodule.subset_span ⟨i,h,rfl⟩

def controls (n : ℕ) : Prop :=
  ∀ b : Fin n → ℚ, ∃ y ∈ prior z v n, ∀ i : Fin n, f i.val y = b i

theorem incoming {n : ℕ} (h : controls z v f n) :
    (table z v (probes f n)).det ≠ 0 := by
  let D := table z v (probes f n)
  let R : H →ₗ[ℚ] (Fin n → ℚ) := LinearMap.pi (probes f n)
  have sub : prior z v n ≤ (LinearMap.range D.mulVecLin).comap R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change R (raw z v i) ∈ LinearMap.range D.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  have sur : Function.Surjective D.mulVec := by
    intro b
    obtain ⟨y,hy,eq⟩ := h b
    have e : R y = b := funext eq
    rw [← e]
    exact sub hy
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det D).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp sur))

/-- Cancel all previous incoming reads on the most recent output.
The difference is still native when the outputs are native. -/
theorem pivot {n : ℕ} (h : controls z v f n) (fresh : raw z v n ∉ prior z v n) :
    ∃ u ∈ prior z v (n+1), u ≠ 0 ∧ ∀ i < n, f i u = 0 := by
  obtain ⟨y,hy,eq⟩ := h (fun i => f i.val (raw z v n))
  refine ⟨raw z v n - y,Submodule.sub_mem _ (member z v (Nat.lt_succ_self _))
    (prior_mono z v (Nat.le_succ _) hy),?_,?_⟩
  · intro he
    exact fresh ((sub_eq_zero.mp he).symm ▸ hy)
  · intro i hi
    rw [map_sub]
    exact sub_eq_zero.mpr (eq ⟨i,hi⟩).symm

theorem extend_controls {n : ℕ} (h : controls z v f n)
    (u : H) (hu : u ∈ prior z v (n+1))
    (blind : ∀ i < n, f i u = 0) (live : f n u ≠ 0) :
    controls z v f (n+1) := by
  intro b
  obtain ⟨y,hy,eq⟩ := h (fun i => b i.castSucc)
  let c := (b (Fin.last n) - f n y) / f n u
  refine ⟨y + c • u,Submodule.add_mem _ (prior_mono z v (Nat.le_succ _) hy)
    (Submodule.smul_mem _ _ hu),?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change f n (y + c • u) = b (Fin.last n)
    rw [map_add,map_smul,smul_eq_mul,show c * f n u = b (Fin.last n) - f n y from
      div_mul_cancel₀ _ live]
    ring
  · change f j.val (y + c • u) = b j.castSucc
    rw [map_add,map_smul,blind j.val j.isLt,smul_zero,add_zero,eq j]

theorem prior_update {n m : ℕ} (h : m ≤ n+1) (b : H) :
    prior z (Function.update v n b) m = prior z v m := by
  have e (i : ℕ) (hi : i < m) : raw z (Function.update v n b) i = raw z v i := by
    cases i with
    | zero => rfl
    | succ j =>
      exact Function.update_of_ne (show j ≠ n by omega) b v
  unfold prior
  congr 1
  ext y
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,(e i hi).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,e i hi⟩

variable (L : Module.End ℚ H → Prop)

structure Train (n : ℕ) : Prop where
  letters : ∀ i < n, L (letter v f i)
  ready : ∀ m ≤ n, controls z v f m
  fresh : ∀ i ≤ n, raw z v i ∉ prior z v i

theorem append_fold {n : ℕ} (t : Train z v f L n)
    (u : H) (hu : u ∈ prior z v (n+1)) (silent : ∀ i < n, f i u = 0)
    (g : H →ₗ[ℚ] ℚ) (b : H) (auth : L (g.smulRight b))
    (hit : g.smulRight b u ∉ prior z v (n+1)) :
    Train z (Function.update v n b) (Function.update f n g) L (n+1) := by
  let V := Function.update v n b
  let F := Function.update f n g
  have fv (i : ℕ) (hi : i < n) : F i = f i :=
    Function.update_of_ne (Nat.ne_of_lt hi) _ _
  have vv (i : ℕ) (hi : i < n) : V i = v i :=
    Function.update_of_ne (Nat.ne_of_lt hi) _ _
  have same (m : ℕ) (hm : m ≤ n) : controls z V F m := by
    intro a
    obtain ⟨y,hy,eq⟩ := t.ready m hm a
    refine ⟨y,?_,fun i => ?_⟩
    · unfold V
      rw [prior_update z v (Nat.le_succ_of_le hm)]
      exact hy
    · rw [fv i.val (lt_of_lt_of_le i.isLt hm)]
      exact eq i
  have live : g u ≠ 0 := by
    intro e
    apply hit
    rw [LinearMap.smulRight_apply,e,zero_smul]
    exact Submodule.zero_mem _
  change Train z V F L (n+1)
  constructor
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
    · unfold letter
      rw [fv i lt,vv i lt]
      exact t.letters i lt
    · subst i
      simpa only [letter,F,V,Function.update_self] using auth
  · intro m hm
    rcases Nat.lt_or_eq_of_le hm with lt|eq
    · exact same m (Nat.le_of_lt_succ lt)
    · subst m
      refine extend_controls z V F (same n le_rfl) u ?_ ?_ ?_
      · unfold V
        rw [prior_update z v le_rfl]
        exact hu
      · intro i hi
        rw [fv i hi,silent i hi]
      · simpa only [F,Function.update_self] using live
  · intro i hi
    unfold V
    rw [prior_update z v hi]
    rcases Nat.lt_or_eq_of_le hi with lt|eq
    · have e : raw z (Function.update v n b) i = raw z v i := by
        cases i with
        | zero => rfl
        | succ j => exact vv j (by omega)
      rw [e]
      exact t.fresh i (Nat.le_of_lt_succ lt)
    · subst i
      intro hb
      have h : b ∈ prior z v (n+1) := by
        simpa only [raw,Function.update_self] using hb
      exact hit (Submodule.smul_mem _ (g u) h)

/-- Either the train reaches the requested length or one nonzero
pivot is trapped under every licensed rank-one action. -/
theorem grow_train (hz : z ≠ 0) (budget : ℕ) :
    ∃ (n : ℕ) (v : ℕ → H) (f : ℕ → H →ₗ[ℚ] ℚ),
      Train z v f L n ∧ (n = budget ∨
        ∃ u ∈ prior z v (n+1), u ≠ 0 ∧
          ∀ (g : H →ₗ[ℚ] ℚ) (b : H), L (g.smulRight b) →
            g.smulRight b u ∈ prior z v (n+1)) := by
  classical
  induction budget with
  | zero =>
    refine ⟨0,fun _ => 0,fun _ => 0,⟨by intros; omega,?_,?_⟩,Or.inl rfl⟩
    · intro m hm
      have : m = 0 := by omega
      subst m
      exact fun _ => ⟨0,Submodule.zero_mem _,fun i => Fin.elim0 i⟩
    · intro i hi
      have : i = 0 := by omega
      subst i
      simpa [raw,prior] using hz
  | succ k ih =>
    obtain ⟨n,V,F,t,stop⟩ := ih
    rcases stop with eq|done
    · subst k
      obtain ⟨u,hu,hn,hb⟩ := pivot z V F (t.ready n le_rfl) (t.fresh n le_rfl)
      by_cases stuck : ∀ (g : H →ₗ[ℚ] ℚ) (b : H), L (g.smulRight b) →
          g.smulRight b u ∈ prior z V (n+1)
      · exact ⟨n,V,F,t,Or.inr ⟨u,hu,hn,stuck⟩⟩
      push Not at stuck
      obtain ⟨g,b,auth,hit⟩ := stuck
      exact ⟨n+1,_,_,append_fold z V F L t u hu hb g b auth hit,Or.inl rfl⟩
    · exact ⟨n,V,F,t,Or.inr done⟩
end

section
/-- A return from the second output interferes with the first letter.
Both incoming reads see the seed. Unit repetition stalls at tick two. -/
def coupled (t : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0,0,0; 1,0,1; t,t,0]

def testVolume (t : ℚ) : ℚ :=
  let z : Fin 3 → ℚ := ![1,0,0]
  let u := (coupled t).mulVec z
  let y := (coupled t).mulVec u
  Matrix.det !![z 0, u 0, y 0; z 1, u 1, y 1; z 2, u 2, y 2]

theorem volume_formula (t : ℚ) : testVolume t = t * (1-t) := by
  simp [testVolume, coupled, Matrix.det_fin_three, Matrix.mulVec, dotProduct,Fin.sum_univ_succ]
  ring

theorem one_stalls_two_grows : testVolume 1 = 0 ∧ testVolume 2 = -2 := by
  rw [volume_formula,volume_formula]
  norm_num

#print axioms one_stalls_two_grows
end

section
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeAtomicAnnihilator
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTPermanentDivision.S
set_option maxHeartbeats 6000000
variable {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
local notation "E" => RationalSingularCohomology H.analytification (2*p)
local notation "U" => rationalHodgeSubspace (H.hodgeBigrading p)

/-- Starting at any live native Hodge seed, construct one common word
or a nonzero native cycle whose images under ALL licensed rank-one
operators are invisible to the same missing-class detector. -/
theorem word_or_native_trap [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (a : codimensionCycles V.X p) (ha : H.cycleClass p a ∈ U) (hz : H.cycleClass p a ≠ 0) :
    (∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.seedCycle = a ∧ C.IsKrylovCyclic) ∨
    ∃ (α : ClassicalHodgeFiber V H p) (q : E →ₗ[ℚ] ℚ) (b : codimensionCycles V.X p),
      q α.val ≠ 0 ∧ H.cycleClass p b ∈ U ∧ H.cycleClass p b ≠ 0 ∧
      q (H.cycleClass p b) = 0 ∧
      ∀ (g : E →ₗ[ℚ] ℚ) (y : E), licensed H p (g.smulRight y) →
        q (g.smulRight y (H.cycleClass p b)) = 0 := by
  classical
  let z := H.cycleClass p a
  obtain ⟨n,v,f,t,stop⟩ := grow_train z (licensed H p) hz (Module.finrank ℚ U + 1)
  obtain ⟨C,w,seed,_,_,inside⟩ :=
    recover_on_X H p a ha v f n t.letters (fun m _ hm => incoming z v f (t.ready m hm))
  by_cases ok : C.IsKrylovCyclic
  · exact Or.inl ⟨C,seed,ok⟩
  right
  let P := Submodule.span ℚ (Set.range (fun j => (C.hodgeOrbit j).val))
  have sub : prior z v (n+1) ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    refine (Submodule.span_mono ?_) (inside i (Nat.le_of_lt_succ hi))
    rintro _ ⟨j,rfl⟩
    exact ⟨j.val,rfl⟩
  have pin : P ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (C.hodgeOrbit j).property
  have cap (m : ℕ) (hm : m ≤ n) : m ≤ Module.finrank ℚ (prior z v m) := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have lt : prior z v m < prior z v (m+1) :=
        lt_of_le_not_ge (prior_mono z v (Nat.le_succ m))
          (fun back => t.fresh m (Nat.le_of_succ_le hm)
            (back (member z v (Nat.lt_succ_self m))))
      let _ : FiniteDimensional ℚ (prior z v (m+1)) :=
        Submodule.finiteDimensional_of_le
          ((prior_mono z v (Nat.le_succ_of_le hm)).trans (sub.trans pin))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hm))
        (Submodule.finrank_lt_finrank_of_lt lt))
  have bound : n ≤ Module.finrank ℚ U :=
    (cap n le_rfl).trans (Submodule.finrank_mono
      ((prior_mono z v (Nat.le_succ n)).trans (sub.trans pin)))
  obtain ⟨u,hu,nonzero,stuck⟩ := stop.resolve_left
    (Nat.ne_of_lt (Nat.lt_succ_of_le bound))
  have native : P ≤ LinearMap.range (H.cycleClass p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨C.nativeOrbit j,C.nativeOrbit_cycleClass j⟩
  obtain ⟨b,hb⟩ := native (sub hu)
  have missing : ∃ α : ClassicalHodgeFiber V H p, α.val ∉ P := by
    let R := Submodule.span ℚ (Set.range C.hodgeOrbit)
    have lift : P ≤ R.map (U).subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨C.hodgeOrbit j,Submodule.subset_span ⟨j,rfl⟩,rfl⟩
    by_contra none
    apply ok
    apply top_unique
    intro α _
    have he : α.val ∈ P := Classical.byContradiction fun h => none ⟨α,h⟩
    obtain ⟨y,hy,eq⟩ := lift he
    exact (show y = α from Subtype.ext eq) ▸ hy
  obtain ⟨α,out⟩ := missing
  obtain ⟨q,blind,see⟩ := exists_linearFunctional_separating_submodule P _ out
  refine ⟨α,q,b,see,?_⟩
  rw [hb]
  exact ⟨pin (sub hu),nonzero,blind _ (sub hu),
    fun g y auth => blind _ (sub (stuck g y auth))⟩

#print axioms word_or_native_trap

open GSTClassicalHodgeCycleOperatorNaturality

/-- If the detector still sees a native target, build an exact
square-zero transfer on both sides of the cycle-class map. -/
def transferPair (g : E →ₗ[ℚ] ℚ) (c : codimensionCycles V.X p) :
    CycleClassOperatorPair V H p where
  cycleOperator := (g.comp (H.cycleClass p)).smulRight c
  cohomologyOperator := g.smulRight (H.cycleClass p c)
  cycleClass_natural := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearMap.smulRight_apply,map_smul]


open GSTNativeCodimensionCyclePresentation GSTClassicalHodgeAtomicSpan

/-- Agreement on every native point can be extended to exact agreement
by a signed pair with zero native action. Only the pointwise license
permits this adjustment. It says nothing about canonical action off range. -/
theorem point_adjust (D : Module.End ℚ E)
    (W : RealizedCorrespondenceWord V H p)
    (R : RealizedFiniteClosedCorrespondence V H p)
    (matchOn : ∀ x : CodimensionPoint V.X p,
      (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
        D (H.cycleClass p (codimensionPointCycle V.X p x))) :
    ∃ W' : RealizedCorrespondenceWord V H p,
      (realizedWordPair W').cycleOperator = (realizedWordPair W).cycleOperator ∧
      (realizedWordPair W').cohomologyOperator = D := by
  let A := (realizedWordPair W).cohomologyOperator
  let S : RealizedFiniteClosedCorrespondence V H p :=
    ⟨R.geometry,R.cohomologyOperator + (D - A),by
      intro x
      rw [R.realizes_on_points x,LinearMap.add_apply,LinearMap.sub_apply]
      unfold A
      rw [matchOn x,sub_self,add_zero]⟩
  refine ⟨(1,S) :: (-1,R) :: W,?_,?_⟩
  · change (1 : ℚ) • R.operatorPair.cycleOperator +
      ((-1 : ℚ) • R.operatorPair.cycleOperator + (realizedWordPair W).cycleOperator) = _
    erw [← add_assoc,← add_smul,add_neg_cancel,zero_smul,zero_add]
  · change (1 : ℚ) • (R.cohomologyOperator + (D - A)) +
      ((-1 : ℚ) • R.cohomologyOperator + A) = D
    rw [one_smul,neg_one_smul]
    abel

/-- Any obstruction to a transfer acting nontrivially on native cycles
already has a witness on an actual codimension-p point for each word. -/
theorem point_gap (D : Module.End ℚ E) (b : codimensionCycles V.X p)
    (hit : D (H.cycleClass p b) ≠ 0)
    (absent : ∀ W : RealizedCorrespondenceWord V H p,
      (realizedWordPair W).cohomologyOperator ≠ D)
    (W : RealizedCorrespondenceWord V H p) :
    ∃ x : CodimensionPoint V.X p,
      (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) ≠
        D (H.cycleClass p (codimensionPointCycle V.X p x)) := by
  classical
  by_contra! h
  cases W with
  | nil =>
    have sub : LinearMap.range (H.cycleClass p) ≤ LinearMap.ker D := by
      rw [smoothProjective_cycleClass_range_eq_atomic_span V H p]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr (h x).symm
    exact hit (LinearMap.mem_ker.mp (sub ⟨b,rfl⟩))
  | cons a w =>
    obtain ⟨W',_,eq⟩ := point_adjust H p D (a :: w) a.2 h
    exact absent W' eq

#print axioms point_adjust
#print axioms point_gap

/-- Failure splits into a class outside the native range, or an
explicit square-zero map with no matching correspondence word. -/
theorem failure_split [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (a : codimensionCycles V.X p) (ha : H.cycleClass p a ∈ U) (hz : H.cycleClass p a ≠ 0)
    (fail : ¬ ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.seedCycle = a ∧ C.IsKrylovCyclic) :
    (∃ α : ClassicalHodgeFiber V H p, α.val ∉ LinearMap.range (H.cycleClass p)) ∨
    ∃ (b c : codimensionCycles V.X p) (g : E →ₗ[ℚ] ℚ),
      H.cycleClass p b ∈ U ∧ H.cycleClass p b ≠ 0 ∧
      H.cycleClass p c ∈ U ∧ H.cycleClass p c ≠ 0 ∧
      (transferPair H p g c).cycleOperator b = c ∧
      (∀ x, (transferPair H p g c).cycleOperator
        ((transferPair H p g c).cycleOperator x) = 0) ∧
      (∀ x, (transferPair H p g c).cohomologyOperator
        ((transferPair H p g c).cohomologyOperator x) = 0) ∧
      ∀ W : RealizedCorrespondenceWord V H p,
        ∃ x : CodimensionPoint V.X p,
          (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) ≠
            (transferPair H p g c).cohomologyOperator
              (H.cycleClass p (codimensionPointCycle V.X p x)) := by
  classical
  obtain ⟨α,q,b,see,hb,nz,blind,trap⟩ :=
    (word_or_native_trap H p a ha hz).resolve_left fail
  by_cases native : α.val ∈ LinearMap.range (H.cycleClass p)
  · right
    obtain ⟨c,hc⟩ := native
    have vc : q (H.cycleClass p c) ≠ 0 := by rw [hc]; exact see
    have live : H.cycleClass p c ≠ 0 := fun e => vc (by rw [e,map_zero])
    have inside : H.cycleClass p c ∈ U := by rw [hc]; exact α.property
    obtain ⟨r,_,rb⟩ := exists_linearFunctional_separating_submodule
      (⊥ : Submodule ℚ E) (H.cycleClass p b) (by simpa using nz)
    let g := (r (H.cycleClass p b))⁻¹ •
      (r - (r (H.cycleClass p c) / q (H.cycleClass p c)) • q)
    have gb : g (H.cycleClass p b) = 1 := by
      simp only [g,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,blind,
        mul_zero,sub_zero,inv_mul_cancel₀ rb]
    have gc : g (H.cycleClass p c) = 0 := by
      simp only [g,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,
        div_mul_cancel₀ _ vc,sub_self,mul_zero]
    refine ⟨b,c,g,hb,nz,inside,live,?_,?_,?_,?_⟩
    · simp only [transferPair,LinearMap.smulRight_apply,LinearMap.comp_apply,gb,one_smul]
    · intro x
      simp only [transferPair,LinearMap.smulRight_apply,LinearMap.comp_apply,map_smul,
        gc,smul_zero,zero_smul]
    · intro x
      simp only [transferPair,LinearMap.smulRight_apply,map_smul,
        gc,smul_zero,zero_smul]
    · refine point_gap H p (transferPair H p g c).cohomologyOperator b ?_ ?_
      · simpa only [transferPair,LinearMap.smulRight_apply,gb,one_smul] using live
      intro W hw
      have ok : licensed H p (g.smulRight (H.cycleClass p c)) :=
        ⟨⟨W,hw⟩,fun x _ => Submodule.smul_mem _ (g x) inside⟩
      apply vc
      simpa only [LinearMap.smulRight_apply,gb,one_smul] using trap g (H.cycleClass p c) ok
  · exact Or.inl ⟨α,native⟩

#print axioms failure_split
end
end GSTSConstructionField.QuantaFlux.Fusion
