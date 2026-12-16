import GSTOwnerWorldtraceSubgroupFusion

/-!
# Universal visible-sector GST fold

The numerical signature is the image of the actual cycle pairing.
It has an unconditional single native cyclic fold, without assuming
that the complementary pairing detects every Hodge class.
-/

noncomputable section
open scoped BigOperators
namespace GSTOwnerNumericalVisibleFold

variable {A B : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup B] [Module ℚ B]

abbrev Visible (P : A →ₗ[ℚ] B →ₗ[ℚ] ℚ) := LinearMap.range P

def signature (P : A →ₗ[ℚ] B →ₗ[ℚ] ℚ) : A →ₗ[ℚ] Visible P :=
  P.rangeRestrict

def probePair (P : A →ₗ[ℚ] B →ₗ[ℚ] ℚ) :
    Visible P →ₗ[ℚ] B →ₗ[ℚ] ℚ :=
  (LinearMap.range P).subtype

theorem signature_surjective (P : A →ₗ[ℚ] B →ₗ[ℚ] ℚ) :
    Function.Surjective (signature P) :=
  by
    intro x
    obtain ⟨a,ha⟩ := x.property
    exact ⟨a,Subtype.ext ha⟩

theorem every_visible_probe_is_native (P : A →ₗ[ℚ] B →ₗ[ℚ] ℚ)
    [FiniteDimensional ℚ (Visible P)] :
    Function.Surjective (probePair P).flip :=
  LinearMap.flip_surjective_iff₁.mpr (LinearMap.range P).injective_subtype

def nativeRankOne (P : A →ₗ[ℚ] B →ₗ[ℚ] ℚ)
    (z : A) (w : B) : Module.End ℚ A :=
  GSTUniversalChowSourceSaturation.sourceAction (P.flip w) z

def visibleRankOne (P : A →ₗ[ℚ] B →ₗ[ℚ] ℚ)
    (z : A) (w : B) : Module.End ℚ (Visible P) :=
  GSTUniversalChowSourceSaturation.sourceAction ((probePair P).flip w) (signature P z)

theorem nativeRankOne_natural (P : A →ₗ[ℚ] B →ₗ[ℚ] ℚ)
    (z : A) (w : B) (a : A) :
    signature P (nativeRankOne P z w a) =
      visibleRankOne P z w (signature P a) := by
  simp [nativeRankOne, visibleRankOne, GSTUniversalChowSourceSaturation.sourceAction,
    signature, probePair]

/-- Every genuine finite source/probe word kills the numerical radical. -/
theorem native_word_kills_radical
    (P : A →ₗ[ℚ] B →ₗ[ℚ] ℚ) (T : Module.End ℚ A)
    (hT : T ∈ Submodule.span ℚ (Set.range fun zw : A × B =>
      nativeRankOne P zw.1 zw.2)) (a : A) (ha : signature P a = 0) : T a = 0 := by
  let ev : Module.End ℚ A →ₗ[ℚ] A :=
    { toFun := fun f => f a
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hspan : Submodule.span ℚ (Set.range fun zw : A × B =>
      nativeRankOne P zw.1 zw.2) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨z,w⟩,rfl⟩
    have hzero : P a = 0 := congrArg Subtype.val ha
    change nativeRankOne P z w a = 0
    simp [nativeRankOne, GSTUniversalChowSourceSaturation.sourceAction, hzero]
  exact hspan hT

section Cyclic

variable (P : A →ₗ[ℚ] B →ₗ[ℚ] ℚ) [FiniteDimensional ℚ (Visible P)]

/-- Every dual coordinate of the numerical chart is an actual probe,
and every basis vector is the signature of an actual native cycle. -/
theorem visible_frame_lift {d : ℕ} (b : Module.Basis (Fin (d+1)) ℚ (Visible P)) :
    ∃ (z : Fin (d+1) → A) (w : Fin (d+1) → B),
      (∀ i, signature P (z i) = b i) ∧
      (∀ i, (probePair P).flip (w i) = b.coord i) := by
  classical
  choose z hz using fun i => signature_surjective P (b i)
  choose w hw using fun i => every_visible_probe_is_native P (b.coord i)
  exact ⟨z,w,hz,hw⟩

def successorNative (d : ℕ) (z : Fin (d+1) → A) (w : Fin (d+1) → B) :
    Module.End ℚ A :=
  ∑ i : Fin d, nativeRankOne P (z i.succ) (w i.castSucc)

def successorVisible (d : ℕ) (z : Fin (d+1) → A) (w : Fin (d+1) → B) :
    Module.End ℚ (Visible P) :=
  ∑ i : Fin d, visibleRankOne P (z i.succ) (w i.castSucc)

theorem successor_natural (d : ℕ) (z : Fin (d+1) → A) (w : Fin (d+1) → B)
    (a : A) :
    signature P (successorNative P d z w a) =
      successorVisible P d z w (signature P a) := by
  simp only [successorNative, successorVisible, LinearMap.sum_apply, map_sum,
    nativeRankOne_natural]

theorem successor_visible_step (d : ℕ) (b : Module.Basis (Fin (d+1)) ℚ (Visible P))
    (z : Fin (d+1) → A) (w : Fin (d+1) → B)
    (hz : ∀ i, signature P (z i) = b i)
    (hw : ∀ i, (probePair P).flip (w i) = b.coord i)
    (i : Fin d) :
    successorVisible P d z w (b i.castSucc) = b i.succ := by
  classical
  simp only [successorVisible, LinearMap.sum_apply, visibleRankOne,
    GSTUniversalChowSourceSaturation.sourceAction, LinearMap.coe_mk,
    AddHom.coe_mk, hz, hw, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    have hne : i.castSucc ≠ j.castSucc := fun h => hji (Fin.castSucc_injective _ h).symm
    simp [hne, hne.symm]
  · simp

theorem successor_numerical_orbit (d : ℕ)
    (b : Module.Basis (Fin (d+1)) ℚ (Visible P))
    (z : Fin (d+1) → A) (w : Fin (d+1) → B)
    (hz : ∀ i, signature P (z i) = b i)
    (hw : ∀ i, (probePair P).flip (w i) = b.coord i) :
    ∀ (k : ℕ) (hk : k<d+1),
      signature P ((successorNative P d z w ^ k) (z 0)) = b ⟨k,hk⟩ := by
  intro k
  induction k with
  | zero => intro hk; simpa using hz 0
  | succ k ih =>
    intro hk
    rw [pow_succ', Module.End.mul_apply, successor_natural,
      ih (by omega)]
    exact successor_visible_step P d b z w hz hw ⟨k,by omega⟩

/-- Unconditional finite visible orbit: all numerical signatures,
including those with no fixed preselected target, derive from one
native seed and one signed sum of actual source/probe rank-one folds. -/
theorem visible_single_fold_of_basis (d : ℕ)
    (b : Module.Basis (Fin (d+1)) ℚ (Visible P)) :
    ∃ (z : Fin (d+1) → A) (w : Fin (d+1) → B),
      Submodule.span ℚ (Set.range fun k : ℕ =>
        signature P ((successorNative P d z w ^ k) (z 0))) = ⊤ := by
  classical
  obtain ⟨z,w,hz,hw⟩ := visible_frame_lift P b
  refine ⟨z,w,?_⟩
  apply le_antisymm le_top
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply Submodule.subset_span
  exact ⟨i.val,successor_numerical_orbit P d b z w hz hw i.val i.isLt⟩

/-- Strong numerical letter completeness: every numerical operator
lifts to an actual native signed rank-one word.  This is stronger than
cyclicity and never asks for a probe of an invisible direction. -/
theorem every_visible_operator_has_native_word
    (F : Module.End ℚ (Visible P)) :
    ∃ T : Module.End ℚ A,
      T ∈ Submodule.span ℚ (Set.range fun zw : A × B =>
        nativeRankOne P zw.1 zw.2) ∧
      ∀ a, signature P (T a) = F (signature P a) := by
  classical
  let b := Module.finBasis ℚ (Visible P)
  choose z hz using fun i => signature_surjective P (F (b i))
  choose w hw using fun i => every_visible_probe_is_native P (b.coord i)
  refine ⟨∑ i, nativeRankOne P (z i) (w i), ?_, ?_⟩
  · apply Submodule.sum_mem
    intro i hi
    exact Submodule.subset_span ⟨(z i,w i),rfl⟩
  · intro a
    simp only [LinearMap.sum_apply, map_sum, nativeRankOne_natural,
      visibleRankOne, GSTUniversalChowSourceSaturation.sourceAction,
      LinearMap.coe_mk, AddHom.coe_mk, hz, hw, Module.Basis.coord_apply]
    calc
      _ = F (∑ i, b.repr (signature P a) i • b i) := by
        rw [map_sum]
        simp only [map_smul]
      _ = _ := congrArg F (b.sum_repr (signature P a))

/-- The permanent native source reserve Σ is the image of an actual
idempotent word.  It is a numerical section with no blind directions,
and has a bijective numerical readout, independently of arbitrary
Hodge source existence. -/
theorem permanent_native_source_reserve :
    ∃ E : Module.End ℚ A,
      E ∈ Submodule.span ℚ (Set.range fun zw : A × B =>
        nativeRankOne P zw.1 zw.2) ∧
      E * E = E ∧
      (∀ a, signature P (E a) = signature P a) ∧
      Function.Bijective ((signature P).comp (LinearMap.range E).subtype) := by
  obtain ⟨E,hE,hread⟩ := every_visible_operator_has_native_word P (LinearMap.id)
  have hsig (a : A) : signature P (E a) = signature P a := hread a
  have hid (a : A) : E (E a) = E a := by
    have hzero : signature P (E a-a) = 0 := by rw [map_sub,hsig,sub_self]
    have h := native_word_kills_radical P E hE (E a-a) hzero
    rw [map_sub, sub_eq_zero] at h
    exact h
  refine ⟨E,hE,?_,hsig,?_,?_⟩
  · ext a
    exact hid a
  · intro a b hab
    apply Subtype.ext
    obtain ⟨x,hx⟩ := a.property
    obtain ⟨y,hy⟩ := b.property
    have hza : signature P (a.val-b.val) = 0 := by
      change signature P a.val = signature P b.val at hab
      rw [map_sub,hab,sub_self]
    have heab := native_word_kills_radical P E hE (a.val-b.val) hza
    rw [map_sub, ← hx, ← hy, hid, hid, sub_eq_zero] at heab
    exact hx.symm.trans (heab.trans hy)
  · intro a
    obtain ⟨z,hz⟩ := signature_surjective P a
    exact ⟨⟨E z,⟨z,rfl⟩⟩,(hsig z).trans hz⟩

/-- The fully quantified weakened GST statement, including the zero
chart. Its operators lie in the native source/probe word span. -/
theorem universal_visible_single_fold :
    ∃ (T : Module.End ℚ A) (seed : A),
      T ∈ Submodule.span ℚ (Set.range fun zw : A × B =>
        nativeRankOne P zw.1 zw.2) ∧
      Submodule.span ℚ (Set.range fun k : ℕ =>
        signature P ((T^k) seed)) = ⊤ := by
  classical
  by_cases hzero : Module.finrank ℚ (Visible P) = 0
  · haveI : Subsingleton (Visible P) := Module.finrank_zero_iff.mp hzero
    exact ⟨0,0,Submodule.zero_mem _,Subsingleton.elim _ _⟩
  · obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    let b : Module.Basis (Fin (d+1)) ℚ (Visible P) :=
      (Module.finBasis ℚ (Visible P)).reindex (finCongr hd)
    obtain ⟨z,w,h⟩ := visible_single_fold_of_basis P d b
    refine ⟨successorNative P d z w,z 0,?_,h⟩
    unfold successorNative
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.subset_span
    exact ⟨(z i.succ,w i.castSucc),rfl⟩

end Cyclic

section ExactUpgrade
variable {H : Type*} [AddCommGroup H] [Module ℚ H]
  [FiniteDimensional ℚ H]

/-- The numerical signature factors through the canonical class map.
Consequently full numerical rank forces full source existence on H,
without an extra algebraic inverse or a chosen representative. -/
theorem numerical_rank_forces_full_source
    (cl : A →ₗ[ℚ] H) (read : H →ₗ[ℚ] B →ₗ[ℚ] ℚ)
    (h : Module.finrank ℚ H ≤ Module.finrank ℚ (Visible (read.comp cl))) :
    Function.Surjective cl := by
  have hr : Module.finrank ℚ (Visible (read.comp cl)) ≤
      Module.finrank ℚ (LinearMap.range cl) := by
    change Module.finrank ℚ (LinearMap.range (read.comp cl)) ≤ _
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le read (LinearMap.range cl)
  exact LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm (h.trans hr)))

/-- A genuine pairing without blind directions has numerical rank
equal to the dimension of the already algebraic Hodge sector. -/
theorem numerical_rank_eq_source_rank
    (cl : A →ₗ[ℚ] H) (read : H →ₗ[ℚ] B →ₗ[ℚ] ℚ)
    (hinj : Function.Injective read) :
    Module.finrank ℚ (Visible (read.comp cl)) =
      Module.finrank ℚ (LinearMap.range cl) := by
  change Module.finrank ℚ (LinearMap.range (read.comp cl)) = _
  rw [LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective read hinj (LinearMap.range cl)).finrank_eq.symm

end ExactUpgrade

#print axioms every_visible_probe_is_native
#print axioms nativeRankOne_natural
#print axioms visible_single_fold_of_basis
#print axioms native_word_kills_radical
#print axioms every_visible_operator_has_native_word
#print axioms permanent_native_source_reserve
#print axioms universal_visible_single_fold
#print axioms numerical_rank_forces_full_source
#print axioms numerical_rank_eq_source_rank

end GSTOwnerNumericalVisibleFold
