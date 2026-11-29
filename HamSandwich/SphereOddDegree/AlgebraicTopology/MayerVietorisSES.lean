import HamSandwich.SphereOddDegree.AlgebraicTopology.CoordinateProjection
import HamSandwich.SphereOddDegree.AlgebraicTopology.SmallChainsQuasiIso
import Mathlib

/-!
# The singular Mayer–Vietoris short exact sequence for a two-set open cover

For a topological space `X` and open sets `U V : Opens X` with `U ⊔ V = ⊤`, this
file constructs the **short exact sequence of singular chain complexes**

```text
0 → C_*(U ∩ V) → C_*(U) ⊕ C_*(V) → C_*^{U,V}(X) → 0
```

where `C_*(S)` denotes the singular chains of `X` supported in `S`
(`subChainComplex`), the middle term is the categorical biproduct, and
`C_*^{U,V}(X)` is the small-chain complex for the cover `{U, V}`
(`twoOpenCoverSmallChains`).  The first map is `c ↦ (c, -c)` and the second is
`(a, b) ↦ a + b`.

The sequence is **degreewise split**: a small simplex lies in `U` or in `V`, so
a small chain can be split coordinate-wise (`keepHom`).  Degreewise splitting
gives short exactness of the chain complexes
(`mvShortComplex_shortExact`), which feeds the homology long exact sequence in
`MayerVietoris.lean`.
-/

open CategoryTheory AlgebraicTopology Limits TopologicalSpace
open SphereOddDegree.AffineBarycentricSubdivision

namespace SphereOddDegree

open Classical

variable (R : Type) [CommRing R] {X : TopCat.{0}}

/-! ## 1. The two-set open cover -/

/-- The open cover `{U, V}` of `X` associated to two opens with `U ⊔ V = ⊤`. -/
def twoSetCover (U V : Opens X) (hUV : U ⊔ V = ⊤) : OpenCoverData X where
  sets := {(U : Set X), (V : Set X)}
  isOpen_mem := by
    rintro S (rfl | rfl)
    · exact U.isOpen
    · exact V.isOpen
  covers := by
    intro x
    have hx : x ∈ ((U ⊔ V : Opens X) : Set X) := by rw [hUV]; trivial
    rw [Opens.coe_sup] at hx
    rcases hx with hxU | hxV
    · exact ⟨(U : Set X), Set.mem_insert _ _, hxU⟩
    · exact ⟨(V : Set X), Set.mem_insert_of_mem _ rfl, hxV⟩

theorem twoSetCover_memU (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    (U : Set X) ∈ (twoSetCover U V hUV).sets :=
  Set.mem_insert _ _

theorem twoSetCover_memV (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    (V : Set X) ∈ (twoSetCover U V hUV).sets :=
  Set.mem_insert_of_mem _ rfl

/-- **The two-set small-chain complex** `C_*^{U,V}(X)`: the small-chain complex
for the cover `{U, V}`. -/
noncomputable def twoOpenCoverSmallChains (R : Type) [CommRing R]
    {X : TopCat.{0}} (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    ChainComplex (ModuleCat.{0} R) ℕ :=
  smallChainComplex R X (twoSetCover U V hUV)

/-! ## 2. The chain maps of the short exact sequence -/

/-- The inclusion chain map `C_*(U ∩ V) ⟶ C_*(U)`. -/
noncomputable def mvInclUV_U (U V : Opens X) :
    subChainComplex R X ((U : Set X) ∩ (V : Set X)) ⟶ subChainComplex R X (U : Set X) :=
  subChainInclusion _ _ Set.inter_subset_left

/-- The inclusion chain map `C_*(U ∩ V) ⟶ C_*(V)`. -/
noncomputable def mvInclUV_V (U V : Opens X) :
    subChainComplex R X ((U : Set X) ∩ (V : Set X)) ⟶ subChainComplex R X (V : Set X) :=
  subChainInclusion _ _ Set.inter_subset_right

/-- The inclusion chain map `C_*(U) ⟶ C_*^{U,V}(X)`. -/
noncomputable def mvInclU_small (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    subChainComplex R X (U : Set X) ⟶ twoOpenCoverSmallChains R U V hUV :=
  subChainToSmall (twoSetCover U V hUV) _ (twoSetCover_memU U V hUV)

/-- The inclusion chain map `C_*(V) ⟶ C_*^{U,V}(X)`. -/
noncomputable def mvInclV_small (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    subChainComplex R X (V : Set X) ⟶ twoOpenCoverSmallChains R U V hUV :=
  subChainToSmall (twoSetCover U V hUV) _ (twoSetCover_memV U V hUV)

/-- The two inclusions of `C_*(U ∩ V)` into the small chains agree. -/
theorem mvIncl_comp_eq (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    mvInclUV_U R U V ≫ mvInclU_small R U V hUV
      = mvInclUV_V R U V ≫ mvInclV_small R U V hUV := by
  apply HomologicalComplex.hom_ext
  intro k
  ext c
  apply Subtype.ext
  rfl

/-- **The left map** `C_*(U ∩ V) ⟶ C_*(U) ⊕ C_*(V)`, `c ↦ (c, -c)`. -/
noncomputable def mvLeftChainMap (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    subChainComplex R X ((U : Set X) ∩ (V : Set X)) ⟶
      subChainComplex R X (U : Set X) ⊞ subChainComplex R X (V : Set X) :=
  biprod.lift (mvInclUV_U R U V) (-(mvInclUV_V R U V))

/-- **The right map** `C_*(U) ⊕ C_*(V) ⟶ C_*^{U,V}(X)`, `(a, b) ↦ a + b`. -/
noncomputable def mvRightChainMap (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    subChainComplex R X (U : Set X) ⊞ subChainComplex R X (V : Set X) ⟶
      twoOpenCoverSmallChains R U V hUV :=
  biprod.desc (mvInclU_small R U V hUV) (mvInclV_small R U V hUV)

/-- The composition `left ≫ right` is zero. -/
theorem mvLeft_comp_mvRight (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    mvLeftChainMap R U V hUV ≫ mvRightChainMap R U V hUV = 0 := by
  rw [mvLeftChainMap, mvRightChainMap, biprod.lift_desc, mvIncl_comp_eq R U V hUV]
  simp [Preadditive.neg_comp]

/-- **The Mayer–Vietoris short complex** of chain complexes. -/
noncomputable def mvShortComplex (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ) where
  X₁ := subChainComplex R X ((U : Set X) ∩ (V : Set X))
  X₂ := subChainComplex R X (U : Set X) ⊞ subChainComplex R X (V : Set X)
  X₃ := twoOpenCoverSmallChains R U V hUV
  f := mvLeftChainMap R U V hUV
  g := mvRightChainMap R U V hUV
  zero := mvLeft_comp_mvRight R U V hUV

/-! ## 3. The coordinate routing maps in a fixed degree -/

/-- Build a degreewise map between subordinate-chain objects by keeping the
simplices satisfying `P`. -/
noncomputable def restrictKeep {n : ℕ} (P : singularSimplices X n → Prop) [DecidablePred P]
    (p q : Submodule R (singularChainGroup R X n))
    (hmaps : ∀ c ∈ p, (keepHom R X P).hom c ∈ q) :
    ModuleCat.of R p ⟶ ModuleCat.of R q :=
  ModuleCat.ofHom (LinearMap.codRestrict q ((keepHom R X P).hom.comp p.subtype)
    (fun c => hmaps c.1 c.2))

@[simp] theorem restrictKeep_val {n : ℕ} (P : singularSimplices X n → Prop) [DecidablePred P]
    (p q : Submodule R (singularChainGroup R X n))
    (hmaps : ∀ c ∈ p, (keepHom R X P).hom c ∈ q) (c : p) :
    (((restrictKeep R P p q hmaps).hom c) : singularChainGroup R X n)
      = (keepHom R X P).hom (c : singularChainGroup R X n) :=
  rfl

/-- The predicate "subordinate to `V` but not to `U`". -/
def IsSubVnotU (U V : Opens X) {n : ℕ} (σ : singularSimplices X n) : Prop :=
  IsSubordinate (V : Set X) σ ∧ ¬ IsSubordinate (U : Set X) σ

/-
Keeping `U`-subordinate simplices sends small chains into `C_*(U)`.
-/
theorem keepHom_small_mem_U (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ)
    (c : singularChainGroup R X k)
    (hc : c ∈ smallChainSubmodule R X (twoSetCover U V hUV) k) :
    (keepHom R X (IsSubordinate (U : Set X))).hom c ∈ subChainSubmodule R X (U : Set X) k := by
  refine' Submodule.span_induction _ _ _ _ hc;
  · simp +zetaDelta at *;
    intro σ hσ; rw [ keepHom_generator ] ; split_ifs <;> simp_all +decide [ IsSubordinate ] ;
    exact chainGenerator_mem_subChainSubmodule ‹_›;
  · simp +decide [ keepHom ];
  · intro x y hx hy hx' hy'; rw [ map_add ] ; exact Submodule.add_mem _ hx' hy';
  · simp +contextual [ map_smul ];
    exact fun a x hx hx' => Submodule.smul_mem _ _ hx'

/-
Keeping the "in `V` not `U`" simplices sends small chains into `C_*(V)`.
-/
theorem keepHom_small_mem_V (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ)
    (c : singularChainGroup R X k)
    (hc : c ∈ smallChainSubmodule R X (twoSetCover U V hUV) k) :
    (keepHom R X (IsSubVnotU U V)).hom c ∈ subChainSubmodule R X (V : Set X) k := by
  refine' Submodule.span_induction _ _ _ _ hc;
  · simp +zetaDelta at *;
    intro σ hσ; rw [ keepHom_generator ] ; split_ifs <;> simp_all +decide [ IsSubVnotU ] ;
    exact chainGenerator_mem_subChainSubmodule ( by tauto );
  · simp +decide [ keepHom ];
  · aesop;
  · intro a x hx hx'; rw [ map_smul ] ; exact Submodule.smul_mem _ _ hx';

/-
Splitting identity on a small chain: keeping `U` plus keeping "`V` not `U`"
recovers the chain.
-/
theorem keepHom_split_small (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ)
    (c : singularChainGroup R X k)
    (hc : c ∈ smallChainSubmodule R X (twoSetCover U V hUV) k) :
    (keepHom R X (IsSubordinate (U : Set X))).hom c
      + (keepHom R X (IsSubVnotU U V)).hom c = c := by
  refine' Submodule.span_induction _ _ _ _ hc;
  · rintro _ ⟨ σ, hσ, rfl ⟩;
    rw [ keepHom_generator, keepHom_generator ] ; split_ifs <;> simp_all +decide [ IsSubordinate, IsSubVnotU ] ;
    contrapose! hσ; simp_all +decide [ IsSmallSimplex ] ;
    simp_all +decide [ twoSetCover ];
  · aesop;
  · intro x y hx hy hx' hy'; rw [ map_add, map_add ] ; rw [ ← add_add_add_comm ] ; rw [ hx', hy' ] ;
  · intro a x hx hx'; rw [ map_smul, map_smul ] ; rw [ ← smul_add ] ; aesop;

/-- Keeping `U`-subordinate simplices sends `V`-chains into `C_*(U ∩ V)`. -/
theorem keepHom_V_mem_UV (U V : Opens X) (k : ℕ)
    (c : singularChainGroup R X k)
    (hc : c ∈ subChainSubmodule R X (V : Set X) k) :
    (keepHom R X (IsSubordinate (U : Set X))).hom c
      ∈ subChainSubmodule R X ((U : Set X) ∩ (V : Set X)) k := by
  have := keepHom_mem_subChainSubmodule (S := (U : Set X)) (T := (V : Set X)) hc
  simpa using this

/-! ## 4. The degreewise splitting -/

/-- Degree-`k` route of a small chain to its `U`-part. -/
noncomputable def routeU (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    ModuleCat.of R (smallChainSubmodule R X (twoSetCover U V hUV) k) ⟶
      ModuleCat.of R (subChainSubmodule R X (U : Set X) k) :=
  restrictKeep R (IsSubordinate (U : Set X)) _ _ (keepHom_small_mem_U R U V hUV k)

/-- Degree-`k` route of a small chain to its `V`-only part. -/
noncomputable def routeV (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    ModuleCat.of R (smallChainSubmodule R X (twoSetCover U V hUV) k) ⟶
      ModuleCat.of R (subChainSubmodule R X (V : Set X) k) :=
  restrictKeep R (IsSubVnotU U V) _ _ (keepHom_small_mem_V R U V hUV k)

/-- Degree-`k` projection of a `V`-chain to its `U ∩ V`-part. -/
noncomputable def projVtoUV (U V : Opens X) (k : ℕ) :
    ModuleCat.of R (subChainSubmodule R X (V : Set X) k) ⟶
      ModuleCat.of R (subChainSubmodule R X ((U : Set X) ∩ (V : Set X)) k) :=
  restrictKeep R (IsSubordinate (U : Set X)) _ _ (keepHom_V_mem_UV R U V k)

/-
Keeping the "`V` not `U`" simplices kills a chain supported in `U`.
-/
theorem keepHom_PV_eq_zero_of_mem_U (U V : Opens X) (k : ℕ)
    (c : singularChainGroup R X k) (hc : c ∈ subChainSubmodule R X (U : Set X) k) :
    (keepHom R X (IsSubVnotU U V)).hom c = 0 := by
  induction' hc using Submodule.span_induction with c hc;
  · obtain ⟨ σ, hσ, rfl ⟩ := hc; simp +decide [ keepHom_generator, hσ, IsSubVnotU ] ;
  · exact map_zero _;
  · aesop;
  · simp_all +decide [ ModuleCat.Hom.hom ]

/-
Component identity `i_U ≫ routeU = id`.
-/
theorem mvInclU_small_comp_routeU (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    (mvInclU_small R U V hUV).f k ≫ routeU R U V hUV k = 𝟙 _ := by
  -- strike 52: the convert-rfl skeletons are retired — the spelling-controlled
  -- element route: the small-inclusion's value is the carrier value
  -- (subChainToSmall_f_apply), the route is keepHom (restrictKeep_val), and
  -- keepHom fixes U-subordinate chains (keepHom_eq_self_of_mem).
  ext c
  have hval : (((mvInclU_small R U V hUV).f k).hom c).val
      = (c : singularChainGroup R X k) :=
    subChainToSmall_f_apply (twoSetCover_memU U V hUV) k c
  have hkeeps : (keepHom R X (IsSubordinate (U : Set X))).hom (c : singularChainGroup R X k)
      = (c : singularChainGroup R X k) := keepHom_eq_self_of_mem c.2
  have hroute : (((routeU R U V hUV k).hom ((mvInclU_small R U V hUV).f k).hom c :
      singularChainGroup R X k))
      = (keepHom R X (IsSubordinate (U : Set X))).hom
          (((mvInclU_small R U V hUV).f k).hom c : singularChainGroup R X k) :=
    restrictKeep_val R (IsSubordinate (U : Set X))
      (smallChainSubmodule R X (twoSetCover U V hUV) k)
      (subChainSubmodule R X (U : Set X) k) (keepHom_small_mem_U R U V hUV k)
      (((mvInclU_small R U V hUV).f k).hom c)
  show (((mvInclU_small R U V hUV).f k ≫ routeU R U V hUV k).hom c :
      singularChainGroup R X k) = (c : singularChainGroup R X k)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, routeU, restrictKeep_val]
  rw [hval, hkeeps]

/-
Component identity `i_U ≫ routeV = 0`.
-/
theorem mvInclU_small_comp_routeV (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    (mvInclU_small R U V hUV).f k ≫ routeV R U V hUV k = 0 := by
  -- strike 52: the same element route — the V-not-U keep annihilates
  -- U-subordinate chains (keepHom_PV_eq_zero_of_mem_U).
  ext c
  have hval : (((mvInclU_small R U V hUV).f k).hom c).val
      = (c : singularChainGroup R X k) :=
    subChainToSmall_f_apply (twoSetCover_memU U V hUV) k c
  have hzero : (keepHom R X (IsSubVnotU U V)).hom (c : singularChainGroup R X k) = 0 :=
    keepHom_PV_eq_zero_of_mem_U R U V k _ c.2
  show (((mvInclU_small R U V hUV).f k ≫ routeV R U V hUV k).hom c :
      singularChainGroup R X k) = 0
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, routeV, restrictKeep_val]
  rw [hval, hzero]

/-
Component identity `i_V ≫ routeU = projVtoUV ≫ i_{U∩V→U}`.
-/
theorem mvInclV_small_comp_routeU (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    (mvInclV_small R U V hUV).f k ≫ routeU R U V hUV k
      = projVtoUV R U V k ≫ (mvInclUV_U R U V).f k := by
  -- strike 52: `convert rfl` was vacuous (the receipt's Sort-metas) — both sides
  -- are keepHom on the carrier value; the element route with the three
  -- value-lemmas (subChainToSmall, restrictKeep, subChainInclusion).
  ext c
  have hvalL : (((mvInclV_small R U V hUV).f k).hom c).val
      = (c : singularChainGroup R X k) :=
    subChainToSmall_f_apply (twoSetCover_memV U V hUV) k c
  have hvalR1 : (((projVtoUV R U V k).hom c :
      singularChainGroup R X k))
      = (keepHom R X (IsSubordinate (U : Set X))).hom (c : singularChainGroup R X k) :=
    restrictKeep_val R (IsSubordinate (U : Set X))
      (subChainSubmodule R X (V : Set X) k)
      (subChainSubmodule R X ((U : Set X) ∩ (V : Set X)) k) (keepHom_V_mem_UV R U V k) c
  have hvalR2 : (((mvInclUV_U R U V).f k).hom ((projVtoUV R U V k).hom c)).val
      = ((projVtoUV R U V k).hom c : singularChainGroup R X k) :=
    subChainInclusion_f_apply Set.inter_subset_left k ((projVtoUV R U V k).hom c)
  show (((mvInclV_small R U V hUV).f k ≫ routeU R U V hUV k).hom c :
      singularChainGroup R X k)
      = (((projVtoUV R U V k ≫ (mvInclUV_U R U V).f k).hom c :
      singularChainGroup R X k))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, routeU, restrictKeep_val,
    mvInclUV_U]
  rw [hvalL, hvalR2, hvalR1]

/-
Element-level splitting on a `V`-chain: keeping `U` plus keeping "`V` not
`U`" recovers the chain (a special case of `keepHom_split_small`).
-/
theorem keepHom_split_subV (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ)
    (c : singularChainGroup R X k) (hc : c ∈ subChainSubmodule R X (V : Set X) k) :
    (keepHom R X (IsSubordinate (U : Set X))).hom c
      + (keepHom R X (IsSubVnotU U V)).hom c = c := by
  have := keepHom_split_small R U V hUV k c ( subChainSubmodule_le_smallChainSubmodule ( twoSetCover_memV U V hUV ) k hc ) ; aesop;

/-
Component identity `i_{U∩V→V} ≫ projVtoUV = id`.
-/
theorem mvInclUV_V_comp_projVtoUV (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    (mvInclUV_V R U V).f k ≫ projVtoUV R U V k = 𝟙 _ := by
  -- strike 52: the element route — projVtoUV is keepHom, keepHom fixes the
  -- U∩V-subordinate carrier (via subChainSubmodule_mono inter_subset_left),
  -- and the inclusion carries the value through.
  ext c
  have hmem : (c : singularChainGroup R X k) ∈ subChainSubmodule R X (U : Set X) k :=
    subChainSubmodule_mono Set.inter_subset_left k c.2
  have hkeeps : (keepHom R X (IsSubordinate (U : Set X))).hom (c : singularChainGroup R X k)
      = (c : singularChainGroup R X k) := keepHom_eq_self_of_mem hmem
  have hvalR1 : (((projVtoUV R U V k).hom c :
      singularChainGroup R X k))
      = (keepHom R X (IsSubordinate (U : Set X))).hom (c : singularChainGroup R X k) :=
    restrictKeep_val R (IsSubordinate (U : Set X))
      (subChainSubmodule R X (V : Set X) k)
      (subChainSubmodule R X ((U : Set X) ∩ (V : Set X)) k) (keepHom_V_mem_UV R U V k) c
  have hvalR2 : (((mvInclUV_V R U V).f k).hom ((projVtoUV R U V k).hom c)).val
      = ((projVtoUV R U V k).hom c : singularChainGroup R X k) :=
    subChainInclusion_f_apply Set.inter_subset_right k ((projVtoUV R U V k).hom c)
  show (((mvInclUV_V R U V).f k ≫ projVtoUV R U V k).hom c :
      singularChainGroup R X k) = (c : singularChainGroup R X k)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, projVtoUV, restrictKeep_val,
    mvInclUV_V]
  rw [hvalR2, hvalR1, hkeeps]

/-- The degree-`k` "split" short complex with the genuine `ModuleCat` biproduct
in the middle. -/
noncomputable def mvSplitSC (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk
    (biprod.lift ((mvInclUV_U R U V).f k) (-(mvInclUV_V R U V).f k))
    (biprod.desc ((mvInclU_small R U V hUV).f k) ((mvInclV_small R U V hUV).f k))
    (by
      rw [biprod.lift_desc]
      have hcomp : (mvInclUV_U R U V).f k ≫ (mvInclU_small R U V hUV).f k
          = (mvInclUV_V R U V).f k ≫ (mvInclV_small R U V hUV).f k := by
        ext c; apply Subtype.ext; rfl
      rw [hcomp, Preadditive.neg_comp, add_neg_cancel])

/-- The retraction for the degreewise splitting. -/
noncomputable def mvSplit_r (U V : Opens X) (k : ℕ) :
    ModuleCat.of R (subChainSubmodule R X (U : Set X) k)
        ⊞ ModuleCat.of R (subChainSubmodule R X (V : Set X) k) ⟶
      ModuleCat.of R (subChainSubmodule R X ((U : Set X) ∩ (V : Set X)) k) :=
  -(biprod.snd ≫ projVtoUV R U V k)

/-- The section for the degreewise splitting. -/
noncomputable def mvSplit_s (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    ModuleCat.of R (smallChainSubmodule R X (twoSetCover U V hUV) k) ⟶
      ModuleCat.of R (subChainSubmodule R X (U : Set X) k)
        ⊞ ModuleCat.of R (subChainSubmodule R X (V : Set X) k) :=
  biprod.lift (routeU R U V hUV k) (routeV R U V hUV k)

/-
`r` is a retraction of `f`.
-/
theorem mvSplit_f_r (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    (mvSplitSC R U V hUV k).f ≫ mvSplit_r R U V k = 𝟙 _ := by
  -- strike 53: the rw-on-the-goal mixed the mvSplitSC-projection type-spelling with
  -- the unfolded terms and starved the pattern-elaboration at implicit
  -- transparency (run 46236639288's :399 receipt) — the equation is proved as a
  -- fully-unfolded key and transported by exact (default-transparency unification).
  have hr : mvSplit_r R U V k = -(biprod.snd ≫ projVtoUV R U V k) := rfl
  have hf : (mvSplitSC R U V hUV k).f
      = biprod.lift ((mvInclUV_U R U V).f k) (-(mvInclUV_V R U V).f k) := rfl
  have key : biprod.lift ((mvInclUV_U R U V).f k) (-(mvInclUV_V R U V).f k)
      ≫ -(biprod.snd ≫ projVtoUV R U V k)
      = 𝟙 ((subChainComplex R X ((U : Set X) ∩ (V : Set X))).X k) := by
    rw [Preadditive.comp_neg, ← Category.assoc, biprod.lift_snd,
      Preadditive.neg_comp, Preadditive.neg_neg]
    exact mvInclUV_V_comp_projVtoUV R U V hUV k
  rw [hf, hr]
  exact key

/-
`s` is a section of `g`.
-/
theorem mvSplit_s_g (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    mvSplit_s R U V hUV k ≫ (mvSplitSC R U V hUV k).g = 𝟙 _ := by
  -- strike 53: the same encapsulation as mvSplit_f_r (run 46236639288's :414
  -- receipt — the on-goal lift_desc-rewrite starved on the mixed spelling).
  have hs : mvSplit_s R U V hUV k
      = biprod.lift (routeU R U V hUV k) (routeV R U V hUV k) := rfl
  have hg : (mvSplitSC R U V hUV k).g
      = biprod.desc ((mvInclU_small R U V hUV).f k) ((mvInclV_small R U V hUV).f k) := rfl
  have key : biprod.lift (routeU R U V hUV k) (routeV R U V hUV k)
      ≫ biprod.desc ((mvInclU_small R U V hUV).f k) ((mvInclV_small R U V hUV).f k)
      = 𝟙 (ModuleCat.of R ↥(smallChainSubmodule R X (twoSetCover U V hUV) k)) := by
    rw [biprod.lift_desc]
    ext x
    have hsplit := keepHom_split_small R U V hUV k (x : singularChainGroup R X k) x.2
    have hvalU : (((routeU R U V hUV k).hom x :
        singularChainGroup R X k))
        = (keepHom R X (IsSubordinate (U : Set X))).hom (x : singularChainGroup R X k) :=
      restrictKeep_val R (IsSubordinate (U : Set X))
        (smallChainSubmodule R X (twoSetCover U V hUV) k)
        (subChainSubmodule R X (U : Set X) k) (keepHom_small_mem_U R U V hUV k) x
    have hvalV : (((routeV R U V hUV k).hom x :
        singularChainGroup R X k))
        = (keepHom R X (IsSubVnotU U V)).hom (x : singularChainGroup R X k) :=
      restrictKeep_val R (IsSubVnotU U V)
        (smallChainSubmodule R X (twoSetCover U V hUV) k)
        (subChainSubmodule R X (V : Set X) k) (keepHom_small_mem_V R U V hUV k) x
    have hincU : (((mvInclU_small R U V hUV).f k).hom ((routeU R U V hUV k).hom x)).val
        = ((routeU R U V hUV k).hom x : singularChainGroup R X k) :=
      subChainToSmall_f_apply (twoSetCover_memU U V hUV) k ((routeU R U V hUV k).hom x)
    have hincV : (((mvInclV_small R U V hUV).f k).hom ((routeV R U V hUV k).hom x)).val
        = ((routeV R U V hUV k).hom x : singularChainGroup R X k) :=
      subChainToSmall_f_apply (twoSetCover_memV U V hUV) k ((routeV R U V hUV k).hom x)
    show ((((routeU R U V hUV k ≫ (mvInclU_small R U V hUV).f k)
        + (routeV R U V hUV k ≫ (mvInclV_small R U V hUV).f k)).hom x :
        singularChainGroup R X k)) = (x : singularChainGroup R X k)
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearMap.add_apply, Submodule.coe_add]
    rw [hincU, hvalU, hincV, hvalV]
    exact hsplit
  rw [hs, hg]
  exact key

/-
The element-level splitting identity on `V`-chains: the `U`-part (routed back
through `U ∩ V`) plus the "`V` not `U`"-part recovers the chain.
-/
theorem projVtoUV_inclUV_V_add_inclV_routeV (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    ((projVtoUV R U V k ≫ (mvInclUV_V R U V).f k :
        ModuleCat.of R (subChainSubmodule R X (V : Set X) k)
          ⟶ ModuleCat.of R (subChainSubmodule R X (V : Set X) k))
      + ((mvInclV_small R U V hUV).f k ≫ routeV R U V hUV k :
        ModuleCat.of R (subChainSubmodule R X (V : Set X) k)
          ⟶ ModuleCat.of R (subChainSubmodule R X (V : Set X) k)))
      = 𝟙 (ModuleCat.of R (subChainSubmodule R X (V : Set X) k)) := by
  -- strike 52: the element route — projVtoUV and routeV are keepHom on the
  -- carrier values, the inclusions carry through, and the V-side splitting
  -- (keepHom_split_subV) closes the sum.
  ext c
  have hsplit := keepHom_split_subV R U V hUV k (c : singularChainGroup R X k) c.2
  have hvalV : (((mvInclV_small R U V hUV).f k).hom c).val
      = (c : singularChainGroup R X k) :=
    subChainToSmall_f_apply (twoSetCover_memV U V hUV) k c
  have hproj : (((projVtoUV R U V k).hom c :
      singularChainGroup R X k))
      = (keepHom R X (IsSubordinate (U : Set X))).hom (c : singularChainGroup R X k) :=
    restrictKeep_val R (IsSubordinate (U : Set X))
      (subChainSubmodule R X (V : Set X) k)
      (subChainSubmodule R X ((U : Set X) ∩ (V : Set X)) k) (keepHom_V_mem_UV R U V k) c
  have hrouteV : (((routeV R U V hUV k).hom ((mvInclV_small R U V hUV).f k).hom c :
      singularChainGroup R X k))
      = (keepHom R X (IsSubVnotU U V)).hom
          (((mvInclV_small R U V hUV).f k).hom c : singularChainGroup R X k) :=
    restrictKeep_val R (IsSubVnotU U V)
      (smallChainSubmodule R X (twoSetCover U V hUV) k)
      (subChainSubmodule R X (V : Set X) k) (keepHom_small_mem_V R U V hUV k)
      (((mvInclV_small R U V hUV).f k).hom c)
  have hinc : (((mvInclUV_V R U V).f k).hom ((projVtoUV R U V k).hom c)).val
      = ((projVtoUV R U V k).hom c : singularChainGroup R X k) :=
    subChainInclusion_f_apply Set.inter_subset_right k ((projVtoUV R U V k).hom c)
  show ((((projVtoUV R U V k ≫ (mvInclUV_V R U V).f k)
      + ((mvInclV_small R U V hUV).f k ≫ routeV R U V hUV k)).hom c :
      singularChainGroup R X k)) = (c : singularChainGroup R X k)
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.add_apply, Submodule.coe_add]
  rw [hinc, hproj, hrouteV, hvalV]
  exact hsplit

/-- The splitting identity `r ≫ f + g ≫ s = 𝟙`. -/
theorem mvSplit_id (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    ((mvSplit_r R U V k ≫ (mvSplitSC R U V hUV k).f :
        (mvSplitSC R U V hUV k).X₂ ⟶ (mvSplitSC R U V hUV k).X₂)
      + ((mvSplitSC R U V hUV k).g ≫ mvSplit_s R U V hUV k :
        (mvSplitSC R U V hUV k).X₂ ⟶ (mvSplitSC R U V hUV k).X₂))
      = 𝟙 (mvSplitSC R U V hUV k).X₂ := by
  -- strike 53: the on-goal rw+simp-blast starved on the mixed type-spelling
  -- (run 46236639288's :496 receipt — all four corners untouched); the fully-
  -- unfolded key is proved on clean corners and transported by exact.
  have hr : mvSplit_r R U V k = -(biprod.snd ≫ projVtoUV R U V k) := rfl
  have hs : mvSplit_s R U V hUV k
      = biprod.lift (routeU R U V hUV k) (routeV R U V hUV k) := rfl
  have hf : (mvSplitSC R U V hUV k).f
      = biprod.lift ((mvInclUV_U R U V).f k) (-(mvInclUV_V R U V).f k) := rfl
  have hg : (mvSplitSC R U V hUV k).g
      = biprod.desc ((mvInclU_small R U V hUV).f k) ((mvInclV_small R U V hUV).f k) := rfl
  have key : ( ( -(biprod.snd ≫ projVtoUV R U V k) ) ≫
          biprod.lift ((mvInclUV_U R U V).f k) (-(mvInclUV_V R U V).f k)
        + biprod.desc ((mvInclU_small R U V hUV).f k) ((mvInclV_small R U V hUV).f k) ≫
          biprod.lift (routeU R U V hUV k) (routeV R U V hUV k))
      = 𝟙 ((subChainComplex R X (U : Set X)).X k
          ⊞ (subChainComplex R X (V : Set X)).X k) := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [mvInclU_small_comp_routeU, mvInclU_small_comp_routeV,
        mvInclV_small_comp_routeU, projVtoUV_inclUV_V_add_inclV_routeV]
  rw [hr, hs, hf, hg]
  exact key

/-- The splitting of the degree-`k` split short complex. -/
noncomputable def mvSplitting (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    (mvSplitSC R U V hUV k).Splitting where
  r := mvSplit_r R U V k
  s := mvSplit_s R U V hUV k
  f_r := mvSplit_f_r R U V hUV k
  s_g := mvSplit_s_g R U V hUV k
  id := mvSplit_id R U V hUV k

theorem mvSplitSC_shortExact (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    (mvSplitSC R U V hUV k).ShortExact :=
  (mvSplitting R U V hUV k).shortExact

/-! ## 5. Degreewise short exactness and the chain-level short exact sequence -/

/-
`(biprod.lift a b).f k ≫ biprodXIso = biprod.lift (a.f k) (b.f k)`.
-/
theorem biprodXIso_lift_f
    {K L M : ChainComplex (ModuleCat.{0} R) ℕ} (a : K ⟶ L) (b : K ⟶ M) (k : ℕ) :
    (biprod.lift a b).f k ≫ (HomologicalComplex.biprodXIso L M k).hom
      = biprod.lift (a.f k) (b.f k) := by
  -- strike 52: the pin's own biprodXIso component lemmas do the work —
  -- hom_ext (fst/snd), assoc, biprodXIso_hom_fst/snd, ← comp_f, lift_fst/snd.
  apply biprod.hom_ext
  · rw [Category.assoc, HomologicalComplex.biprodXIso_hom_fst,
      ← HomologicalComplex.comp_f, biprod.lift_fst, biprod.lift_fst]
  · rw [Category.assoc, HomologicalComplex.biprodXIso_hom_snd,
      ← HomologicalComplex.comp_f, biprod.lift_snd, biprod.lift_snd]

/-
`biprodXIso.inv ≫ (biprod.desc a b).f k = biprod.desc (a.f k) (b.f k)`.
-/
theorem biprodXIso_desc_f
    {K L M : ChainComplex (ModuleCat.{0} R) ℕ} (a : L ⟶ K) (b : M ⟶ K) (k : ℕ) :
    (HomologicalComplex.biprodXIso L M k).inv ≫ (biprod.desc a b).f k
      = biprod.desc (a.f k) (b.f k) := by
  -- strike 52: the inl/inr route through the pin's inl/inr_biprodXIso_inv.
  apply biprod.hom_ext'
  · rw [← Category.assoc, HomologicalComplex.inl_biprodXIso_inv,
      ← HomologicalComplex.comp_f, biprod.inl_desc, biprod.inl_desc]
  · rw [← Category.assoc, HomologicalComplex.inr_biprodXIso_inv,
      ← HomologicalComplex.comp_f, biprod.inr_desc, biprod.inr_desc]

/-
The degree-`k` mapped short complex is isomorphic to the split short complex.
-/
noncomputable def mvEvalIso (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    ((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) k).mapShortComplex.obj
      (mvShortComplex R U V hUV)) ≅ mvSplitSC R U V hUV k :=
  ShortComplex.isoMk (Iso.refl _)
    (HomologicalComplex.biprodXIso _ _ k) (Iso.refl _)
    (by
      -- strike 52: the f-face is exactly biprodXIso_lift_f after the eval-spelling
      -- and the rfl-unfolds.
      rw [show ((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) k).mapShortComplex.obj
            (mvShortComplex R U V hUV)).f
          = (mvLeftChainMap R U V hUV).f k from rfl,
        show (mvSplitSC R U V hUV k).f
          = biprod.lift ((mvInclUV_U R U V).f k) (-(mvInclUV_V R U V).f k) from rfl,
        Iso.refl_hom, Category.id_comp]
      simp only [mvLeftChainMap]
      exact biprodXIso_lift_f (mvInclUV_U R U V) (-(mvInclUV_V R U V)) k)
    (by
      -- strike 52: the g-face rides biprodXIso_desc_f backwards through hom_inv_id.
      rw [show ((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) k).mapShortComplex.obj
            (mvShortComplex R U V hUV)).g
          = (mvRightChainMap R U V hUV).f k from rfl,
        show (mvSplitSC R U V hUV k).g
          = biprod.desc ((mvInclU_small R U V hUV).f k) ((mvInclV_small R U V hUV).f k) from rfl,
        Iso.refl_hom, Category.comp_id]
      simp only [mvRightChainMap]
      rw [← HomologicalComplex.biprodXIso_desc_f, ← Category.assoc, Iso.hom_inv_id,
        Category.id_comp])

/-- **Degreewise short exactness** of the Mayer–Vietoris short complex. -/
theorem mvShortComplex_degreewise_shortExact (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    ((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) k).mapShortComplex.obj
      (mvShortComplex R U V hUV)).ShortExact :=
  ShortComplex.shortExact_of_iso (mvEvalIso R U V hUV k).symm (mvSplitSC_shortExact R U V hUV k)

/-- **The Mayer–Vietoris short exact sequence of chain complexes.** -/
theorem mvShortComplex_shortExact (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    (mvShortComplex R U V hUV).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun k => mvShortComplex_degreewise_shortExact R U V hUV k)

end SphereOddDegree