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
  -- strike 54: the ext-variable's `.X k`-spelled carrier type blocked every
  -- `(c : singularChainGroup)`-ascription at the submodule-coe search (the
  -- :252/:254/:255 receipts — the carrier-coe shape unified against the base
  -- type before the Submodule-val coe was reachable).  The corpus's own
  -- Subtype.ext route (mvIncl_comp_eq) gives base-level val-goals; the composite
  -- distribution and the route value ride rfl-bridges stated in the goal's own
  -- terms and the closure rides the pin's own lemmas at default transparency.
  ext c
  -- strike 55: run 46288891756's :254 receipt — the goal after `ext c` is
  -- ALREADY base-level (the receipt's own `↑(hom φ) c = ↑(hom ψ) c` display):
  -- the manual Subtype.ext re-roll died (strike 53 had already dropped it for
  -- exactly this reason).  The rfl-bridges apply directly; the residual
  -- `c.val = ↑((𝟙).hom c)` closes by the rfl-spelled `hid` (default
  -- transparency), so the final rw lands on a syntactic identity.
  have hkeeps : (keepHom R X (IsSubordinate (U : Set X))).hom c.val = c.val :=
    keepHom_eq_self_of_mem c.2
  have e1 : (((mvInclU_small R U V hUV).f k ≫ routeU R U V hUV k).hom c).val
      = ((routeU R U V hUV k).hom (((mvInclU_small R U V hUV).f k).hom c)).val := rfl
  rw [e1]
  have e2 : ((routeU R U V hUV k).hom (((mvInclU_small R U V hUV).f k).hom c)).val
      = (keepHom R X (IsSubordinate (U : Set X))).hom c.val :=
    restrictKeep_val R (IsSubordinate (U : Set X))
      (smallChainSubmodule R X (twoSetCover U V hUV) k)
      (subChainSubmodule R X (U : Set X) k) (keepHom_small_mem_U R U V hUV k)
      (((mvInclU_small R U V hUV).f k).hom c)
  have hid : ((ModuleCat.Hom.hom (𝟙 ((subChainComplex R X (U : Set X)).X k)) c).val)
      = c.val := rfl
  -- strike 56: run 46308158269's :273 receipt — the `rw [hid]` starved at implicit
  -- transparency (the `.X k`-spelled carrier vs the ↥-spelled coercion instance;
  -- the receipt's own "not type-correct under the implicit transparency level"
  -- note).  `exact` unifies at default transparency where the spellings are
  -- defeq, so the residual id-goal closes on `hid.symm` directly.
  rw [e2, hkeeps]
  exact hid.symm

/-
Component identity `i_U ≫ routeV = 0`.
-/
theorem mvInclU_small_comp_routeV (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    (mvInclU_small R U V hUV).f k ≫ routeV R U V hUV k = 0 := by
  -- strike 54: the same Subtype.ext route as mvInclU_small_comp_routeU (the
  -- :278/:280/:285 receipts) — the composite-distribution rfl-bridge, the
  -- restrictKeep_val bridge, then the V-not-U annihilation.
  ext c
  -- strike 55: the same val-level receipt (:277) — Subtype.ext dropped.
  have hzero : (keepHom R X (IsSubVnotU U V)).hom c.val = 0 :=
    keepHom_PV_eq_zero_of_mem_U R U V k _ c.2
  have e1 : (((mvInclU_small R U V hUV).f k ≫ routeV R U V hUV k).hom c).val
      = ((routeV R U V hUV k).hom (((mvInclU_small R U V hUV).f k).hom c)).val := rfl
  rw [e1]
  have e2 : ((routeV R U V hUV k).hom (((mvInclU_small R U V hUV).f k).hom c)).val
      = (keepHom R X (IsSubVnotU U V)).hom c.val :=
    restrictKeep_val R (IsSubVnotU U V)
      (smallChainSubmodule R X (twoSetCover U V hUV) k)
      (subChainSubmodule R X (V : Set X) k) (keepHom_small_mem_V R U V hUV k)
      (((mvInclU_small R U V hUV).f k).hom c)
  -- strike 57: run 46341787645's :308 receipt — the strike-56 edit accidentally
  -- dropped the `rw [e2, hzero]` line, so the rfl faced the undistributed
  -- goal.  Restored: after e2/hzero the goal is literally `0 = ↑((0 : Hom).hom c)`
  -- and the pin's `Zero (M ⟶ N)` := ⟨0⟩ makes it definitional.
  rw [e2, hzero]
  rfl

/-
Component identity `i_V ≫ routeU = projVtoUV ≫ i_{U∩V→U}`.
-/
theorem mvInclV_small_comp_routeU (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    (mvInclV_small R U V hUV).f k ≫ routeU R U V hUV k
      = projVtoUV R U V k ≫ (mvInclUV_U R U V).f k := by
  -- strike 54: the Subtype.ext route (:298/:302/:311 receipts) — the left side
  -- distributes by rfl through the route, the right side through the U∩V
  -- inclusion; both values are keepHom on c.val (restrictKeep_val) and meet.
  ext c
  -- strike 55: the same val-level receipt (:302) — Subtype.ext dropped; the
  -- two sides meet at the keepHom value by the rfl/lemma bridges.
  have e1 : (((mvInclV_small R U V hUV).f k ≫ routeU R U V hUV k).hom c).val
      = ((routeU R U V hUV k).hom (((mvInclV_small R U V hUV).f k).hom c)).val := rfl
  have e2 : ((routeU R U V hUV k).hom (((mvInclV_small R U V hUV).f k).hom c)).val
      = (keepHom R X (IsSubordinate (U : Set X))).hom c.val :=
    restrictKeep_val R (IsSubordinate (U : Set X))
      (smallChainSubmodule R X (twoSetCover U V hUV) k)
      (subChainSubmodule R X (U : Set X) k) (keepHom_small_mem_U R U V hUV k)
      (((mvInclV_small R U V hUV).f k).hom c)
  have e3 : (((projVtoUV R U V k ≫ (mvInclUV_U R U V).f k).hom c).val)
      = (((mvInclUV_U R U V).f k).hom ((projVtoUV R U V k).hom c)).val := rfl
  have e4 : (((mvInclUV_U R U V).f k).hom ((projVtoUV R U V k).hom c)).val
      = ((projVtoUV R U V k).hom c).val :=
    subChainInclusion_f_apply Set.inter_subset_left k ((projVtoUV R U V k).hom c)
  have e5 : ((projVtoUV R U V k).hom c).val
      = (keepHom R X (IsSubordinate (U : Set X))).hom c.val :=
    restrictKeep_val R (IsSubordinate (U : Set X))
      (subChainSubmodule R X (V : Set X) k)
      (subChainSubmodule R X ((U : Set X) ∩ (V : Set X)) k) (keepHom_V_mem_UV R U V k) c
  -- strike 56: run 46308158269's :329 receipt — `rw [e3]` starved on the
  -- coercion-instance mismatch (`c : ↑((subChainComplex R X ↑V).X k)` vs the
  -- ↥-spelled carrier the pattern expected).  The e3/e4/e5 chain is closed as
  -- one `Eq.trans`-term against the goal — default-transparency unification,
  -- spelling-immune.
  rw [e1, e2]
  exact (e3.trans (e4.trans e5)).symm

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
  -- strike 54: the Subtype.ext route (:336 receipt) — the inclusion's value is
  -- the carrier value, the projection is keepHom, and keepHom fixes the
  -- U∩V-subordinate chain via subChainSubmodule_mono.
  ext c
  -- strike 55: the same val-level receipt (:342) — Subtype.ext dropped, the
  -- residual id-closer rides the rfl-spelled `hid`.
  have hmem : c.val ∈ subChainSubmodule R X (U : Set X) k :=
    subChainSubmodule_mono Set.inter_subset_left k c.2
  have hkeeps : (keepHom R X (IsSubordinate (U : Set X))).hom c.val = c.val :=
    keepHom_eq_self_of_mem hmem
  have e1 : (((mvInclUV_V R U V).f k ≫ projVtoUV R U V k).hom c).val
      = ((projVtoUV R U V k).hom (((mvInclUV_V R U V).f k).hom c)).val := rfl
  rw [e1]
  have e2 : ((projVtoUV R U V k).hom (((mvInclUV_V R U V).f k).hom c)).val
      = (keepHom R X (IsSubordinate (U : Set X))).hom c.val :=
    restrictKeep_val R (IsSubordinate (U : Set X))
      (subChainSubmodule R X (V : Set X) k)
      (subChainSubmodule R X ((U : Set X) ∩ (V : Set X)) k) (keepHom_V_mem_UV R U V k)
      (((mvInclUV_V R U V).f k).hom c)
  have hid : ((ModuleCat.Hom.hom (𝟙 ((subChainComplex R X ((U : Set X) ∩ (V : Set X))).X k)) c).val)
      = c.val := rfl
  -- strike 56: run 46308158269's :367 receipt — the same implicit-transparency
  -- starvation as :273; the residual id-goal closes on `hid.symm` by `exact`.
  rw [e2, hkeeps]
  exact hid.symm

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
  -- strike 55: run 46288891756's :401 receipt — the rw chain starved at
  -- implicit transparency on the mixed `.X k` vs `ModuleCat.of ↥` spellings
  -- (the receipt's own "not type-correct under the implicit transparency
  -- level" note).  The key now rides have-stated algebra steps: each
  -- comp_neg/neg_comp instantiation elaborates at default transparency in its
  -- own uniformly-spelled equation, the assoc/lift_snd step is its own clean
  -- sub-goal, and the component lemma closes at its own spelling.
  have key : biprod.lift ((mvInclUV_U R U V).f k) (-(mvInclUV_V R U V).f k)
      ≫ (-(biprod.snd ≫ projVtoUV R U V k))
      = 𝟙 (ModuleCat.of R ↥(subChainSubmodule R X ((U : Set X) ∩ (V : Set X)) k)) := by
    have h1 : biprod.lift ((mvInclUV_U R U V).f k) (-(mvInclUV_V R U V).f k)
        ≫ (-(biprod.snd ≫ projVtoUV R U V k))
        = -(biprod.lift ((mvInclUV_U R U V).f k) (-(mvInclUV_V R U V).f k)
            ≫ (biprod.snd ≫ projVtoUV R U V k)) :=
      Preadditive.comp_neg _ _
    have h2 : biprod.lift ((mvInclUV_U R U V).f k) (-(mvInclUV_V R U V).f k)
        ≫ (biprod.snd ≫ projVtoUV R U V k)
        = (-(mvInclUV_V R U V).f k) ≫ projVtoUV R U V k :=
      -- strike 57: run 46341787645's :454 receipt — the pin's `Category.assoc`
      -- is stated LEFT-to-RIGHT (`(f ≫ g) ≫ h = f ≫ g ≫ h`), so the strike-56
      -- forward-assoc term had the equation backwards; the unifier reported
      -- the trans-chain as `(?m ≫ ?m) ≫ ?m = ?m`.  The `.symm` rides the
      -- right-to-left direction the equation actually needs.
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun h => h ≫ projVtoUV R U V k) (biprod.lift_snd _ _))
    have h3 : (-(mvInclUV_V R U V).f k) ≫ projVtoUV R U V k
        = -(((mvInclUV_V R U V).f k) ≫ projVtoUV R U V k) :=
      Preadditive.neg_comp _ _
    have h4 : ((mvInclUV_V R U V).f k) ≫ projVtoUV R U V k
        = 𝟙 (ModuleCat.of R ↥(subChainSubmodule R X ((U : Set X) ∩ (V : Set X)) k)) :=
      mvInclUV_V_comp_projVtoUV R U V hUV k
    rw [h1, h2, h3, neg_neg, h4]
  rw [hf, hr]
  exact key

/-
`s` is a section of `g`.
-/
theorem mvSplit_s_g (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    mvSplit_s R U V hUV k ≫ (mvSplitSC R U V hUV k).g = 𝟙 _ := by
  -- strike 55: run 46288891756's :428 receipt — `have` aliases are value-less
  -- in the local context, so the `show`'s defeq check could not zeta-unfold
  -- them (the recorded "not definitionally equal").  The aliases are `let`s
  -- now (values present — zeta at default transparency), the goal is
  -- transported by a bare `exact`, and the manual Subtype.ext is dropped
  -- (the ext already delivers base-level coerced goals — the :254/:277/
  -- :302/:342/:469 receipts' own displays).
  let rU' : ModuleCat.of R ↥(smallChainSubmodule R X (twoSetCover U V hUV) k)
      ⟶ ModuleCat.of R ↥(subChainSubmodule R X (U : Set X) k) := routeU R U V hUV k
  let rV' : ModuleCat.of R ↥(smallChainSubmodule R X (twoSetCover U V hUV) k)
      ⟶ ModuleCat.of R ↥(subChainSubmodule R X (V : Set X) k) := routeV R U V hUV k
  let iU' : ModuleCat.of R ↥(subChainSubmodule R X (U : Set X) k)
      ⟶ ModuleCat.of R ↥(smallChainSubmodule R X (twoSetCover U V hUV) k) :=
    (mvInclU_small R U V hUV).f k
  let iV' : ModuleCat.of R ↥(subChainSubmodule R X (V : Set X) k)
      ⟶ ModuleCat.of R ↥(smallChainSubmodule R X (twoSetCover U V hUV) k) :=
    (mvInclV_small R U V hUV).f k
  have key : biprod.lift rU' rV' ≫ biprod.desc iU' iV'
      = 𝟙 (ModuleCat.of R ↥(smallChainSubmodule R X (twoSetCover U V hUV) k)) := by
    rw [biprod.lift_desc]
    ext x
    have hsplit := keepHom_split_small R U V hUV k x.val x.2
    have e1 : (((rU' ≫ iU' + rV' ≫ iV').hom x)).val
        = ((rU' ≫ iU').hom x).val + ((rV' ≫ iV').hom x).val := rfl
    have e2 : ((rU' ≫ iU').hom x).val = ((iU').hom ((rU').hom x)).val := rfl
    have e3 : ((rV' ≫ iV').hom x).val = ((iV').hom ((rV').hom x)).val := rfl
    have e4 : ((iU').hom ((rU').hom x)).val = ((rU').hom x).val :=
      subChainToSmall_f_apply (twoSetCover_memU U V hUV) k ((rU').hom x)
    have e5 : ((iV').hom ((rV').hom x)).val = ((rV').hom x).val :=
      subChainToSmall_f_apply (twoSetCover_memV U V hUV) k ((rV').hom x)
    have e6 : ((rU').hom x).val = (keepHom R X (IsSubordinate (U : Set X))).hom x.val :=
      restrictKeep_val R (IsSubordinate (U : Set X))
      (smallChainSubmodule R X (twoSetCover U V hUV) k)
      (subChainSubmodule R X (U : Set X) k) (keepHom_small_mem_U R U V hUV k) x
    have e7 : ((rV').hom x).val = (keepHom R X (IsSubVnotU U V)).hom x.val :=
      restrictKeep_val R (IsSubVnotU U V)
      (smallChainSubmodule R X (twoSetCover U V hUV) k)
      (subChainSubmodule R X (V : Set X) k) (keepHom_small_mem_V R U V hUV k) x
    have hid : ((ModuleCat.Hom.hom
        (𝟙 (ModuleCat.of R ↥(smallChainSubmodule R X (twoSetCover U V hUV) k))) x).val)
        = x.val := rfl
    rw [e1, e2, e3, e4, e5, e6, e7, hsplit, hid]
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
  -- strike 54: the Subtype.ext route (:469-:491 receipts — the
  -- `(c : singularChainGroup)`-ascriptions died at the carrier-coe search) —
  -- the sum distributes by rfl, each summand's value through the inclusion
  -- and the keepHom route, and the V-side splitting closes.
  ext c
  -- strike 56: run 46308158269's :505 receipt — the e1-have's `+` starved the
  -- instance search: without the carrier ascriptions the two summands elaborated
  -- at their natural mixed spellings (`↥V ⟶ (subChainComplex R X ↑V).X k` and
  -- its reverse), for which no `HAdd` instance exists at instance-transparency.
  -- The theorem statement's own ascriptions (both summands coerced to
  -- `ModuleCat.of R (subChainSubmodule R X (V : Set X) k) ⟶ ...`) are now
  -- replicated inside the have, and the terminal chain is closed by an
  -- `Eq.trans`-term (the :535 `rw [hid]` would re-face the same
  -- coercion-instance starvation that killed :273/:329/:367).
  have e1 : (((projVtoUV R U V k ≫ (mvInclUV_V R U V).f k :
      ModuleCat.of R ↥(subChainSubmodule R X (V : Set X) k)
        ⟶ ModuleCat.of R ↥(subChainSubmodule R X (V : Set X) k))
    + ((mvInclV_small R U V hUV).f k ≫ routeV R U V hUV k :
      ModuleCat.of R ↥(subChainSubmodule R X (V : Set X) k)
        ⟶ ModuleCat.of R ↥(subChainSubmodule R X (V : Set X) k))).hom c).val
      = ((projVtoUV R U V k ≫ (mvInclUV_V R U V).f k).hom c).val
        + (((mvInclV_small R U V hUV).f k ≫ routeV R U V hUV k).hom c).val := rfl
  have e2 : ((projVtoUV R U V k ≫ (mvInclUV_V R U V).f k).hom c).val
      = (keepHom R X (IsSubordinate (U : Set X))).hom c.val := by
    have e2a : ((projVtoUV R U V k ≫ (mvInclUV_V R U V).f k).hom c).val
        = (((mvInclUV_V R U V).f k).hom ((projVtoUV R U V k).hom c)).val := rfl
    have e2b : (((mvInclUV_V R U V).f k).hom ((projVtoUV R U V k).hom c)).val
        = ((projVtoUV R U V k).hom c).val :=
      subChainInclusion_f_apply Set.inter_subset_right k ((projVtoUV R U V k).hom c)
    have e2c : ((projVtoUV R U V k).hom c).val
        = (keepHom R X (IsSubordinate (U : Set X))).hom c.val :=
      restrictKeep_val R (IsSubordinate (U : Set X))
        (subChainSubmodule R X (V : Set X) k)
        (subChainSubmodule R X ((U : Set X) ∩ (V : Set X)) k) (keepHom_V_mem_UV R U V k) c
    exact e2a.trans (e2b.trans e2c)
  have e3 : (((mvInclV_small R U V hUV).f k ≫ routeV R U V hUV k).hom c).val
      = (keepHom R X (IsSubVnotU U V)).hom c.val := by
    have e3a : (((mvInclV_small R U V hUV).f k ≫ routeV R U V hUV k).hom c).val
        = ((routeV R U V hUV k).hom (((mvInclV_small R U V hUV).f k).hom c)).val := rfl
    have e3b : ((routeV R U V hUV k).hom (((mvInclV_small R U V hUV).f k).hom c)).val
        = (keepHom R X (IsSubVnotU U V)).hom c.val :=
      restrictKeep_val R (IsSubVnotU U V)
        (smallChainSubmodule R X (twoSetCover U V hUV) k)
        (subChainSubmodule R X (V : Set X) k) (keepHom_small_mem_V R U V hUV k)
        (((mvInclV_small R U V hUV).f k).hom c)
    exact e3a.trans e3b
  have hid : ((ModuleCat.Hom.hom (𝟙 (ModuleCat.of R ↥(subChainSubmodule R X (V : Set X) k))) c).val)
      = c.val := rfl
  rw [e1, e2, e3]
  exact (keepHom_split_subV R U V hUV k c.val c.2).trans hid.symm

/-- The splitting identity `r ≫ f + g ≫ s = 𝟙`. -/
theorem mvSplit_id (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    ((mvSplit_r R U V k ≫ (mvSplitSC R U V hUV k).f :
        (mvSplitSC R U V hUV k).X₂ ⟶ (mvSplitSC R U V hUV k).X₂)
      + ((mvSplitSC R U V hUV k).g ≫ mvSplit_s R U V hUV k :
        (mvSplitSC R U V hUV k).X₂ ⟶ (mvSplitSC R U V hUV k).X₂))
      = 𝟙 (mvSplitSC R U V hUV k).X₂ := by
  -- strike 55: run 46288891756's :535 receipt — `have` aliases are value-less
  -- in the local context: simp rejected them as arguments ("not a proposition
  -- or let-declaration") and the :540 `show` could not zeta-unfold them (the
  -- recorded "not definitionally equal").  The aliases are `let`s now and the
  -- four corners close by `exact`/rw at default transparency, where the
  -- let-values unfold; the goal is transported by a bare `exact`.
  let rU' : ModuleCat.of R ↥(smallChainSubmodule R X (twoSetCover U V hUV) k)
      ⟶ ModuleCat.of R ↥(subChainSubmodule R X (U : Set X) k) := routeU R U V hUV k
  let rV' : ModuleCat.of R ↥(smallChainSubmodule R X (twoSetCover U V hUV) k)
      ⟶ ModuleCat.of R ↥(subChainSubmodule R X (V : Set X) k) := routeV R U V hUV k
  let iU' : ModuleCat.of R ↥(subChainSubmodule R X (U : Set X) k)
      ⟶ ModuleCat.of R ↥(smallChainSubmodule R X (twoSetCover U V hUV) k) :=
    (mvInclU_small R U V hUV).f k
  let iV' : ModuleCat.of R ↥(subChainSubmodule R X (V : Set X) k)
      ⟶ ModuleCat.of R ↥(smallChainSubmodule R X (twoSetCover U V hUV) k) :=
    (mvInclV_small R U V hUV).f k
  let iUVU' : ModuleCat.of R ↥(subChainSubmodule R X ((U : Set X) ∩ (V : Set X)) k)
      ⟶ ModuleCat.of R ↥(subChainSubmodule R X (U : Set X) k) := (mvInclUV_U R U V).f k
  let iUVV' : ModuleCat.of R ↥(subChainSubmodule R X ((U : Set X) ∩ (V : Set X)) k)
      ⟶ ModuleCat.of R ↥(subChainSubmodule R X (V : Set X) k) := (mvInclUV_V R U V).f k
  let pUV' : ModuleCat.of R ↥(subChainSubmodule R X (V : Set X) k)
      ⟶ ModuleCat.of R ↥(subChainSubmodule R X ((U : Set X) ∩ (V : Set X)) k) :=
    projVtoUV R U V k
  have key : ((-(biprod.snd ≫ pUV')) ≫ biprod.lift iUVU' (-iUVV')
      + biprod.desc iU' iV' ≫ biprod.lift rU' rV')
      = 𝟙 (ModuleCat.of R ↥(subChainSubmodule R X (U : Set X) k)
        ⊞ ModuleCat.of R ↥(subChainSubmodule R X (V : Set X) k)) := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    -- strike 56: runs 46308158269's :572/:573/:576/:578 receipts — the corner
    -- goals delivered by the two `hom_ext` applications are the unreduced
    -- `(inl/inr ≫ (F + G)) ≫ fst/snd = (inl/inr ≫ 𝟙) ≫ fst/snd` (the receipts'
    -- own displays), so the strike-55 bare `exact`s of the component lemmas
    -- type-matched against nothing, and the `iV' ≫ rU'` pattern was genuinely
    -- absent.  Each corner now performs the categorical algebra explicitly:
    -- distribute over `+`, peel `inl/inr ≫ F` through `assoc`/`comp_neg` to the
    -- `inl ≫ snd = 0` / `inr ≫ snd = 𝟙` iota laws, collapse by `zero_comp`,
    -- reduce `inl/inr ≫ G` by `inl_desc`/`inr_desc` + `lift_fst`/`lift_snd`,
    -- and only then hand the residual to the component lemma (via the
    -- zeta-tolerant `exact`/`rw [h']`-bridge over the let-aliases).
    -- strike 57: run 46341787645's :625/:631/:637/:645 receipts — the
    -- strike-56 corner chains died on `Preadditive.comp_neg` because the
    -- pin's `Category.assoc` runs LEFT-to-RIGHT (`(f ≫ g) ≫ h = f ≫ g ≫ h`):
    -- the strike-56 forward-assoc folded `fst` INTO the summand instead of
    -- peeling `inl` off F, so the `inl ≫ (-X)` shape that comp_neg needs was
    -- never exposed (the receipt's own `?f ≫ (-?g)` pattern-miss displays).
    -- The peeling steps are now `← Category.assoc` (right-to-left), the
    -- final reparenthesization before lift_fst/lift_snd is forward.
    · rw [Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc,
          Preadditive.comp_neg, ← Category.assoc, biprod.inl_snd, zero_comp,
          neg_zero, zero_comp, zero_comp, ← Category.assoc, biprod.inl_desc,
          Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inl_fst,
          zero_add]
      exact mvInclU_small_comp_routeU R U V hUV k
    · rw [Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc,
          Preadditive.comp_neg, ← Category.assoc, biprod.inl_snd, zero_comp,
          neg_zero, zero_comp, zero_comp, ← Category.assoc, biprod.inl_desc,
          Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inl_snd,
          zero_add]
      exact mvInclU_small_comp_routeV R U V hUV k
    · rw [Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc,
          Preadditive.comp_neg, ← Category.assoc, biprod.inr_snd, Category.id_comp,
          Category.assoc, biprod.lift_fst, Preadditive.neg_comp, ← Category.assoc,
          biprod.inr_desc, Category.assoc, biprod.lift_fst, Category.comp_id,
          biprod.inr_fst]
      have h' : iV' ≫ rU' = pUV' ≫ iUVU' := mvInclV_small_comp_routeU R U V hUV k
      rw [h']
      exact neg_add_cancel _
    · rw [Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc,
          Preadditive.comp_neg, ← Category.assoc, biprod.inr_snd, Category.id_comp,
          Category.assoc, biprod.lift_snd, Preadditive.neg_comp_neg,
          ← Category.assoc, biprod.inr_desc, Category.assoc, biprod.lift_snd,
          Category.comp_id, biprod.inr_snd]
      exact projVtoUV_inclUV_V_add_inclV_routeV R U V hUV k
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
      -- strike 55: run 46288891756's :608 receipt — rw [hmv] lands, then the
      -- hcomp rewrite starves: the goal's left factor is `(Iso.refl _).hom`,
      -- not `𝟙` (kabstract does not unfold Iso.refl).  The face closes by a
      -- calc: id_comp at default transparency eats the refl, and the right
      -- side is the degree-k component of mvLeftChainMap by rfl.
      have eS : ((HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) k).mapShortComplex.obj
          (mvShortComplex R U V hUV)).f
          = (biprod.lift (mvInclUV_U R U V) (-(mvInclUV_V R U V))).f k := rfl
      rw [eS]
      calc (Iso.refl _).hom ≫ biprod.lift ((mvInclUV_U R U V).f k) (-(mvInclUV_V R U V).f k)
          = biprod.lift ((mvInclUV_U R U V).f k) (-(mvInclUV_V R U V).f k) :=
            Category.id_comp _
        _ = (biprod.lift (mvInclUV_U R U V) (-(mvInclUV_V R U V))).f k ≫
            (HomologicalComplex.biprodXIso (subChainComplex R X ↑U) (subChainComplex R X ↑V) k).hom := by
          -- strike 57: run 46341787645's :726 receipt — the strike-56 have-wrap
          -- did not cure the pathology: passing the chain maps as EXPLICIT
          -- arguments to the local biprodXIso_lift_f lands `mvInclUV_U R U V`
          -- in the implicit `K` slot (the elaborator's postponed-unification
          -- order, reproduced identically with and without the expected type).
          -- The lemma is now applied by `rw` with no arguments at all — the
          -- pattern `(biprod.lift ?a ?b).f ?k ≫ (biprodXIso ?L ?M ?k).hom`
          -- instantiates purely from the goal's own spelling, and the step
          -- closes on the produced `biprod.lift (a.f k) (b.f k)` by rfl.
          rw [biprodXIso_lift_f]
          -- strike 58: run 46343673412's :723 receipt — the rw lands but leaves
          -- `biprod.lift ((mvInclUV_U).f k) (-(mvInclUV_V).f k) = biprod.lift
          -- ((mvInclUV_U).f k) ((-mvInclUV_V).f k)`: the neg-of-component vs the
          -- component-of-neg.  At the pin the HomologicalComplex-hom neg is
          -- componentwise by construction, so the two spellings are defeq at
          -- default transparency and a bare rfl closes them.
          rfl)
    (by
      -- strike 55: run 46288891756's :620 receipt — the same hcomp starvation
      -- plus the mixed `.X k`-vs-`ModuleCat.of ↥` iso arguments in the full
      -- error display.  The refl is eaten by comp_id (spelled in the goal's
      -- own X₃ terms), the S-side is the degree-k component of
      -- mvRightChainMap by rfl, and the pin's own biprodXIso_desc_f reversed
      -- rides hom_inv_id.
      have hmv : (mvSplitSC R U V hUV k).g
          = biprod.desc ((mvInclU_small R U V hUV).f k) ((mvInclV_small R U V hUV).f k) := rfl
      have eS : ((HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) k).mapShortComplex.obj
          (mvShortComplex R U V hUV)).g
          = (biprod.desc (mvInclU_small R U V hUV) (mvInclV_small R U V hUV)).f k := rfl
      have e1 : (biprod.desc (mvInclU_small R U V hUV) (mvInclV_small R U V hUV)).f k
          ≫ (Iso.refl ((HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) k).mapShortComplex.obj
              (mvShortComplex R U V hUV)).X₃).hom
          = (biprod.desc (mvInclU_small R U V hUV) (mvInclV_small R U V hUV)).f k :=
        Category.comp_id _
      -- strike 56: run 46308158269's :666 receipt — `rw [e1]` starved on the
      -- instance-spelling gap: the goal's `(biprod.desc _ _).f k ≫ (Iso.refl
      -- _).hom` came from `eS`'s rewrite (mapShortComplex-X₃-spelled) while
      -- `e1`'s pattern elaborated in its own ascription (the receipt's "not
      -- type-correct under the implicit transparency level" note).  The face
      -- is closed by a calc of pure terms instead: `biprodXIso_desc_f`
      -- re-enters via `congrArg` (no kabstract), the hom/inv cancellation is
      -- `assoc` + `hom_inv_id` + `id_comp` on my own spellings, and the
      -- refl-side rides `e1.symm` at default-transparency unification.
      have hdf : (HomologicalComplex.biprodXIso (subChainComplex R X ↑U) (subChainComplex R X ↑V) k).inv
          ≫ (biprod.desc (mvInclU_small R U V hUV) (mvInclV_small R U V hUV)).f k
          = biprod.desc ((mvInclU_small R U V hUV).f k) ((mvInclV_small R U V hUV).f k) := by
        -- strike 57: run 46341787645's :757 receipt — the strike-56 explicit
        -- `_ _ _` application left the lemma's `k` binder unconsumed (the
        -- receipt's own `∀ (k : ℕ)` display) and the metavars unassigned.  The
        -- no-argument `rw` instantiates the lemma from the have's own
        -- ascription instead: the LHS pattern matches and the produced RHS is
        -- the have's RHS verbatim, so the rw self-closes.
        rw [biprodXIso_desc_f]
      rw [hmv, eS]
      calc (HomologicalComplex.biprodXIso (subChainComplex R X ↑U) (subChainComplex R X ↑V) k).hom
          ≫ biprod.desc ((mvInclU_small R U V hUV).f k) ((mvInclV_small R U V hUV).f k)
          = (HomologicalComplex.biprodXIso (subChainComplex R X ↑U) (subChainComplex R X ↑V) k).hom
              ≫ ((HomologicalComplex.biprodXIso (subChainComplex R X ↑U)
                  (subChainComplex R X ↑V) k).inv
                ≫ (biprod.desc (mvInclU_small R U V hUV) (mvInclV_small R U V hUV)).f k) :=
            congrArg (fun Y => (HomologicalComplex.biprodXIso (subChainComplex R X ↑U)
              (subChainComplex R X ↑V) k).hom ≫ Y) hdf.symm
        _ = ((HomologicalComplex.biprodXIso (subChainComplex R X ↑U)
              (subChainComplex R X ↑V) k).hom
            ≫ (HomologicalComplex.biprodXIso (subChainComplex R X ↑U)
                (subChainComplex R X ↑V) k).inv)
            ≫ (biprod.desc (mvInclU_small R U V hUV) (mvInclV_small R U V hUV)).f k :=
            (Category.assoc _ _ _).symm
        _ = (biprod.desc (mvInclU_small R U V hUV) (mvInclV_small R U V hUV)).f k := by
            rw [Iso.hom_inv_id, Category.id_comp]
        _ = (biprod.desc (mvInclU_small R U V hUV) (mvInclV_small R U V hUV)).f k
              ≫ (Iso.refl ((HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) k).mapShortComplex.obj
                  (mvShortComplex R U V hUV)).X₃).hom := e1.symm)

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