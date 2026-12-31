import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
import HamSandwich.SphereOddDegree.AlgebraicTopology.Backports.StdSimplexOneBridge
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-! Generalize the owner's verified PrismSimplicialHomotopy from a
continuous-map cylinder to any actual simplicial cylinder map with
its independently verified endpoints. This permits simplex-dependent
vertex interpolation without inventing a global topological homotopy.
The combinatorial proof is transported from the owner's HamSandwich
prism file, with the same endpoint/sign identities. -/
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
noncomputable section
namespace GSTNativeSimplicialPrism
variable {S T : SSet.{0}} {f g : S ⟶ T}

def vtx (S : SSet.{0}) (j : Fin 2) : S ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)
def sect (S : SSet.{0}) (j : Fin 2) : S ⟶ S ⨯ Δ[1] :=
  Limits.prod.lift (𝟙 S) (vtx S j)

/-- The degree-`n`, index-`i` component of the combinatorial simplicial homotopy
obtained from the singular cylinder of a topological homotopy. -/
noncomputable def prismH (K : S ⨯ Δ[1] ⟶ T) {n : ℕ}
    (i : Fin (n + 1)) :
    (S) _⦋n⦌ ⟶ (T) _⦋n + 1⦌ :=
  ↾fun x =>
    SSet.yonedaEquiv
      (prod.lift
        (SSet.stdSimplex.map (SimplexCategory.σ i) ≫ SSet.yonedaEquiv.symm x)
        (SSet.yonedaEquiv.symm (stdSimplex.objMk₁ i.succ.castSucc))
        ≫ K)

/-- Fusion of two `stdSimplex` maps.  Private restatement of `Functor.map_comp`
in the `SSet.stdSimplex` notation: the generic lemma's `Functor.map ?self ?f`
pattern cannot see through the `CosimplicialObject SSet` abbreviation that
`SSet.stdSimplex.map` carries (not type-correct at the instance transparency
that rewrite traversal uses — the strike-77 :120-family receipts). -/
private lemma stdSimplex_map_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    SSet.stdSimplex.map f ≫ SSet.stdSimplex.map g = SSet.stdSimplex.map (f ≫ g) :=
  (SSet.stdSimplex.map_comp f g).symm

private lemma stdSimplex_map_id (a : SimplexCategory) :
    SSet.stdSimplex.map (𝟙 a) = 𝟙 (SSet.stdSimplex.obj a) :=
  SSet.stdSimplex.map_id a

/-- SSet naturality of `SSet.yonedaEquiv`: applying a simplicial operator to a
simplex classified by `ψ` reclassifies it by precomposition. -/
lemma toSSet_map_yonedaEquiv {Z : SSet.{0}} {m k : ℕ}
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋k⦌) (ψ : Δ[k] ⟶ Z) :
    Z.map θ.op (SSet.yonedaEquiv ψ)
      = SSet.yonedaEquiv (SSet.stdSimplex.map θ ≫ ψ) :=
  -- the pin's own StdSimplex lemma (strike 76; the old FunctorToTypes.naturality
  -- dance died on the 2026-02-09 deprecation reshaping)
  SSet.yonedaEquiv_naturality θ ψ

/-- Unfolding of `prismH` via `SSet.yonedaEquiv_comp`: the prism component is the
cylinder applied to the classifying pair simplex. -/
lemma prismH_apply (K : S ⨯ Δ[1] ⟶ T) {n : ℕ} (i : Fin (n + 1))
    (x : (S) _⦋n⦌) :
    prismH K i x = (K).app (Opposite.op ⦋n + 1⦌)
      (SSet.yonedaEquiv (Limits.prod.lift
        (SSet.stdSimplex.map (SimplexCategory.σ i) ≫ SSet.yonedaEquiv.symm x)
        (SSet.yonedaEquiv.symm (SSet.stdSimplex.objMk₁ i.succ.castSucc)))) := by
  -- strike 79: the rw [prismH] leaves the ofHom-lambda unbeta-reduced; the
  -- yonedaEquiv_comp rewrite cannot traverse the Hom-structure application.
  show SSet.yonedaEquiv (Limits.prod.lift
        (SSet.stdSimplex.map (SimplexCategory.σ i) ≫ SSet.yonedaEquiv.symm x)
        (SSet.yonedaEquiv.symm (stdSimplex.objMk₁ i.succ.castSucc)) ≫ K)
    = (K).app (Opposite.op ⦋n + 1⦌)
      (SSet.yonedaEquiv (Limits.prod.lift
        (SSet.stdSimplex.map (SimplexCategory.σ i) ≫ SSet.yonedaEquiv.symm x)
        (SSet.yonedaEquiv.symm (SSet.stdSimplex.objMk₁ i.succ.castSucc))))
  rw [SSet.yonedaEquiv_comp]

/-- The classifying pair simplex of `prismH K i x`, mapped by a simplicial
operator `θ`, is the pair simplex with components precomposed by `θ`. -/
lemma prod_lift_map {m k : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋k⦌)
    (a : Δ[k] ⟶ S) (b : Δ[k] ⟶ Δ[1]) :
    (S ⨯ Δ[1]).map θ.op
        (SSet.yonedaEquiv (Limits.prod.lift a b))
      = SSet.yonedaEquiv (Limits.prod.lift
          (SSet.stdSimplex.map θ ≫ a) (SSet.stdSimplex.map θ ≫ b)) := by
  rw [toSSet_map_yonedaEquiv, Limits.prod.comp_lift]

/-- `yonedaEquiv.symm` naturality: precomposition by a simplicial operator is
reindexing of the classified simplex. -/
lemma yonedaEquiv_symm_natural {Z : SSet.{0}} {m k : ℕ}
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋k⦌) (t : Z.obj (Opposite.op ⦋k⦌)) :
    SSet.stdSimplex.map θ ≫ SSet.yonedaEquiv.symm t
      = SSet.yonedaEquiv.symm (Z.map θ.op t) := by
  rw [show Z.map θ.op t
        = SSet.yonedaEquiv (SSet.stdSimplex.map θ ≫ SSet.yonedaEquiv.symm t) from by
      conv_lhs => rw [← SSet.yonedaEquiv.apply_symm_apply t]
      rw [toSSet_map_yonedaEquiv],
    SSet.yonedaEquiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
/-- `objMk₁ 0` is the degenerate simplex concentrated at vertex `1` of `Δ[1]`. -/
lemma objMk₁_zero_eq_const (n : ℕ) :
    SSet.stdSimplex.objMk₁ (0 : Fin (n + 2)) = SSet.stdSimplex.const 1 1 (Opposite.op ⦋n⦌) := by
  apply SSet.stdSimplex.objEquiv.injective
  rw [SSet.stdSimplex.objEquiv_objMk₁,
    show SSet.stdSimplex.objEquiv (SSet.stdSimplex.const 1 1 (Opposite.op ⦋n⦌))
        = SimplexCategory.Hom.mk (OrderHom.const (Fin (⦋n⦌.len + 1)) 1) from
      SSet.stdSimplex.objEquiv.apply_symm_apply _]
  apply SimplexCategory.Hom.ext
  ext j
  simp [SimplexCategory.toMk₁]

set_option maxHeartbeats 1000000 in
/-- `objMk₁ (last)` is the degenerate simplex concentrated at vertex `0` of `Δ[1]`. -/
lemma objMk₁_last_eq_const (n : ℕ) :
    SSet.stdSimplex.objMk₁ (Fin.last (n + 1)) = SSet.stdSimplex.const 1 0 (Opposite.op ⦋n⦌) := by
  apply SSet.stdSimplex.objEquiv.injective
  rw [SSet.stdSimplex.objEquiv_objMk₁,
    show SSet.stdSimplex.objEquiv (SSet.stdSimplex.const 1 0 (Opposite.op ⦋n⦌))
        = SimplexCategory.Hom.mk (OrderHom.const (Fin (⦋n⦌.len + 1)) 0) from
      SSet.stdSimplex.objEquiv.apply_symm_apply _]
  apply SimplexCategory.Hom.ext
  ext j
  simp [SimplexCategory.toMk₁, Fin.castSucc_lt_last]

set_option maxHeartbeats 1000000 in
lemma prism_id_zero (K : S ⨯ Δ[1] ⟶ T) (h1 : sect S 1 ≫ K = g) (n : ℕ) :
    prismH K (0 : Fin (n + 1)) ≫ (T).δ 0
      = (g).app (Opposite.op ⦋n⦌) := by
  ext x
  show (prismH K (0 : Fin (n + 1)) ≫ (T).δ 0) x
      = ((g).app (Opposite.op ⦋n⦌)) x
  simp only [types_comp_apply, SimplicialObject.δ]
  rw [prismH_apply, ← CategoryTheory.NatTrans.naturality_apply (K)
      (SimplexCategory.δ (0 : Fin (n + 2))).op, prod_lift_map, ← SSet.yonedaEquiv_comp]
  conv_rhs => rw [← SSet.yonedaEquiv.apply_symm_apply x, ← SSet.yonedaEquiv_comp]
  refine congr_arg SSet.yonedaEquiv ?_
  rw [← h1]
  conv_rhs => rw [← Category.assoc]
  refine congr_arg (· ≫ K) ?_
  unfold sect
  rw [Limits.prod.comp_lift]
  refine congr_arg₂ Limits.prod.lift ?_ ?_
  · rw [← Category.assoc, stdSimplex_map_comp,
      SimplexCategory.δ_comp_σ_self' (by apply Fin.ext; simp),
      stdSimplex_map_id, Category.id_comp, Category.comp_id]
  · rw [yonedaEquiv_symm_natural,
      show (Δ[1] : SSet).map (SimplexCategory.δ (0 : Fin (n + 2))).op
          (SSet.stdSimplex.objMk₁ ((0 : Fin (n + 1)).succ.castSucc))
        = (Δ[1] : SSet).δ 0 (SSet.stdSimplex.objMk₁ ((0 : Fin (n + 1)).succ.castSucc)) from rfl,
      SSet.stdSimplex.δ_objMk₁_of_lt _ _ (by apply Fin.lt_def.mpr; simp)]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
    show _ = SSet.stdSimplex.const 1 1 (Opposite.op ⦋n⦌)
    rw [← objMk₁_zero_eq_const]
    congr 1

set_option maxHeartbeats 1000000 in
lemma prism_id_last (K : S ⨯ Δ[1] ⟶ T) (h0 : sect S 0 ≫ K = f) (n : ℕ) :
    prismH K (Fin.last n) ≫ (T).δ (Fin.last (n + 1))
      = (f).app (Opposite.op ⦋n⦌) := by
  ext x
  show (prismH K (Fin.last n) ≫ (T).δ (Fin.last (n + 1))) x
      = ((f).app (Opposite.op ⦋n⦌)) x
  simp only [types_comp_apply, SimplicialObject.δ]
  rw [prismH_apply, ← CategoryTheory.NatTrans.naturality_apply (K)
      (SimplexCategory.δ (Fin.last (n + 1))).op, prod_lift_map, ← SSet.yonedaEquiv_comp]
  conv_rhs => rw [← SSet.yonedaEquiv.apply_symm_apply x, ← SSet.yonedaEquiv_comp]
  refine congr_arg SSet.yonedaEquiv ?_
  rw [← h0]
  conv_rhs => rw [← Category.assoc]
  refine congr_arg (· ≫ K) ?_
  unfold sect
  rw [Limits.prod.comp_lift]
  refine congr_arg₂ Limits.prod.lift ?_ ?_
  · rw [← Category.assoc, stdSimplex_map_comp,
      SimplexCategory.δ_comp_σ_succ' (by apply Fin.ext; simp),
      stdSimplex_map_id, Category.id_comp, Category.comp_id]
  · rw [yonedaEquiv_symm_natural,
      show (Δ[1] : SSet).map (SimplexCategory.δ (Fin.last (n + 1))).op
          (SSet.stdSimplex.objMk₁ ((Fin.last n).succ.castSucc))
        = (Δ[1] : SSet).δ (Fin.last (n + 1)) (SSet.stdSimplex.objMk₁ ((Fin.last n).succ.castSucc)) from rfl,
      SSet.stdSimplex.δ_objMk₁_of_le _ _ (by apply Fin.le_def.mpr; simp)]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
    show _ = SSet.stdSimplex.const 1 0 (Opposite.op ⦋n⦌)
    rw [← objMk₁_last_eq_const]
    congr 1

lemma prism_id_succ_δ_castSucc_of_lt (K : S ⨯ Δ[1] ⟶ T)
    {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i ≤ j.castSucc) :
    prismH K j.succ ≫ (T).δ i.castSucc
      = (S).δ i ≫ prismH K j := by
  ext x
  show (prismH K j.succ ≫ (T).δ i.castSucc) x
      = ((S).δ i ≫ prismH K j) x
  simp only [types_comp_apply, SimplicialObject.δ]
  rw [prismH_apply, prismH_apply,
    ← CategoryTheory.NatTrans.naturality_apply (K)
      (SimplexCategory.δ i.castSucc).op, prod_lift_map]
  refine congr_arg ((K).app _) (congr_arg SSet.yonedaEquiv ?_)
  refine congr_arg₂ Limits.prod.lift ?_ ?_
  · rw [← yonedaEquiv_symm_natural, ← Category.assoc, ← Category.assoc,
      stdSimplex_map_comp, stdSimplex_map_comp, SimplexCategory.δ_comp_σ_of_le hij]
  · rw [yonedaEquiv_symm_natural]
    refine congr_arg SSet.yonedaEquiv.symm ?_
    rw [show (Δ[1] : SSet).map (SimplexCategory.δ i.castSucc).op
          (SSet.stdSimplex.objMk₁ j.succ.succ.castSucc)
        = (Δ[1] : SSet).δ i.castSucc (SSet.stdSimplex.objMk₁ j.succ.succ.castSucc) from rfl,
      SSet.stdSimplex.δ_objMk₁_of_lt _ _
        (Fin.castSucc_lt_castSucc_iff.mpr
          (Fin.lt_def.mpr (by
            have h1 := Fin.le_def.mp hij
            simp only [Fin.val_castSucc] at h1
            simp only [Fin.val_castSucc, Fin.val_succ]
            omega)))]
    exact congr_arg SSet.stdSimplex.objMk₁ (by apply Fin.ext; simp)

lemma prism_id_succ_δ_castSucc_succ (K : S ⨯ Δ[1] ⟶ T)
    {n : ℕ} (j : Fin (n + 1)) :
    prismH K j.succ ≫ (T).δ j.castSucc.succ
      = prismH K j.castSucc ≫ (T).δ j.castSucc.succ := by
  ext x
  show (prismH K j.succ ≫ (T).δ j.castSucc.succ) x
      = (prismH K j.castSucc ≫ (T).δ j.castSucc.succ) x
  simp only [types_comp_apply, SimplicialObject.δ]
  rw [prismH_apply, prismH_apply,
    ← CategoryTheory.NatTrans.naturality_apply (K) (SimplexCategory.δ j.castSucc.succ).op,
    ← CategoryTheory.NatTrans.naturality_apply (K) (SimplexCategory.δ j.castSucc.succ).op,
    prod_lift_map, prod_lift_map]
  refine congr_arg ((K).app _) (congr_arg SSet.yonedaEquiv ?_)
  refine congr_arg₂ Limits.prod.lift ?_ ?_
  · rw [← Category.assoc, ← Category.assoc, stdSimplex_map_comp, stdSimplex_map_comp,
      SimplexCategory.δ_comp_σ_self' (by apply Fin.ext; simp),
      SimplexCategory.δ_comp_σ_succ' rfl]
  · rw [yonedaEquiv_symm_natural, yonedaEquiv_symm_natural]
    refine congr_arg SSet.yonedaEquiv.symm ?_
    rw [show (Δ[1] : SSet).map (SimplexCategory.δ j.castSucc.succ).op
          (SSet.stdSimplex.objMk₁ j.succ.succ.castSucc)
        = (Δ[1] : SSet).δ j.castSucc.succ (SSet.stdSimplex.objMk₁ j.succ.succ.castSucc) from rfl,
      show (Δ[1] : SSet).map (SimplexCategory.δ j.castSucc.succ).op
          (SSet.stdSimplex.objMk₁ j.castSucc.succ.castSucc)
        = (Δ[1] : SSet).δ j.castSucc.succ (SSet.stdSimplex.objMk₁ j.castSucc.succ.castSucc) from rfl,
      SSet.stdSimplex.δ_objMk₁_of_lt _ _
        (Fin.castSucc_lt_castSucc_iff.mpr (by apply Fin.lt_def.mpr; simp)),
      SSet.stdSimplex.δ_objMk₁_of_le _ _ (le_of_eq (by apply Fin.ext; simp))]
    exact congr_arg SSet.stdSimplex.objMk₁ (by apply Fin.ext; simp)

lemma prism_id_castSucc_δ_succ_of_lt (K : S ⨯ Δ[1] ⟶ T)
    {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (hji : j.castSucc < i) :
    prismH K j.castSucc ≫ (T).δ i.succ
      = (S).δ i ≫ prismH K j := by
  ext x
  show (prismH K j.castSucc ≫ (T).δ i.succ) x
      = ((S).δ i ≫ prismH K j) x
  simp only [types_comp_apply, SimplicialObject.δ]
  rw [prismH_apply, prismH_apply, ← CategoryTheory.NatTrans.naturality_apply (K)
      (SimplexCategory.δ i.succ).op, prod_lift_map]
  refine congr_arg ((K).app _) (congr_arg SSet.yonedaEquiv ?_)
  refine congr_arg₂ Limits.prod.lift ?_ ?_
  · rw [← yonedaEquiv_symm_natural, ← Category.assoc, ← Category.assoc,
      stdSimplex_map_comp, stdSimplex_map_comp, SimplexCategory.δ_comp_σ_of_gt hji]
  · rw [yonedaEquiv_symm_natural]
    refine congr_arg SSet.yonedaEquiv.symm ?_
    rw [show (Δ[1] : SSet).map (SimplexCategory.δ i.succ).op
          (SSet.stdSimplex.objMk₁ j.castSucc.succ.castSucc)
        = (Δ[1] : SSet).δ i.succ (SSet.stdSimplex.objMk₁ j.castSucc.succ.castSucc) from rfl,
      SSet.stdSimplex.δ_objMk₁_of_le _ _
        (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr (le_of_lt hji))),
      Fin.castPred_castSucc]
    exact congr_arg SSet.stdSimplex.objMk₁ (by apply Fin.ext; simp)

lemma prism_id_comp_σ_castSucc_of_le (K : S ⨯ Δ[1] ⟶ T)
    {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) :
    prismH K j ≫ (T).σ i.castSucc
      = (S).σ i ≫ prismH K j.succ := by
  ext x
  show (prismH K j ≫ (T).σ i.castSucc) x
      = ((S).σ i ≫ prismH K j.succ) x
  simp only [types_comp_apply, SimplicialObject.σ]
  rw [prismH_apply, prismH_apply, ← CategoryTheory.NatTrans.naturality_apply (K)
      (SimplexCategory.σ i.castSucc).op, prod_lift_map]
  refine congr_arg ((K).app _) (congr_arg SSet.yonedaEquiv ?_)
  refine congr_arg₂ Limits.prod.lift ?_ ?_
  · rw [← yonedaEquiv_symm_natural, ← Category.assoc, ← Category.assoc,
      stdSimplex_map_comp, stdSimplex_map_comp, SimplexCategory.σ_comp_σ hij]
  · rw [yonedaEquiv_symm_natural]
    refine congr_arg SSet.yonedaEquiv.symm ?_
    rw [show (Δ[1] : SSet).map (SimplexCategory.σ i.castSucc).op
          (SSet.stdSimplex.objMk₁ j.succ.castSucc)
        = (Δ[1] : SSet).σ i.castSucc (SSet.stdSimplex.objMk₁ j.succ.castSucc) from rfl,
      SSet.stdSimplex.σ_objMk₁_of_lt _ _
        (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_succ_iff.mpr hij))]
    exact congr_arg SSet.stdSimplex.objMk₁ (by apply Fin.ext; simp)

lemma prism_id_comp_σ_succ_of_lt (K : S ⨯ Δ[1] ⟶ T)
    {n : ℕ} (i j : Fin (n + 1)) (hji : j ≤ i) :
    prismH K j ≫ (T).σ i.succ
      = (S).σ i ≫ prismH K j.castSucc := by
  ext x
  show (prismH K j ≫ (T).σ i.succ) x
      = ((S).σ i ≫ prismH K j.castSucc) x
  simp only [types_comp_apply, SimplicialObject.σ]
  rw [prismH_apply, prismH_apply, ← CategoryTheory.NatTrans.naturality_apply (K)
      (SimplexCategory.σ i.succ).op, prod_lift_map]
  refine congr_arg ((K).app _) (congr_arg SSet.yonedaEquiv ?_)
  refine congr_arg₂ Limits.prod.lift ?_ ?_
  · rw [← yonedaEquiv_symm_natural, ← Category.assoc, ← Category.assoc,
      stdSimplex_map_comp, stdSimplex_map_comp, SimplexCategory.σ_comp_σ hji]
  · rw [yonedaEquiv_symm_natural]
    refine congr_arg SSet.yonedaEquiv.symm ?_
    rw [show (Δ[1] : SSet).map (SimplexCategory.σ i.succ).op
          (SSet.stdSimplex.objMk₁ j.succ.castSucc)
        = (Δ[1] : SSet).σ i.succ (SSet.stdSimplex.objMk₁ j.succ.castSucc) from rfl,
      SSet.stdSimplex.σ_objMk₁_of_le _ _
        (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr hji))]
    exact congr_arg SSet.stdSimplex.objMk₁ (by apply Fin.ext; simp)

/-- Combinatorial simplicial homotopy from any genuine simplicial cylinder. -/
noncomputable def prismHomotopy (K : S ⨯ Δ[1] ⟶ T) (h0 : sect S 0 ≫ K = f) (h1 : sect S 1 ≫ K = g) :
    SimplicialObject.Homotopy f g where
  h i := prismH K i
  h_zero_comp_δ_zero n := prism_id_zero K h1 n
  h_last_comp_δ_last n := prism_id_last K h0 n
  h_succ_comp_δ_castSucc_of_lt i j hij := prism_id_succ_δ_castSucc_of_lt K i j hij
  h_succ_comp_δ_castSucc_succ j := prism_id_succ_δ_castSucc_succ K j
  h_castSucc_comp_δ_succ_of_lt i j hji := prism_id_castSucc_δ_succ_of_lt K i j hji
  h_comp_σ_castSucc_of_le i j hij := prism_id_comp_σ_castSucc_of_le K i j hij
  h_comp_σ_succ_of_lt i j hji := prism_id_comp_σ_succ_of_lt K i j hji


#print axioms prismHomotopy
end GSTNativeSimplicialPrism
