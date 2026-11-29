# Strike 54 design — from runs 46238021614 (port) + 46238022954 (fence)

Root cause (unified): the `.X k`-spelling vs `ModuleCat.of ↥(subChainSubmodule …)`-spelling
of the same objects. Morphisms from `.f k`-projections carry `.X`-spelled types; the
route/restrictKeep-productions carry `ModuleCat.of ↥`-spelled types. Every composite between
the two spellings is type-incorrect at implicit transparency, choking every rw/simp pattern
elaboration (the "Note: The target expression is not type-correct under the implicit
transparency level" receipts at :285, :418, :516, :583, :593).

## Fixes per site

1. **Five element-route proofs** (mvInclU_small_comp_routeU/routeV, mvInclV_small_comp_routeU,
   mvInclUV_V_comp_projVtoUV, projVtoUV_inclUV_V_add_inclV_routeV):
   - After `ext c`, ascribe `have hc : subChainSubmodule R X <S> k := c` (c's type is the
     `.X`-carrier; the submodule-subtype ascription is defeq at default transparency).
   - ALL haves + the `show` in `hc`-terms (the `(c : singularChainGroup)`-ascriptions
     double-coe and FAIL — the receipts' :252/:254/:255/:278/:280 Type-mismatches).
   - REPLACE `simp only [ModuleCat.hom_comp, LinearMap.comp_apply]` with the rfl-bridge
     `have e1 : <composite.hom hc : base> = <routeU.hom (f.hom hc) : base> := rfl`
     (the element-level app-distribution IS rfl at default transparency; the simp-lemma
     route chokes on the mixed composite).
   - Then `rw [e1]`, then the restrictKeep_val-application as an ascribed `have e2 := …`
     (statement written in the goal's own terms), `rw [e2]`, then `rw [hval, hkeeps]`.

2. **mvSplit_f_r's key** (:396): `… ≫ -(biprod.snd ≫ projVtoUV R U V k)` is a PARSE ERROR
   (prefix-neg at 75 cannot start the ≫-arg at 80 unparenthesized) — write
   `… ≫ (-(biprod.snd ≫ projVtoUV R U V k))` with explicit parens.

3. **mvSplit_s_g's key + mvSplit_id's key** (:418/:516): the lift/desc-args' types are
   spelling-mixed INSIDE the key-statement — introduce re-spelled morphism-aliases first:
   ```lean
   have rU' : ModuleCat.of R ↥(smallChainSubmodule R X (twoSetCover U V hUV) k)
       ⟶ ModuleCat.of R ↥(subChainSubmodule R X (U : Set X) k) := routeU R U V hUV k
   have iU' : ModuleCat.of R ↥(subChainSubmodule R X (U : Set X) k)
       ⟶ ModuleCat.of R ↥(smallChainSubmodule R X (twoSetCover U V hUV) k) :=
     (mvInclU_small R U V hUV).f k
   -- (and rV', iV'; the key stated in the aliases — uniform spelling)
   ```
   For mvSplit_id's corners: the same alias-set; the corner-simp-set must ALSO include the
   component lemmas (they are green as statements; their LHS-spellings are the
   `(mvInclU_small).f k ≫ routeU …`-forms — with aliases, add the alias-versions as
   additional simp-args or pre-rewrite aliases back).
   The mvSplit_s_g element-route inside its key: the SAME hc-pattern (x : the
   small-mod-carrier → `have hx : smallChainSubmodule R X (twoSetCover U V hUV) k := x`).

4. **mvEvalIso's faces** (:583/:593): the `Category.id_comp`-rw pattern `𝟙 ?m ≫ ?f` IS
   present but the 𝟙's type is `(eval-obj).X₁`-spelled vs the lift-term's
   `.X`-spelled source — the SAME war. Fix: replace the `Category.id_comp`-rw with the
   rfl-bridge have (the id-comp-app IS rfl at default):
   `have eid : 𝟙 ((HomologicalComplex.eval …).mapShortComplex.obj (mvShortComplex …)).X₁ ≫ (mvSplitSC …).f = (mvSplitSC …).f := rfl` — hmm, prefer
   encapsulated-key: state each face as a fully-alias-spelled key and `exact` it.

5. **PrismOperator edge_vtx_zero/one** (fence :173:75/:211:75 — true unsolved residuals,
   the try-wraps un-masked them): the simp-batteries use the DEPRECATED
   `stdSimplexHomeomorphUnitInterval` (renamed `StdSimplex.homeomorphI` at this pin,
   deprecated 2026-08-29). The closing lemma is `StdSimplex.homeomorphI_single_zero`/`…_single_one`
   (rfl-lemmas: `homeomorphI ⟨_, single_mem_stdSimplex _ 0⟩ = 0`). Rebuild the
   hedge-branch-1's simp with the NEW names + `homeomorphI` + its pointwise lemmas.
   The full residual goal displays are in the fence artifact (runs 46238022954) — both
   sides are toSSetObjEquiv-unfolded `Equiv.ulift.trans (homEquiv.trans (continuousMapCongr …))`
   wrappers applied at a✝; the LHS-inner is the vertex-precomposed
   `stdSimplex.map ⇑(SimplexCategory.Hom.toOrderHom ((unop m).const ⦋0⦌ 0))` and the
   RHS-inner is `x.down ≫ TopCat.ofHom (ContinuousMap.const ↑X 0)`.

## State at strike-54 start
- HEAD = 4af35702 (strike 53), both lanes dispatched at that SHA.
- GREEN already: SmallChainsHomologyInjectivity (strike 50), SimplicialObjectChainHomotopy
  (strike 51), PrismOperator's homotopyMap_zero/one + hfst/hsnd (strike 51),
  MayerVietorisSES's biprodXIso_lift_f/desc_f (strike 52).
- Port lane's ONLY blocker: MayerVietorisSES. Fence blockers: MayerVietorisSES + the two
  edge_vtx residuals.
- Receipts archived: /home/z/strike53/ (port+fence logs), /home/z/strike52/, /home/z/strike51/,
  /home/z/strike50/. Vault: /home/z/vault/hc-repo-full.bundle (sha a51e0d27… at strike 50;
  rebuild after next green).
- Token: /home/z/bag/extracted/erdos-zipbag/secrets/ghtoken.txt (VERIFIED LIVE).
