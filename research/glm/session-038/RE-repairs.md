# R-E repairs — `GLMProposed/GLMS38W10.lean` (session 038)

Input: CI run 53136199770, commit c8ddc1d3, 59 errors in
`work/ci-logs/run16/GLMProposed.GLMS38W10/full.log` (lines 13007-13397).
No Lean toolchain locally: every fix below is UNCOMPILED here and must be confirmed by CI.

## Root cause (correction to the brief)

The committed file DID have 7 `open` lines (not zero), but it was missing 5 of W06's 12
namespaces and 2 further namespaces. That made `HodgeBigradedBettiData` (Stage2G),
`codimensionCycles` (Stage2D), `RationalSingularCohomology` (Stage2F),
`rationalHodgeSubspace` (Stage2G), `graphCorrespondence` (nested namespace
`GSTClassicalHodgeFiniteClosedCorrespondence.FiniteClosedCorrespondence`, FCC.lean:80-276),
`pointResidueWeight` / `nativePointPushforward` / `pointPushforwardPresentation`
(`GSTClassicalHodgeProjectivePointTransport`) unknown; autoImplicit turned them into junk.

Fix: the `open` block of W06 copied verbatim (12 lines), plus
`open GSTClassicalHodgeProjectivePointTransport` and
`open GSTClassicalHodgeFiniteClosedCorrespondence.FiniteClosedCorrespondence`.
Both namespaces exist in repo files (PointTransport.lean:47, Operator.lean:91).

## Per error -> cause -> fix

| Log line(s) | Cause | Fix |
|---|---|---|
| 44:50, 50:4, 55:4, 62:42 (x2), 189-190, 207-208, 224:61, 226-227, 238-242, 259-260, 295-296, 319-321 | missing `open`s (see above) | opens added |
| 113:5, 126:5, 127:6, 141:8, 165:25, 165:64, 294:40, 317:40 (`graphCorrespondence`, `pointResidueWeight` unknown) | nested / unopened namespaces | opens added |
| 51:2, 56:2, 245:6, 262:6, 277:4, 279:6, 298:6, 323:6 (`W.sum` "Function expected") | `List.sum` takes no function in this Mathlib (`List α → α`) | every sum rewritten as `(l.map f).sum`, W06's form; `wordPointImage`/`wordPointAction` marked `noncomputable` (they use noncomputable `nativePointImage`/`cycleClass`) |
| 66:4 (`simp` max recursion depth) | cascade of the `List.sum` junk | proof rewritten: `nil` by `simp only [..., map_zero]`; `cons` by two `rfl` steps `wordPointImage (a::t) = a • K.image + wordPointImage t` then `rw [map_add, map_smul, ih]` |
| 75:65 (`H` unknown), 74:66 unsolved | cascade + syntax error below | proof rewritten mirroring W06's `word_eval_of_letters`: `obtain ⟨q, R⟩ := w`, `have ha := (R.realizes_on_points x).symm`, `change` to `(q • R.operatorPair.cohomologyOperator pt) + (realizedWordPair t).cohomologyOperator pt`, `rw [operatorPair_cohomology, ha, ih]`, `simp only [wordPointAction, List.map_cons, List.sum_cons]` |
| 80:9 `unexpected token '('` | `(q, R)` is not a legal pattern in `induction ... with \| cons` | replaced by `cons w t ih` + `obtain ⟨q, R⟩ := w` |
| 113-132 block (`split` / `simp` proof of the two graph lemmas) | could not be verified; made robust | `graph_nativePointImage_eq_zero`: `rw [graphCorrespondence_nativePointImage_eq, nativePointPushforward, pointPushforwardPresentation_eq_zero, realizeFiniteCodimensionPresentation, Finsupp.sum, Finsupp.support_zero, Finset.sum_empty]`; `_eq_smul`: same with `pointPushforwardPresentation_eq_single` + `realizeFiniteCodimensionPresentation_single` |
| 168:8, 177:8, 284:13, 308:2, 342-356 unknown constants | cascade | resolved by the above |
| (not in log, hidden) `rw [dif_pos h, hstratum x h]`, `rw [dif_neg h, hoff x h]` | `H.cycleClass p (m • z)` / `H.cycleClass p 0` are NOT definitionally `m • cl z` / `0` for a variable `LinearMap` | `map_smul` / `map_zero` now rewritten explicitly (`simp only [dif_pos h, map_smul]`), then `exact hstratum x h` / `exact hoff x h` |
| (not in log, hidden) `rw [hW', LinearMap.smulRight_apply]` in `licensed_of_graph_word` | after `refine ⟨⟨W', hW'⟩, ?_⟩` the goal mentions the operator `A`, not `(realizedWordPair W')`, so `hW'` is not in the goal | `rw [LinearMap.smulRight_apply]` only (exactly W06's green `licensed_of_pointIdentityToWord`) |
| 269:2 (`choose` shape error) | cascade | made robust: `have h : ∀ i, ∃ T, (K i).RealizesAmbientOnPoints (H := H) T := hlet` (defeq unfold) then `choose T hK using h` |

## Statement changes

None in meaning. Purely syntactic: `List.sum l f` -> `(l.map f).sum` in
`wordPointImage`, `wordPointAction`, `hspec` of `point_identity_of_carrier_word`,
`point_identity_of_word`, `graph_word_pointAction`, `point_identity_of_graph_word`,
`licensed_of_graph_word`. A REPAIR NOTE was added to the module docstring.
`#print axioms` block kept (15 lines). No sorry/admit/native_decide/axiom/opaque/maxHeartbeats.
All introduced Mathlib names (`Finsupp.support_zero`, `Finset.sum_empty`, `dif_pos`, `dif_neg`,
`map_zero`, `map_smul`, `List.map_cons`, `List.sum_cons`, `LinearMap.zero_apply`) occur in repo `.lean` files.

## UNFIXED / risks (cannot compile locally)

1. `simp only [wordPointAction]` / `simp only [wordPointImage]` unfold a plain `def` by its
   equation lemma (lines 88, 129, 180 of the new file). Standard, but unverified here.
2. `change (q • R.operatorPair.cohomologyOperator pt) + ...` relies on `LinearMap.smul_apply`
   and `LinearMap.add_apply` being definitional (they are `rfl`); same kind of `change` as W06.
3. `point_identity_of_word`: `hlet` is unfolded by defeq (`have h : ... := hlet`); if Lean
   rejects the ascription, replace by `simp only [IsCarrierLetter] at hlet; choose T hK using hlet`.
4. The opens `GSTClassicalHodgeProjectivePointTransport` and the nested
   `...FiniteClosedCorrespondence.FiniteClosedCorrespondence` bring extra short names into scope;
   no ambiguity is used in the file, but unverified.
