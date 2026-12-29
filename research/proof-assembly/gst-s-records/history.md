# HC-PROOF · October through December 2026

## Coverage

I retrieved the full Git history of [kyo-oo/HC-PROOF](https://github.com/kyo-oo/HC-PROOF) and traversed every committed tree whose committer timestamp fell in the interval 1 October through 31 December 2026 UTC, as available at retrieval. I processed the complete text of each distinct Lean blob. This includes inherited files and versions subsequently removed. This is a full-text search and declaration index with a focused proof review. I did not independently check 1.84 million lines of proof by hand or run Lean on every historical version.

| UTC month | Commits | Distinct Lean file contents present |
| --- | ---: | ---: |
| October | 2,983 | 2,680 |
| November | 1,081 | 1,667 |
| December | 564 | 1,832 |
| Combined, deduplicated | 4,628 | 4,415 |

The clone exposed 116 branch heads. 72 heads were last updated in September. The 4,628 commits are selected by date over all available refs. There were 1,610 distinct Lean paths, 1,835,429 lines across distinct versions, and 3,040 versions absent at the integration tip. A path can correspond to many versions and one blob can have several names. Local experimental work from previous responses was excluded.

## What survived comparison with the original target

The acceptance statement is [GSTHodgeProofSpine.GSTHypothesis](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTHodgeProofSpine.lean#L15-L16). Its [one-fold law](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTHodgeSingleHypothesisOrbitCore.lean#L21-L34) needs one realized word and one algebraic seed at each weight. Their orbit has to cover the full fiber. The word is a [list of weighted realized correspondences](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean#L202-L208). A nested operator expression requires a separate proof that it qualifies.

### October

* [October 4 · The handwritten Π branch](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTClassicalHodgeHandwrittenPiEquationDerivation.lean#L107-L132) expands a target from a live coordinate. The [actual cycle theorem](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTClassicalHodgeHandwrittenPiEquationDerivation.lean#L246-L262) takes live-branch landing in the geometric orbit as an input.
* [October 16 · Descent](https://github.com/kyo-oo/HC-PROOF/blob/376c8e88/GSTUniversalChowRetractToTarget.lean) uses a source world, a Hodge section and the native and Betti maps. The retraction returns representatives from the source world. It leaves their existence there to be established.
* [October 21 · The user's correction](https://github.com/kyo-oo/HC-PROOF/commit/d08927ad) asks for topology and full fiber multiplicity. The scalar cosmic address loses independent diagonal directions. The earlier assumption of algebraicity for a topology experiment cannot enter the proof as a premise.
* [October 22 · Signed return](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/research/derivations/GST_nonlinear_antideck_chow_source_birth_2026-10-22.tex#L53-L135) supplies actual scheme equations. [The corresponding Lean theorem](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTPolarizedHodgeResidualEnergy.lean#L877-L910) calculates the period. The distinction between the two is essential. The new construction in this package changes which roots must split to obtain component selection in higher codimension.

### November

* [November 10 · Connected navigation](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTCardinalConnectedNavigation.lean#L37-L81) composes native and Hodge actions through the edge square. The field class_natural must hold on the actual edge. Counting worlds does not prove it.
* [Part 1 · Original fold](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTCardinalWorldHodgeStarPart1.lean#L67-L133) sends the owner's sum of the first and second iterates through the class map. The same file proves all finite words stay in the canonical range. This is why the signed product is formed upstairs before returning to X.
* [Image 3 · Original F](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTImageThreeNativeFCompiler.lean#L43-L84) activates the SURVIVE term by Navigation. The commutator has an exact value at the fixed cell. The geometric [matrix realization](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTOriginalXNativePhysicalNavigationBridge.lean#L1-L24) uses an intersection frame.
* [November 14 · Spanning](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTHypothesisSpanningProof.lean) checks the owner's wave. Transport of that calculation to a world requires the frame. No fixed number of cells can be substituted for arbitrary original multiplicity.

### December

* [December 9 · Mixed worlds](https://github.com/kyo-oo/HC-PROOF/commit/cc90b751) joins the binary and ternary labels. The [geometry theorem](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTCardinalTernaryGeometryReturn.lean#L74-L97) takes the return law, capacity inequality and realized operator supply. The new calculation in this package uses separate marker and counter observations for actual incidences. It does not infer a surplus of Hodge labels.
* [Canonical data](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTCanonicalGenuineFamily.lean#L189-L236) include the bigrading, cycle map and their geometric laws. [Universal assembly](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTUniversalGenuineClosure.lean#L387-L407) takes both fiber finiteness and live chart discharge. [The one-line theorem](https://github.com/kyo-oo/HC-PROOF/blob/ded34934bebe77465211c96f8dd44721aa745bd8/GSTHypothesisChartDischargeUniversal.lean#L750-L768) still asks for discharge on every other scheme.
* [December 26 · Additional branch](https://github.com/kyo-oo/HC-PROOF/commit/faa2369c61e681806a3c224b1c303ea0944798c0) proves bounded flux relaxation, sharp charge attainment, pruning and incidence identities. Those statements concern the carry process. They do not assert that a chosen rational Hodge direction is returned by a native component.

## Extended scan

The [later lexical index](GST-all-Lean-versions.csv) covers 5,626 distinct Lean contents across 6,022 commits, including 1,211 versions absent from the first scan. The witness column identifies one commit per blob. Topic counts are search aids only.
