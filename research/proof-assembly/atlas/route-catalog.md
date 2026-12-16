# Route catalogue — 180 concrete research attacks and construction tasks

P0 = landing/reduction; P1 = research source attack; P2 = formalization/experiments; P3 = special-family benchmark. An open-source row is a work proposal, not a proved theorem. Existing-conditional and proved-reduction labels refer to the existing branch arguments within their premises; not independent kernel verification.

Each row names exact source files and classical tool IDs. Suggested declaration anchors are lexical retrieval hints, not assertions that the declaration proves the proposed law.

## P0

### R001 — Exact universal landing
**Status:** existing conditional. **New module candidate:** GSTCanonicalUniversalReceipt.lean.

**Inputs:** [GSTHodgeProofSpine](../../../GSTHodgeProofSpine.lean), [GSTHodgeSingleHypothesisOrbitCore](../../../GSTHodgeSingleHypothesisOrbitCore.lean), [GSTClassicalHodgeRealizedCorrespondenceKrylovFinale](../../../GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean).
**Declaration hints:** [closeFamily](../../../GSTHodgeProofSpine.lean#L28), [stage2G_of_GST](../../../GSTHodgeProofSpine.lean#L32), [GSTHypothesis](../../../GSTHodgeProofSpine.lean#L15), [exactHodge_of_one_GST_fold_orbit](../../../GSTHodgeSingleHypothesisOrbitCore.lean#L40), [finiteRationalCombination_of_one_GST_fold_orbit](../../../GSTHodgeSingleHypothesisOrbitCore.lean#L49), [nativeOrbit_cycleClass](../../../GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean#L99), [hodgeOrbit_algebraic](../../../GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean#L113).
**Classical tools:** C199, C201.

**Proposed law / composition:** Keep GSTHypothesis(data) unchanged; derive closeFamily and stage2G from closed native orbit certificate in every weight.
**Decisive test:** Reject abstract Hodge datum or hypothesis still in theorem premises.

### R002 — Canonical Hodge data firewall
**Status:** formalization. **New module candidate:** GSTCanonicalBettiCycleData.lean.

**Inputs:** [GSTGeometricRealizationStage2G](../../../GSTGeometricRealizationStage2G.lean), [GSTHodgeProofScope](../../../GSTHodgeProofScope.lean), [GSTClassicalHodgeGeometricCycleClassSpine](../../../GSTClassicalHodgeGeometricCycleClassSpine.lean).
**Declaration hints:** [bigradedBettiHodgeStatement_iff_explicit_witness](../../../GSTGeometricRealizationStage2G.lean#L163), [bigradedCycleSelector_spec](../../../GSTGeometricRealizationStage2G.lean#L215), [noOrbitLawForZeroCycleClass](../../../GSTHodgeProofScope.lean#L14), [GeometricCycleClassSpine](../../../GSTClassicalHodgeGeometricCycleClassSpine.lean#L60), [zeroCycleClassSpine](../../../GSTClassicalHodgeGeometricCycleClassSpine.lean#L162).
**Classical tools:** C001, C010, C013, C016, C002, C017, C018, C020.

**Proposed law / composition:** Construct actual Betti/Hodge/cycle-class data from smooth projective scheme and prove compatibility.
**Decisive test:** Zero-cycle-map alteration countermodel must be excluded by geometric construction.

### R003 — Primitive annihilator attack
**Status:** proved reduction. **New module candidate:** GSTPrimitiveResidualDetector.lean.

**Inputs:** [GSTOriginalXAllWeightsLefschetzResidual](../../../GSTOriginalXAllWeightsLefschetzResidual.lean), [GSTPolarizedHodgeResidualEnergy](../../../GSTPolarizedHodgeResidualEnergy.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean).
**Declaration hints:** [selectedLefschetzCycle_class](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L62), [residualProjector_class](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L135), [residual_orthogonal_to_algebraic_projection](../../../GSTPolarizedHodgeResidualEnergy.lean#L44), [nonalgebraic_primitive_forces_positive_residual_energy](../../../GSTPolarizedHodgeResidualEnergy.lean#L105), [primitive_twist_mod_ample](../../../GSTSpecialCutDefectBudget.lean#L555), [primitive_self_pairing](../../../GSTSpecialCutDefectBudget.lean#L28).
**Classical tools:** C005, C006, C007, C009.

**Proposed law / composition:** For each nonzero primitive class orthogonal to all actual cycles find one actual cycle with nonzero period; definiteness then eliminates residual.
**Decisive test:** Do not use alpha itself as algebraic probe.

### R004 — Middle-to-all noncircular codimension induction
**Status:** proved reduction. **New module candidate:** GSTMiddleSourceSpread.lean.

**Inputs:** [GSTPrimitiveMiddleHyperplaneRelative](../../../GSTPrimitiveMiddleHyperplaneRelative.lean), [GSTUniversalPrimitiveHyperplaneRelative](../../../GSTUniversalPrimitiveHyperplaneRelative.lean), [GSTOriginalXAllWeightsLefschetzResidual](../../../GSTOriginalXAllWeightsLefschetzResidual.lean).
**Declaration hints:** [primitive_middle_hyperplane_detection_zero](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L96), [relative_middle_image_eq_primitive_kernel](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L137), [SmoothMiddleHyperplaneBetti.primitive_iff_restriction_zero](../../../GSTUniversalPrimitiveHyperplaneRelative.lean#L85), [SmoothMiddleHyperplaneBetti.primitive_has_relative_betti_lift](../../../GSTUniversalPrimitiveHyperplaneRelative.lean#L109), [selectedLefschetzCycle_class](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L62), [nativeLefschetzProjector_idempotent_apply](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L73).
**Classical tools:** C005, C011, C013, C030, C150, C195.

**Proposed law / composition:** Prove middle primitive detection on 2p-folds then spread actual sources along middle fibers and push back, use lower p and above-middle Gysin.
**Decisive test:** Product carry that increases p is not a valid induction.

### R005 — Zero and top weight discharge
**Status:** proved reduction. **New module candidate:** GSTZeroTopWeightBridge.lean.

**Inputs:** [GSTHodgeTriangularDischarge](../../../GSTHodgeTriangularDischarge.lean), [GSTHodgeSingleHypothesisOrbitCore](../../../GSTHodgeSingleHypothesisOrbitCore.lean), [GSTClassicalHodgeExactClayStatement](../../../GSTClassicalHodgeExactClayStatement.lean).
**Declaration hints:** [zeroWordCertificate](../../../GSTHodgeTriangularDischarge.lean#L56), [gst_of_triangular](../../../GSTHodgeTriangularDischarge.lean#L93), [exactHodge_of_one_GST_fold_orbit](../../../GSTHodgeSingleHypothesisOrbitCore.lean#L40), [finiteRationalCombination_of_one_GST_fold_orbit](../../../GSTHodgeSingleHypothesisOrbitCore.lean#L49), [everyHodgeClassIsRationalAlgebraic_iff_stage2G](../../../GSTClassicalHodgeExactClayStatement.lean#L69), [rationalAlgebraic_iff_finiteRationalCombination](../../../GSTClassicalHodgeExactClayStatement.lean#L80).
**Classical tools:** C008, C192.

**Proposed law / composition:** Construct zero-word orbit on empty fiber and actual fundamental/point cycles on extremal weights.
**Decisive test:** Same canonical connected component and grading.

### R006 — Strict converse compiler
**Status:** formalization. **New module candidate:** GSTStrictCollisionGeometry.lean.

**Inputs:** [GSTStrictCollisionRecursion](../../../GSTStrictCollisionRecursion.lean), [GSTClassicalHodgeFiniteClosedCorrespondence](../../../GSTClassicalHodgeFiniteClosedCorrespondence.lean), [GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra](../../../GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean).
**Declaration hints:** [compile](../../../GSTStrictCollisionRecursion.lean#L18), [pendingScore](../../../GSTStrictCollisionRecursion.lean#L15), [transition_eq_fiber_sum](../../../GSTClassicalHodgeFiniteClosedCorrespondence.lean#L183), [leftFiber_finite'](../../../GSTClassicalHodgeFiniteClosedCorrespondence.lean#L96), [algebraicHodgeSubspace_eq_top_of_closedCorrespondenceReachability](../../../GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean#L308), [maps_algebraicHodgeSubspace](../../../GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean#L144).
**Classical tools:** C033, C037, C052, C063, C219, C061, C072, C172.

**Proposed law / composition:** Formalize uniform strict reduced-fiber collision recycling and rank-one correspondence realization from actual algebraic sources.
**Decisive test:** Every individual letter has commuting square, not just aggregate sum; C172 lists open standard conjectures to avoid, not use as proven input.

### R007 — Triangular native elimination
**Status:** existing conditional. **New module candidate:** GSTTriangularGeometricPivots.lean.

**Inputs:** [GSTTriangularNativeOrbit](../../../GSTTriangularNativeOrbit.lean), [GSTHodgeTriangularDischarge](../../../GSTHodgeTriangularDischarge.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean).
**Declaration hints:** [channels_mem_orbitSpan](../../../GSTTriangularNativeOrbit.lean#L16), [channelPrefix](../../../GSTTriangularNativeOrbit.lean#L13), [GSTTriangularFrame.channel_has_native_cycle](../../../GSTHodgeTriangularDischarge.lean#L40), [gst_of_triangular](../../../GSTHodgeTriangularDischarge.lean#L93), [orbit_le_invariant_channel](../../../GSTHodgeOrbitFrontier.lean#L19), [cyclic_iff_no_invariant_seed_channel](../../../GSTHodgeOrbitFrontier.lean#L36).
**Classical tools:** C199, C201.

**Proposed law / composition:** Construct one actual word whose next channel has nonzero pivot modulo earlier channels.
**Decisive test:** Must derive pivots from geometry, no assumed spanning basis lift.

### R008 — Krylov separator
**Status:** existing conditional. **New module candidate:** GSTOrbitChannelReceipt.lean.

**Inputs:** [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean), [GSTClassicalHodgeRealizedCorrespondenceKrylovFinale](../../../GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean).
**Declaration hints:** [orbit_le_invariant_channel](../../../GSTHodgeOrbitFrontier.lean#L19), [cyclic_iff_no_invariant_seed_channel](../../../GSTHodgeOrbitFrontier.lean#L36), [nativeOrbit_cycleClass](../../../GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean#L99), [hodgeOrbit_algebraic](../../../GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean#L113).
**Classical tools:** C199, C201.

**Proposed law / composition:** Use invariant-channel criterion to reject seed whose real orbit stays in proper invariant space.
**Decisive test:** Nonzero matrix determinant without native seed irrelevant.

### R009 — Residual approximate frame
**Status:** existing conditional. **New module candidate:** GSTNativeResidualFrame.lean.

**Inputs:** [GSTNativeQuantizedApproximateSource](../../../GSTNativeQuantizedApproximateSource.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean), [GSTNativeEffectiveChowBudget](../../../GSTNativeEffectiveChowBudget.lean).
**Declaration hints:** [integer_gap_for_scaled_native_error](../../../GSTNativeQuantizedApproximateSource.lean#L29), [approximate_native_rational_target_is_exact](../../../GSTNativeQuantizedApproximateSource.lean#L58), [span_eq_top_of_approximate_residual_frame](../../../GSTHodgeOrbitFrontier.lean#L141), [span_eq_top_of_approximate_frame](../../../GSTHodgeOrbitFrontier.lean#L77), [exact_trace_and_budget](../../../GSTNativeEffectiveChowBudget.lean#L18), [quadratic_anchor_exact](../../../GSTNativeEffectiveChowBudget.lean#L83).
**Classical tools:** C203, C218.

**Proposed law / composition:** With actual cycle classes approximating quotient basis, error r epsilon<1 forces span; denominator gap can make exact.
**Decisive test:** Approximation of abstract vectors is insufficient.

### R010 — Fixed-degree scalar moving-fiber atlas
**Status:** proved reduction. **New module candidate:** GSTMovingFiberRank.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTPrimitiveMiddleHyperplaneRelative](../../../GSTPrimitiveMiddleHyperplaneRelative.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean).
**Declaration hints:** [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50), [norm_one_span_top](../../../GSTSpecialCutDefectBudget.lean#L227), [primitive_middle_restriction_vanishes](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L71), [primitive_middle_has_relative_cohomology_lift](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L83), [not_cyclic_of_missing_channel](../../../GSTHodgeOrbitFrontier.lean#L61), [span_eq_top_of_approximate_frame](../../../GSTHodgeOrbitFrontier.lean#L77).
**Classical tools:** C021, C023, C051, C059, C062, C199, C025, C027, C028, C031, C032, C034, C036.

**Proposed law / composition:** Prove rank of span of actual moving fibers of p+1 scalar sections equals primitive Hodge dimension at some fixed degree.
**Decisive test:** Already proved stabilizes only at algebraic rank; find missing detector.

## P1

### R011 — Base-ideal top power
**Status:** open source. **New module candidate:** GSTBaseIdealPrimitiveSource.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTUniversalChowSourceSaturation](../../../GSTUniversalChowSourceSaturation.lean), [GSTOriginalXAllWeightsLefschetzResidual](../../../GSTOriginalXAllWeightsLefschetzResidual.lean).
**Declaration hints:** [pathCoeff_ne_zero](../../../GSTSpecialCutDefectBudget.lean#L453), [primitive_twist_mod_ample](../../../GSTSpecialCutDefectBudget.lean#L555), [sourceAction_seed_eq](../../../GSTUniversalChowSourceSaturation.lean#L49), [commonReadoutOrbit_in_two_source_span](../../../GSTUniversalChowSourceSaturation.lean#L84), [prescribedHodgeResidual_detector_zero](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L150), [selectedLefschetzCycle_class](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L62).
**Classical tools:** C039, C051, C059, C062, C026, C208, C213.

**Proposed law / composition:** Build ideal I in one ample linear system with int alpha mu_*E^p nonzero.
**Decisive test:** Generic base codim p+1 gives zero; find target-bearing excess.

### R012 — Determinant moving fiber
**Status:** open source. **New module candidate:** GSTDeterminantPrimitiveSource.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean).
**Declaration hints:** [conormal_rank_drop_coefficient](../../../GSTSpecialCutDefectBudget.lean#L23), [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50), [scaled_target_zero_of_character_zero](../../../GSTFilteredK0SourceConservation.lean#L70), [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16), [not_cyclic_of_missing_channel](../../../GSTHodgeOrbitFrontier.lean#L61), [orbit_le_invariant_channel](../../../GSTHodgeOrbitFrontier.lean#L19).
**Classical tools:** C023, C063, C065, C067, C070, C066.

**Proposed law / composition:** Find globally generated E with int alpha c_p(E)≠0; rank≤2p, minors define moving fiber on X.
**Decisive test:** Actual algebraic bundle required; topological Chern class is not E.

### R013 — Birational rank-p quotient
**Status:** proved construction. **New module candidate:** GSTRankPChowReturn.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTNativeCodimensionCyclePresentation](../../../GSTNativeCodimensionCyclePresentation.lean).
**Declaration hints:** [defect_rank_bound](../../../GSTSpecialCutDefectBudget.lean#L311), [conormal_rank_drop_coefficient](../../../GSTSpecialCutDefectBudget.lean#L23), [realizeFiniteCodimensionPresentation_zero](../../../GSTNativeCodimensionCyclePresentation.lean#L64), [realizeFiniteCodimensionPresentation_add](../../../GSTNativeCodimensionCyclePresentation.lean#L70).
**Classical tools:** C038, C051, C065, C040, C041, C042.

**Proposed law / composition:** Grassmann graph resolution makes rank-p quotient Q and pi_*c_p(Q)=c_p(E) by codim p+1 support.
**Decisive test:** No need finite degree cover; input actual E.

### R014 — Controlled excess degeneration
**Status:** open source. **New module candidate:** GSTTargetExcessBirth.lean.

**Inputs:** [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean), [GSTNPrimitiveGeometricSurgery](../../../GSTNPrimitiveGeometricSurgery.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean).
**Declaration hints:** [product_dvd_iff_separated](../../../GSTNativeLocalExcessBranch.lean#L11), [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24), [surgery_preserves_calibration_period](../../../GSTNPrimitiveGeometricSurgery.lean#L68), [explicit_surgery_reaches_zero_absolute_defect](../../../GSTNPrimitiveGeometricSurgery.lean#L120), [inherited_span_cannot_detect](../../../GSTSpecialCutDefectBudget.lean#L40), [pathCoeff_ne_zero](../../../GSTSpecialCutDefectBudget.lean#L453).
**Classical tools:** C055, C056, C060, C063.

**Proposed law / composition:** Force nonzero alpha evaluation of excess Chern class when globally generated sections cease transverse.
**Decisive test:** Known transverse intersection gives inherited period zero.

### R015 — Minimal center stable base
**Status:** open source. **New module candidate:** GSTStableBaseTargetBirth.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTMiddleChowSupportBudget](../../../GSTMiddleChowSupportBudget.lean), [GSTPrimitiveMiddleHyperplaneRelative](../../../GSTPrimitiveMiddleHyperplaneRelative.lean).
**Declaration hints:** [semismall_restriction_budget](../../../GSTSpecialCutDefectBudget.lean#L347), [triple_center_excluded](../../../GSTSpecialCutDefectBudget.lean#L370), [right_degree_budget](../../../GSTMiddleChowSupportBudget.lean#L15), [left_codegree_budget](../../../GSTMiddleChowSupportBudget.lean#L21), [primitive_middle_restriction_vanishes](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L71), [relative_middle_image_eq_primitive_kernel](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L137).
**Classical tools:** C039, C044, C046, C059, C022, C024, C240.

**Proposed law / composition:** Construct an integral nodal cut with stable base image of dimension p and nonzero target restriction.
**Decisive test:** Surface integral counterexample; p≥2; only actual base locus.

### R016 — Nodal local affine fixed-point failure
**Status:** open source. **New module candidate:** GSTLocalHodgeThimbleBirth.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTPrimitiveMiddleHyperplaneRelative](../../../GSTPrimitiveMiddleHyperplaneRelative.lean).
**Declaration hints:** [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50), [signed_relation_replay](../../../GSTSpecialCutDefectBudget.lean#L584), [primitive_middle_restriction_vanishes](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L71), [primitive_middle_hyperplane_detection_zero](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L96).
**Classical tools:** C104, C105, C107, C111, C189, C096, C100, C101, C128.

**Proposed law / composition:** Simultaneously localize actual thimble relation with alpha(r)≠0 on one nodal divisor.
**Decisive test:** Global group fullness is not local; non-Hodge counterexample.

### R017 — Signed one-word node detector
**Status:** open source. **New module candidate:** GSTSignedLocalHodgeWord.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTGraphV2NativeCurvatureBirth](../../../GSTGraphV2NativeCurvatureBirth.lean).
**Declaration hints:** [primitive_self_pairing](../../../GSTSpecialCutDefectBudget.lean#L28), [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50), [nativeCurvature_cycleClass](../../../GSTGraphV2NativeCurvatureBirth.lean#L54), [realizedCurvature_cycleClass](../../../GSTGraphV2NativeCurvatureBirth.lean#L72).
**Classical tools:** C104, C199, C216.

**Proposed law / composition:** Find actual local signed meridian word g with P∩im(g−I) pairing nonzero with alpha.
**Decisive test:** One positive holomorphic arc always split; do not claim global word is local.

### R018 — Finite field local division cover
**Status:** open source. **New module candidate:** GSTFixedDegreeDivisionCover.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTImageThreeFiniteFieldSourceCertificates](../../../GSTImageThreeFiniteFieldSourceCertificates.lean).
**Declaration hints:** [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50), [norm_one_field_top](../../../GSTSpecialCutDefectBudget.lean#L206), [originalP8Mod11_no_roots](../../../GSTImageThreeFiniteFieldSourceCertificates.lean#L39), [originalP12Mod11_no_roots](../../../GSTImageThreeFiniteFieldSourceCertificates.lean#L45).
**Classical tools:** C129, C184, C189, C204, C205.

**Proposed law / composition:** At fixed m show normal finite q-division cover has point with no étale sheet for arbitrarily large q.
**Decisive test:** Transitive global monodromy insufficient; vary q not m.

### R019 — Normal-function singularity
**Status:** open source. **New module candidate:** GSTNormalFunctionHodgeLocalization.lean.

**Inputs:** [GSTPrimitiveMiddleHyperplaneRelative](../../../GSTPrimitiveMiddleHyperplaneRelative.lean), [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean).
**Declaration hints:** [primitive_middle_hyperplane_detection_zero](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L96), [primitive_middle_restriction_vanishes](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L71), [normalizedVirtualPrimitive_push_zero](../../../GSTUniversalResolvedSupportHodge.lean#L946), [finiteNilpotentVirtualPrimitive_push_zero](../../../GSTUniversalResolvedSupportHodge.lean#L1243), [primitive_self_pairing](../../../GSTSpecialCutDefectBudget.lean#L28), [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50).
**Classical tools:** C108, C109, C113, C114, C115, C233.

**Proposed law / composition:** Show primitive Tate extension admits singularity after high embedding, then resolve/push lower p.
**Decisive test:** Algebraic zero locus not existence of singularity; H^1(j_*L) obstruction.

### R020 — Hodge-type filtered thimble circuit
**Status:** open source. **New module candidate:** GSTTateCircuitLocalization.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTGraphV2CMInfiniteCurvatureBridge](../../../GSTGraphV2CMInfiniteCurvatureBridge.lean).
**Declaration hints:** [signed_relation_replay](../../../GSTSpecialCutDefectBudget.lean#L584), [positive_weight_kernel](../../../GSTSpecialCutDefectBudget.lean#L596), [cmDefect_zero](../../../GSTGraphV2CMInfiniteCurvatureBridge.lean#L30), [cmDefect_add](../../../GSTGraphV2CMInfiniteCurvatureBridge.lean#L33).
**Classical tools:** C107, C111, C116, C216, C103, C130.

**Proposed law / composition:** Select global relation using limiting weight and Tate filtration and prove simultaneous geometric localization.
**Decisive test:** Relative topology creates non-Hodge directions too.

### R021 — Positive-dimensional transverse nodes
**Status:** open source. **New module candidate:** GSTTransverseNodeHodgeSource.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTUniversalPrimitiveHyperplaneRelative](../../../GSTUniversalPrimitiveHyperplaneRelative.lean).
**Declaration hints:** [defect_kernel_le_period_kernel](../../../GSTSpecialCutDefectBudget.lean#L299), [positive_weight_kernel](../../../GSTSpecialCutDefectBudget.lean#L596), [SmoothMiddleHyperplaneBetti.signed_boundary_difference_nonzero](../../../GSTUniversalPrimitiveHyperplaneRelative.lean#L202), [SmoothCompleteIntersectionMiddleBridge.restrict_nonzero](../../../GSTUniversalPrimitiveHyperplaneRelative.lean#L313).
**Classical tools:** C110, C119, C120, C127.

**Proposed law / composition:** Construct oriented local ruling line along singular stratum with nonzero global kernel and target period.
**Decisive test:** Det normal constraint; orientation alone not sufficient.

### R022 — Ordinary higher multiplicity points
**Status:** open source. **New module candidate:** GSTTangentConePeriodBirth.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean).
**Declaration hints:** [defect_kernel_le_period_kernel](../../../GSTSpecialCutDefectBudget.lean#L299), [primitive_twist_mod_ample](../../../GSTSpecialCutDefectBudget.lean#L555), [normalizedVirtualPrimitive_push_zero](../../../GSTUniversalResolvedSupportHodge.lean#L946), [normalizedVirtualPrimitive_fixes_kernel](../../../GSTUniversalResolvedSupportHodge.lean#L963).
**Classical tools:** C038, C112, C116, C121.

**Proposed law / composition:** Use primitive tangent-cone Hodge space and connecting kernel G_D, then force rho_D(alpha)≠0.
**Decisive test:** Actual family with unbounded G_D but zero period rejects capacity-only approach.

### R023 — Non-nodal singularity morsification
**Status:** open source. **New module candidate:** GSTMorsifiedHodgeRelation.lean.

**Inputs:** [GSTPrimitiveMiddleHyperplaneRelative](../../../GSTPrimitiveMiddleHyperplaneRelative.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean).
**Declaration hints:** [relative_middle_image_eq_primitive_kernel](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L137), [primitive_middle_restriction_vanishes](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L71), [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50), [packet_capacity](../../../GSTSpecialCutDefectBudget.lean#L498).
**Classical tools:** C106, C107, C108, C111.

**Proposed law / composition:** Use ADE or more general isolated singularities with local Milnor packet, identify Tate relation image.
**Decisive test:** Versal deformation must be realized on X; not Milnor count.

### R024 — Nef and big null center
**Status:** open source. **New module candidate:** GSTNullCenterPrimitivePeriod.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean).
**Declaration hints:** [defect_rank_bound](../../../GSTSpecialCutDefectBudget.lean#L311), [semismall_restriction_budget](../../../GSTSpecialCutDefectBudget.lean#L347), [product_dvd_iff_separated](../../../GSTNativeLocalExcessBranch.lean#L11), [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24).
**Classical tools:** C044, C045, C047, C048, C049.

**Proposed law / composition:** In resolved cut, produce target-bearing null center from failure of primitive restriction vanishing.
**Decisive test:** Nonnef/nonample alone insufficient; semismall defect bound.

### R025 — Seshadri saturation node packet
**Status:** open source. **New module candidate:** GSTTargetBearingSeshadri.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTMiddleChowSupportBudget](../../../GSTMiddleChowSupportBudget.lean).
**Declaration hints:** [shifted_center_period](../../../GSTSpecialCutDefectBudget.lean#L375), [shifted_center_self_period](../../../GSTSpecialCutDefectBudget.lean#L400), [assemble](../../../GSTMiddleChowSupportBudget.lean#L28), [right_degree_budget](../../../GSTMiddleChowSupportBudget.lean#L15).
**Classical tools:** C044, C046, C062, C214.

**Proposed law / composition:** Force special incidence with m^k deg W≤2^k sum mult nodes and nonzero alpha period.
**Decisive test:** Density center may be Lefschetz-only; not enough nodes count.

### R026 — Coniveau-one support detector
**Status:** open source. **New module candidate:** GSTGeometricConiveauDetector.lean.

**Inputs:** [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean), [GSTUniversalPrimitiveDivisorConstruction](../../../GSTUniversalPrimitiveDivisorConstruction.lean), [GSTPrimitiveMiddleHyperplaneRelative](../../../GSTPrimitiveMiddleHyperplaneRelative.lean).
**Declaration hints:** [nonzero_middle_primitive_has_nonzero_affine_restriction](../../../GSTUniversalResolvedSupportHodge.lean#L551), [proper_blowup_mixed_push](../../../GSTUniversalResolvedSupportHodge.lean#L2638), [normalizeNativeDivisor_primitive](../../../GSTUniversalPrimitiveDivisorConstruction.lean#L74), [normalizeNativeDivisor_cycleClass](../../../GSTUniversalPrimitiveDivisorConstruction.lean#L91), [primitive_middle_restriction_vanishes](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L71), [no_linear_hyperplane_recovery_of_nonzero_primitive](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L205).
**Classical tools:** C012, C038, C111, C126, C174.

**Proposed law / composition:** Find proper divisor D with nonzero restriction of alpha, resolve, pair lower-codim class, push.
**Decisive test:** Generalized Hodge conjecture cannot be assumed; C174 is open and a dependency warning.

### R027 — Lower-dimensional fibration Gysin return
**Status:** proved construction. **New module candidate:** GSTLowerFibrationSource.lean.

**Inputs:** [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean), [GSTOriginalXAllWeightsLefschetzResidual](../../../GSTOriginalXAllWeightsLefschetzResidual.lean).
**Declaration hints:** [first_chern_finite_flat_Todd_cancel](../../../GSTUniversalResolvedSupportHodge.lean#L1733), [finiteFlatSupportedSheaf_leadingChowPrimitive](../../../GSTUniversalResolvedSupportHodge.lean#L1823), [selectedLefschetzCycle_class](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L62), [bettiLefschetzProjector_idempotent_apply](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L96).
**Classical tools:** C005, C013, C052, C257.

**Proposed law / composition:** For proper generically finite pi and flat phi relative r≤p, nonzero theta=phi_*pi^*alpha produces actual source from codim p-r.
**Decisive test:** Generic projection to projective space may give theta=0.

### R028 — Nontrivial curve fibration pushforward
**Status:** open source. **New module candidate:** GSTCurveBaseTargetBirth.lean.

**Inputs:** [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean), [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean).
**Declaration hints:** [normalizedVirtualPrimitive_zero_iff_base_ambient](../../../GSTUniversalResolvedSupportHodge.lean#L1043), [nonzero_middle_primitive_has_nonzero_affine_restriction](../../../GSTUniversalResolvedSupportHodge.lean#L551), [product_dvd_iff_separated](../../../GSTNativeLocalExcessBranch.lean#L11), [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24).
**Classical tools:** C102, C123, C124, C125, C194.

**Proposed law / composition:** Find curve fibration on modification whose base receives nonzero primitive theta.
**Decisive test:** Projective-space base example gives zero; need nontrivial cohomology on base.

### R029 — Resolve arbitrary geometric support
**Status:** open source. **New module candidate:** GSTSupportResolutionDescent.lean.

**Inputs:** [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean), [GSTUniversalChowRetractToTarget](../../../GSTUniversalChowRetractToTarget.lean).
**Declaration hints:** [ResolvedSupportGysin.nativeCycle_correct](../../../GSTUniversalResolvedSupportHodge.lean#L102), [resolved_support_hodge_class_is_algebraic](../../../GSTUniversalResolvedSupportHodge.lean#L129), [actual_target_cycle_of_geometric_multi_source_birth](../../../GSTUniversalChowRetractToTarget.lean#L192), [actual_hodge_range_of_geometric_multi_source_birth](../../../GSTUniversalChowRetractToTarget.lean#L228).
**Classical tools:** C038, C051, C111, C112.

**Proposed law / composition:** Identify actual support for alpha or dual source of dimension appropriate for induction.
**Decisive test:** Support cannot be produced by abstract Hodge projector alone.

### R030 — Diagonally coupled source on product
**Status:** open source. **New module candidate:** GSTDiagonalResidualExtraction.lean.

**Inputs:** [GSTDimensionFreeHodgeDiagonal](../../../GSTDimensionFreeHodgeDiagonal.lean), [GSTUniversalSelfProductPrimitive](../../../GSTUniversalSelfProductPrimitive.lean), [GSTUniversalSelfProductHodgeEquivalence](../../../GSTUniversalSelfProductHodgeEquivalence.lean).
**Declaration hints:** [diagonalAddress_val](../../../GSTDimensionFreeHodgeDiagonal.lean#L45), [worldDiagonalClass_at_diagonal](../../../GSTDimensionFreeHodgeDiagonal.lean#L67), [universalPrimitive_zero](../../../GSTUniversalSelfProductPrimitive.lean#L52), [universalPrimitive_succ](../../../GSTUniversalSelfProductPrimitive.lean#L56), [every_Hodge_on_X_iff_every_marked_product_section_algebraic](../../../GSTUniversalSelfProductHodgeEquivalence.lean#L91), [representable_on_X_iff_marked_product_section_representable](../../../GSTUniversalSelfProductHodgeEquivalence.lean#L71).
**Classical tools:** C007, C014, C054.

**Proposed law / composition:** Use actual diagonal tensor norm and find independent correspondence probe to return single factor.
**Decisive test:** Factorwise algebraic contractions preserve known span; diagonal alone not solution.

### R031 — Bounded Chow profile descent
**Status:** open source. **New module candidate:** GSTMarkedBoundedChowSource.lean.

**Inputs:** [GSTNativeBoundedChowComplexityInfinityGate](../../../GSTNativeBoundedChowComplexityInfinityGate.lean), [GSTNativeAlphaMarkedInfiniteSourceGate](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean), [GSTCardinalHilbertComponentSource](../../../GSTCardinalHilbertComponentSource.lean).
**Declaration hints:** [infinite_native_worlds_finite_chow_profile](../../../GSTNativeBoundedChowComplexityInfinityGate.lean#L31), [offFold_jordan](../../../GSTNativeBoundedChowComplexityInfinityGate.lean#L67), [prescribed_alpha_isolated_period](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L55), [prescribedAlphaPeriodDefect](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L49), [class_of_component](../../../GSTCardinalHilbertComponentSource.lean#L52), [parameter_span_eq_component_span](../../../GSTCardinalHilbertComponentSource.lean#L61).
**Classical tools:** C029, C030, C035, C073, C150.

**Proposed law / composition:** Construct actual bounded-degree cycle pair on alpha-marked fibers accumulating at X; proper Chow component returns it.
**Decisive test:** Countable unbounded profiles or isolated Hodge locus invalidate generic spread.

### R032 — Same-X effective numerator
**Status:** open source. **New module candidate:** GSTEffectiveNumeratorBirth.lean.

**Inputs:** [GSTNativeEffectiveChowBudget](../../../GSTNativeEffectiveChowBudget.lean), [GSTNativeQuantizedApproximateSource](../../../GSTNativeQuantizedApproximateSource.lean).
**Declaration hints:** [signed_pair_cancels_unbounded_degree](../../../GSTNativeEffectiveChowBudget.lean#L69), [signed_budget_of_one_controlled_leg](../../../GSTNativeEffectiveChowBudget.lean#L53), [approximate_native_rational_target_is_exact](../../../GSTNativeQuantizedApproximateSource.lean#L58), [integer_gap_for_scaled_native_error](../../../GSTNativeQuantizedApproximateSource.lean#L29).
**Classical tools:** C062, C073, C218, C211.

**Proposed law / composition:** Construct effective numerator approximating fixed ample-shift target with common denominator bound.
**Decisive test:** Signed pairs may cancel unbounded degree; control one leg.

### R033 — Relative Hilbert component dominance
**Status:** open source. **New module candidate:** GSTHilbertComponentDominance.lean.

**Inputs:** [GSTCardinalHilbertComponentSource](../../../GSTCardinalHilbertComponentSource.lean), [GSTCardinalAlephOneChowDescent](../../../GSTCardinalAlephOneChowDescent.lean), [GSTNativeAlphaMarkedInfiniteSourceGate](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean).
**Declaration hints:** [parameter_span_eq_component_span](../../../GSTCardinalHilbertComponentSource.lean#L61), [fresh_requires_new_component](../../../GSTCardinalHilbertComponentSource.lean#L85), [uncountable_source_worlds_have_uncountable_profile](../../../GSTCardinalAlephOneChowDescent.lean#L43), [uncountably_many_inputs_share_unbounded_Chow_profile](../../../GSTCardinalAlephOneChowDescent.lean#L65), [oneVeryGeneralSource_descendsToOriginal](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L86), [prescribed_alpha_isolated_period](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L55).
**Classical tools:** C030, C035, C074, C150.

**Proposed law / composition:** On target Hodge locus show a marked source component dominates an irreducible parameter component.
**Decisive test:** Dense countable set not enough; source cycle on very general point required.

### R034 — Isolated Hodge-period direct attack
**Status:** open source. **New module candidate:** GSTIsolatedPeriodSource.lean.

**Inputs:** [GSTNativeAlphaMarkedInfiniteSourceGate](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean), [GSTNativeCalibrationCancellation](../../../GSTNativeCalibrationCancellation.lean), [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean).
**Declaration hints:** [prescribed_alpha_isolated_period](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L55), [prescribedAlphaPeriodDefect](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L49), [absolute_le_of_relative](../../../GSTNativeCalibrationCancellation.lean#L18), [peel_exact](../../../GSTNativeCalibrationCancellation.lean#L29), [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24), [branch_ideal_split_pullback](../../../GSTNativeLocalExcessBranch.lean#L34).
**Classical tools:** C085, C099, C113, C118.

**Proposed law / composition:** Construct sheaf/cycle at isolated admissible period without deforming alpha off locus.
**Decisive test:** Branch isolated-period countermodels forbid generic-motion shortcut.

### R035 — Bounded rational denominators with lattice gap
**Status:** open source. **New module candidate:** GSTQuantizedChowExactness.lean.

**Inputs:** [GSTNativeQuantizedApproximateSource](../../../GSTNativeQuantizedApproximateSource.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean).
**Declaration hints:** [integer_gap_for_scaled_native_error](../../../GSTNativeQuantizedApproximateSource.lean#L29), [approximate_native_rational_target_is_exact](../../../GSTNativeQuantizedApproximateSource.lean#L58), [not_cyclic_of_missing_channel](../../../GSTHodgeOrbitFrontier.lean#L61), [orbit_le_invariant_channel](../../../GSTHodgeOrbitFrontier.lean#L19).
**Classical tools:** C015, C204, C218.

**Proposed law / composition:** Produce cycle approximation with fixed denominator and coordinate error below lattice spacing.
**Decisive test:** Small relative errors with denominator tending infinity not enough.

### R036 — Unbounded denominator concentration return
**Status:** open source. **New module candidate:** GSTTargetDensityLowerBound.lean.

**Inputs:** [GSTNCurrentCalibrationCompatibility](../../../GSTNCurrentCalibrationCompatibility.lean), [GSTNativeCalibrationCancellation](../../../GSTNativeCalibrationCancellation.lean), [GSTNativeEffectiveChowBudget](../../../GSTNativeEffectiveChowBudget.lean).
**Declaration hints:** [native_linear_mass_nonnegative_implies_zero](../../../GSTNCurrentCalibrationCompatibility.lean#L46), [nonzero_native_linear_mass_has_negative_signed_cycle](../../../GSTNCurrentCalibrationCompatibility.lean#L58), [relative_dilution_test](../../../GSTNativeCalibrationCancellation.lean#L48), [absolute_le_of_relative](../../../GSTNativeCalibrationCancellation.lean#L18), [signed_pair_cancels_unbounded_degree](../../../GSTNativeEffectiveChowBudget.lean#L69), [quadratic_anchor_normalized](../../../GSTNativeEffectiveChowBudget.lean#L102).
**Classical tools:** C131, C137, C138, C140, C217.

**Proposed law / composition:** Guarantee nonzero target period captured by concentrated analytic components of normalized current.
**Decisive test:** Diffuse equidistributed fibers have zero defect and no concentration.

### R037 — Integral calibrated minimizer
**Status:** open source. **New module candidate:** GSTIntegralCalibrationSource.lean.

**Inputs:** [GSTNIntegralCalibrationGap](../../../GSTNIntegralCalibrationGap.lean), [GSTNPrimitiveGeometricSurgery](../../../GSTNPrimitiveGeometricSurgery.lean), [GSTPolarizedHodgeResidualEnergy](../../../GSTPolarizedHodgeResidualEnergy.lean).
**Declaration hints:** [every_integral_carrier_has_defect_at_least_four](../../../GSTNIntegralCalibrationGap.lean#L53), [sharp_integral_carrier_defect](../../../GSTNIntegralCalibrationGap.lean#L72), [explicit_surgery_reaches_zero_absolute_defect](../../../GSTNPrimitiveGeometricSurgery.lean#L120), [surgery_mass_exact_drop](../../../GSTNPrimitiveGeometricSurgery.lean#L79), [correctedTargetNativeBirth_exact_of_residual_parallel](../../../GSTPolarizedHodgeResidualEnergy.lean#L627), [target_residual_coupling_constructs_native_rank_birth](../../../GSTPolarizedHodgeResidualEnergy.lean#L480).
**Classical tools:** C131, C132, C134, C136.

**Proposed law / composition:** Find integral representative of target ample shift attaining calibration equality with bounded mass.
**Decisive test:** Approximate minimizers may have no exact zero defect; positivity not integrality.

### R038 — Controlled background peel
**Status:** open source. **New module candidate:** GSTControlledPeelGeometry.lean.

**Inputs:** [GSTNativeCalibrationCancellation](../../../GSTNativeCalibrationCancellation.lean), [GSTNPrimitiveGeometricSurgery](../../../GSTNPrimitiveGeometricSurgery.lean).
**Declaration hints:** [normal_top_consumes_ambient_budget](../../../GSTNativeCalibrationCancellation.lean#L166), [peel_exact](../../../GSTNativeCalibrationCancellation.lean#L29), [badPrimitiveAmple](../../../GSTNPrimitiveGeometricSurgery.lean#L106), [explicit_geometric_surgery](../../../GSTNPrimitiveGeometricSurgery.lean#L111).
**Classical tools:** C055, C056, C131, C132, C139.

**Proposed law / composition:** Subtract ample background using actual local cancellation while maintaining residual nonzero and compactness.
**Decisive test:** Generic transverse sheet consumes background through normal Chern identity.

### R039 — Current-to-Chow Siu extraction
**Status:** open source. **New module candidate:** GSTSiuPrimitiveReturn.lean.

**Inputs:** [GSTNCurrentCalibrationCompatibility](../../../GSTNCurrentCalibrationCompatibility.lean), [GSTMiddleChowSupportBudget](../../../GSTMiddleChowSupportBudget.lean).
**Declaration hints:** [nonzero_native_linear_mass_has_negative_signed_cycle](../../../GSTNCurrentCalibrationCompatibility.lean#L58), [nonzero_native_linear_mass_not_globally_nonnegative](../../../GSTNCurrentCalibrationCompatibility.lean#L71), [right_degree_budget](../../../GSTMiddleChowSupportBudget.lean#L15), [left_codegree_budget](../../../GSTMiddleChowSupportBudget.lean#L21).
**Classical tools:** C135, C137, C138, C141.

**Proposed law / composition:** Prove nonzero primitive period occurs on positive Lelong component of limiting current.
**Decisive test:** Siu remainder can retain full target; need target-sensitive concentration.

### R040 — Projective holomorphic bundle algebraization
**Status:** open source. **New module candidate:** GSTIntegrableK0Birth.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean), [GSTHodgeGSTGeometricGramSource](../../../GSTHodgeGSTGeometricGramSource.lean).
**Declaration hints:** [finite_trace_reflects_zero](../../../GSTFilteredK0SourceConservation.lean#L45), [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16), [product_dvd_iff_separated](../../../GSTNativeLocalExcessBranch.lean#L11), [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24), [full_rank_wave_native_class](../../../GSTHodgeGSTGeometricGramSource.lean#L95), [bettiDual_atom](../../../GSTHodgeGSTGeometricGramSource.lean#L59).
**Classical tools:** C078, C082, C087, C088, C019, C145, C146.

**Proposed law / composition:** Construct holomorphic E with prescribed primitive degree-p Chern period then GAGA and rank reduction.
**Decisive test:** Topological K0 supplies only continuous E; integrability essential.

### R041 — Atiyah-class Yoneda source
**Status:** open source. **New module candidate:** GSTAtiyahPrimitiveTrace.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTGraphV2NativeCurvatureBirth](../../../GSTGraphV2NativeCurvatureBirth.lean), [GSTImageThreeGeometricTwoSourceBirth](../../../GSTImageThreeGeometricTwoSourceBirth.lean).
**Declaration hints:** [finite_trace_reflects_zero](../../../GSTFilteredK0SourceConservation.lean#L45), [scaled_target_zero_of_character_zero](../../../GSTFilteredK0SourceConservation.lean#L70), [nativeCurvature_cycleClass](../../../GSTGraphV2NativeCurvatureBirth.lean#L54), [realizedCurvature_cycleClass](../../../GSTGraphV2NativeCurvatureBirth.lean#L72), [two_detectors_force_independence_mod_old](../../../GSTImageThreeGeometricTwoSourceBirth.lean#L36), [originalX_two_native_source_directions_independent](../../../GSTImageThreeGeometricTwoSourceBirth.lean#L86).
**Classical tools:** C082, C083, C086, C094, C148.

**Proposed law / composition:** Construct actual algebraic object with trace At(E)^p nonzero against alpha via Yoneda products.
**Decisive test:** Abstract Ext basis or arbitrary curvature matrix not an object.

### R042 — All-order obstruction gluing
**Status:** open source. **New module candidate:** GSTAllOrderNativeGluing.lean.

**Inputs:** [GSTNativeAlphaMarkedInfiniteSourceGate](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean), [GSTNativeCMMonodromyTwistedConstantFamily](../../../GSTNativeCMMonodromyTwistedConstantFamily.lean), [GSTImageThreeOriginalXNativeLanding](../../../GSTImageThreeOriginalXNativeLanding.lean).
**Declaration hints:** [no_algebraic_line_lift_at_first_order](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L106), [original_integral_cross_class_only_at_one](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L76), [originalCMCurvature_twice_algebraicSwap](../../../GSTNativeCMMonodromyTwistedConstantFamily.lean#L47), [originalSwap_involutive](../../../GSTNativeCMMonodromyTwistedConstantFamily.lean#L53), [geometricF_cycleClass](../../../GSTImageThreeOriginalXNativeLanding.lean#L68), [geometricF_canonicalTail](../../../GSTImageThreeOriginalXNativeLanding.lean#L78).
**Classical tools:** C083, C084, C085, C087.

**Proposed law / composition:** Solve coupled Ext² obstruction equations and converge/algebraize at original X.
**Decisive test:** First-order diagonal cancellation ignores off-diagonal obstructions.

### R043 — Stable sheaf moduli nonemptiness
**Status:** open source. **New module candidate:** GSTStableSheafPrimitiveSource.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTNativeEffectiveChowBudget](../../../GSTNativeEffectiveChowBudget.lean).
**Declaration hints:** [scaled_target_zero_of_character_zero](../../../GSTFilteredK0SourceConservation.lean#L70), [filtration_character](../../../GSTFilteredK0SourceConservation.lean#L25), [signed_budget_of_one_controlled_leg](../../../GSTNativeEffectiveChowBudget.lean#L53), [exact_trace_and_budget](../../../GSTNativeEffectiveChowBudget.lean#L18).
**Classical tools:** C089, C090, C091.

**Proposed law / composition:** Find stable coherent sheaf with target-sensitive Chern character via moduli and positivity.
**Decisive test:** Known moduli is empty for many character choices; no universal nonemptiness assumed.

### R044 — Affine Oka–Gersten return
**Status:** open source. **New module candidate:** GSTAffineProjectiveKReturn.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTUniversalChowRetractToTarget](../../../GSTUniversalChowRetractToTarget.lean).
**Declaration hints:** [original_return_zero_of_localized_source](../../../GSTFilteredK0SourceConservation.lean#L101), [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16), [hodge_cycles_on_geometric_projective_bundle](../../../GSTUniversalChowRetractToTarget.lean#L399), [SchemeProjectiveBundleGysin](../../../GSTUniversalChowRetractToTarget.lean#L352).
**Classical tools:** C077, C081, C087, C147, C264.

**Proposed law / composition:** Find algebraic lift of holomorphic Stein bundle or Gersten residue that returns to projective X.
**Decisive test:** Oka gives holomorphic affine bundle, not algebraic projective source.

### R045 — Derived kernel source
**Status:** open source. **New module candidate:** GSTDerivedKernelSource.lean.

**Inputs:** [GSTClassicalHodgeGeometricCorrespondencePolynomialCalculus](../../../GSTClassicalHodgeGeometricCorrespondencePolynomialCalculus.lean), [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean).
**Declaration hints:** [diagonalExpr_cohomology](../../../GSTClassicalHodgeGeometricCorrespondencePolynomialCalculus.lean#L51), [hornerExpr_nil](../../../GSTClassicalHodgeGeometricCorrespondencePolynomialCalculus.lean#L73), [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16), [filtration_character](../../../GSTFilteredK0SourceConservation.lean#L25).
**Classical tools:** C068, C092, C093, C094.

**Proposed law / composition:** Find genuine Fourier–Mukai kernel whose transformed algebraic seed couples to missing primitive direction.
**Decisive test:** Kernels preserving full algebraic image cannot create a nonalgebraic class from known seed.

### R046 — K-theoretic localization boundary
**Status:** open source. **New module candidate:** GSTKLocalizationPrimitiveBirth.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean).
**Declaration hints:** [scaled_target_zero_of_character_zero](../../../GSTFilteredK0SourceConservation.lean#L70), [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16), [middle_primitive_affine_restriction_injective](../../../GSTUniversalResolvedSupportHodge.lean#L524), [nonzero_middle_primitive_has_nonzero_affine_restriction](../../../GSTUniversalResolvedSupportHodge.lean#L551).
**Classical tools:** C077, C080, C081, C183, C079.

**Proposed law / composition:** Prove actual algebraic K-class on affine open with primitive target readout, lift via localization and lower codim.
**Decisive test:** Regulator surjectivity is open; cannot assume.

### R047 — Noncommutative Hodge descent
**Status:** open source. **New module candidate:** GSTNoncommutativeSourceBridge.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTCarrierAlgebraFlatComplex](../../../GSTCarrierAlgebraFlatComplex.lean).
**Declaration hints:** [scaled_target_zero_of_character_zero](../../../GSTFilteredK0SourceConservation.lean#L70), [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16), [carrierConvolution_zero_left](../../../GSTCarrierAlgebraFlatComplex.lean#L54), [carrierConvolution_zero_right](../../../GSTCarrierAlgebraFlatComplex.lean#L62).
**Classical tools:** C092, C094, C095.

**Proposed law / composition:** Translate target to periodic cyclic homology category and construct actual K0 object.
**Decisive test:** Noncommutative Hodge conjecture cannot be used as established.

### R048 — Rank-one projector via actual excess
**Status:** open source. **New module candidate:** GSTExcessMatrixUnit.lean.

**Inputs:** [GSTPrimitiveAlgebraicMotiveProjector](../../../GSTPrimitiveAlgebraicMotiveProjector.lean), [GSTClassicalHodgeSpineRankOneGeometricRealization](../../../GSTClassicalHodgeSpineRankOneGeometricRealization.lean), [GSTGraphV2NativeCurvatureBirth](../../../GSTGraphV2NativeCurvatureBirth.lean).
**Declaration hints:** [algebraicProjector_apply](../../../GSTPrimitiveAlgebraicMotiveProjector.lean#L81), [algebraicProjector_idempotent](../../../GSTPrimitiveAlgebraicMotiveProjector.lean#L94), [explicit_spine_native_cycle_of_rank_one](../../../GSTClassicalHodgeSpineRankOneGeometricRealization.lean#L44), [every_rank_one_hodge_class_is_native](../../../GSTClassicalHodgeSpineRankOneGeometricRealization.lean#L60), [nativeCurvature_cycleClass](../../../GSTGraphV2NativeCurvatureBirth.lean#L54), [realizedCurvature_cycleClass](../../../GSTGraphV2NativeCurvatureBirth.lean#L72).
**Classical tools:** C055, C067, C199.

**Proposed law / composition:** Construct geometric rank-one probe/source from excess intersection that detects new residual.
**Decisive test:** Algebraic rank-one expression needs complementary probe and actual source.

### R049 — Curvature birth outside old span
**Status:** open source. **New module candidate:** GSTGeometricCurvatureEscape.lean.

**Inputs:** [GSTGraphV2NativeCurvatureBirth](../../../GSTGraphV2NativeCurvatureBirth.lean), [GSTAllNConnectedCurvatureGeometricClosure](../../../GSTAllNConnectedCurvatureGeometricClosure.lean), [GSTHodgeWaveCurvatureResidualStep](../../../GSTHodgeWaveCurvatureResidualStep.lean).
**Declaration hints:** [nativeCurvature_escapes_old_sector](../../../GSTGraphV2NativeCurvatureBirth.lean#L82), [nativeCurvature_cycleClass](../../../GSTGraphV2NativeCurvatureBirth.lean#L54), [one_native_cyclic_fold_of_connected_birth](../../../GSTAllNConnectedCurvatureGeometricClosure.lean#L143), [NativeCurvatureChain](../../../GSTAllNConnectedCurvatureGeometricClosure.lean#L53), [correctedCurvatureSource_oldCoordinates_zero](../../../GSTHodgeWaveCurvatureResidualStep.lean#L53), [waveCurvatureResidual_decomposition](../../../GSTHodgeWaveCurvatureResidualStep.lean#L154).
**Classical tools:** C052, C068, C199, C161.

**Proposed law / composition:** Find actual A,B and seed s with commutator readout outside old algebraic span.
**Decisive test:** If both preserve old span, commutator cannot escape; residual outside all algebraic impossible by definition unless new geometric input.

### R050 — All-N connected native curvature
**Status:** open source. **New module candidate:** GSTAllNNativeEdgeBirth.lean.

**Inputs:** [GSTAllNConnectedCurvatureBirth](../../../GSTAllNConnectedCurvatureBirth.lean), [GSTAllNConnectedCurvatureGeometricClosure](../../../GSTAllNConnectedCurvatureGeometricClosure.lean), [GSTHodgeWaveAllNGeometricLanding](../../../GSTHodgeWaveAllNGeometricLanding.lean).
**Declaration hints:** [adjacent_curvature_nonzero](../../../GSTAllNConnectedCurvatureBirth.lean#L138), [quotientCurvature_exact](../../../GSTAllNConnectedCurvatureBirth.lean#L111), [one_native_cyclic_fold_of_connected_birth](../../../GSTAllNConnectedCurvatureGeometricClosure.lean#L143), [NativeCurvatureChain](../../../GSTAllNConnectedCurvatureGeometricClosure.lean#L53), [nativeCoordinates_nativeCombination](../../../GSTHodgeWaveAllNGeometricLanding.lean#L100), [bettiCoordinates_cl](../../../GSTHodgeWaveAllNGeometricLanding.lean#L109).
**Classical tools:** C199, C201.

**Proposed law / composition:** Independently realize each curvature edge on actual X with nonzero successive period.
**Decisive test:** Connected abstract graph is not actual edge realization.

### R051 — Physical navigation to Chow
**Status:** open source. **New module candidate:** GSTNavigationChowRealization.lean.

**Inputs:** [GSTImageThreeOriginalXCurvatureLanding](../../../GSTImageThreeOriginalXCurvatureLanding.lean), [GSTOriginalXNativePhysicalNavigationBridge](../../../GSTOriginalXNativePhysicalNavigationBridge.lean), [GSTImageThreeNativeFCompiler](../../../GSTImageThreeNativeFCompiler.lean).
**Declaration hints:** [cmSourcePair_canonicalClass](../../../GSTImageThreeOriginalXCurvatureLanding.lean#L92), [geometricCurvatureF_canonicalClass](../../../GSTImageThreeOriginalXCurvatureLanding.lean#L104), [physical_chow_betti_square](../../../GSTOriginalXNativePhysicalNavigationBridge.lean#L95), [physicalChowOperator](../../../GSTOriginalXNativePhysicalNavigationBridge.lean#L86), [limitless_navigation_observation](../../../GSTImageThreeNativeFCompiler.lean#L196), [limitless_navigation_axes](../../../GSTImageThreeNativeFCompiler.lean#L204).
**Classical tools:** C013, C052, C063, C196, C197.

**Proposed law / composition:** Build geometry-level realization of navigation F for arbitrary X, including actual cycle_class commutation.
**Decisive test:** Physical coordinates or synthetic worlds cannot substitute actual X.

### R052 — Two-world unimodular source
**Status:** open source. **New module candidate:** GSTTwoWorldIntegralReturn.lean.

**Inputs:** [GSTNativeTwoWorldUnimodularBirth](../../../GSTNativeTwoWorldUnimodularBirth.lean), [GSTImageThreeGeometricTwoSourceBirth](../../../GSTImageThreeGeometricTwoSourceBirth.lean), [GSTImageThreeIndependentNCohoSource](../../../GSTImageThreeIndependentNCohoSource.lean).
**Declaration hints:** [originalPhysicalOff_twoWorld_bijective](../../../GSTNativeTwoWorldUnimodularBirth.lean#L70), [originalPhysicalOn_twoWorld_bijective](../../../GSTNativeTwoWorldUnimodularBirth.lean#L83), [originalX_two_native_source_directions_independent](../../../GSTImageThreeGeometricTwoSourceBirth.lean#L86), [two_detectors_force_independence_mod_old](../../../GSTImageThreeGeometricTwoSourceBirth.lean#L36), [holewise_two_step_reconstruct](../../../GSTImageThreeIndependentNCohoSource.lean#L98), [holewiseFixedPair_curvatureFold](../../../GSTImageThreeIndependentNCohoSource.lean#L57).
**Classical tools:** C200, C204, C218.

**Proposed law / composition:** Produce two actual worlds with independent marked Chow sources and unimodular return matrix.
**Decisive test:** Det ±1 of artificial basis supplies no actual cycles.

### R053 — Cardinal finite-window extraction
**Status:** open source. **New module candidate:** GSTCardinalGeometricCompactness.lean.

**Inputs:** [GSTCardinalTopologicalFiniteWindowLanding](../../../GSTCardinalTopologicalFiniteWindowLanding.lean), [GSTCardinalHilbertComponentSource](../../../GSTCardinalHilbertComponentSource.lean), [GSTNativeBoundedChowComplexityInfinityGate](../../../GSTNativeBoundedChowComplexityInfinityGate.lean).
**Declaration hints:** [completed_has_compact_matching_window](../../../GSTCardinalTopologicalFiniteWindowLanding.lean#L32), [completed_has_compact_matching_finite_cells](../../../GSTCardinalTopologicalFiniteWindowLanding.lean#L48), [class_of_component](../../../GSTCardinalHilbertComponentSource.lean#L52), [parameter_span_eq_component_span](../../../GSTCardinalHilbertComponentSource.lean#L61), [infinite_native_worlds_finite_chow_profile](../../../GSTNativeBoundedChowComplexityInfinityGate.lean#L31), [offJordanNil_square_zero](../../../GSTNativeBoundedChowComplexityInfinityGate.lean#L75).
**Classical tools:** C030, C150, C212.

**Proposed law / composition:** Extract finite actual source witness from infinite world diagram with uniform profile.
**Decisive test:** Infinite system can hide unbounded complexity or zero limit.

### R054 — N-cohomology cross-degree birth
**Status:** open source. **New module candidate:** GSTGradedNativePrimitiveBirth.lean.

**Inputs:** [GSTCardinalGradedIncidenceBirth](../../../GSTCardinalGradedIncidenceBirth.lean), [GSTCardinalIndexedNativeHodge](../../../GSTCardinalIndexedNativeHodge.lean), [GSTOriginalXAllWeightsLefschetzResidual](../../../GSTOriginalXAllWeightsLefschetzResidual.lean).
**Declaration hints:** [top_degree_necessary_for_same_codimension](../../../GSTCardinalGradedIncidenceBirth.lean#L88), [originalX_hodge_of_incidence_source_span](../../../GSTCardinalGradedIncidenceBirth.lean#L113), [cardinal_family_orbit_natural](../../../GSTCardinalIndexedNativeHodge.lean#L59), [cardinalHodgeF_exact](../../../GSTCardinalIndexedNativeHodge.lean#L83), [residualProjector_class](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L135), [prescribedHodgeResidual_detector_zero](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L150).
**Classical tools:** C005, C013, C052.

**Proposed law / composition:** Transport actual algebraic sources through lower weight incidence into residual of higher p.
**Decisive test:** Multiplication by ample powers remains inherited; need primitive coupling.

### R055 — Tri-world ALT/NULL cancellation
**Status:** open source. **New module candidate:** GSTTriWorldActualExcess.lean.

**Inputs:** [GSTImageThreeAdvancedGeometricSource](../../../GSTImageThreeAdvancedGeometricSource.lean), [GSTImageThreeCurvatureResonance](../../../GSTImageThreeCurvatureResonance.lean), [GSTHodgeWaveCurvatureResidualStep](../../../GSTHodgeWaveCurvatureResidualStep.lean).
**Declaration hints:** [closedCurvatureWord_cycle](../../../GSTImageThreeAdvancedGeometricSource.lean#L72), [closedCurvatureWord_algebraic_range_stable](../../../GSTImageThreeAdvancedGeometricSource.lean#L132), [curvatureSource_null](../../../GSTImageThreeCurvatureResonance.lean#L204), [curvatureFold_null](../../../GSTImageThreeCurvatureResonance.lean#L213), [waveCurvatureCycle_class](../../../GSTHodgeWaveCurvatureResidualStep.lean#L93), [waveCurvatureCycle_coordinates](../../../GSTHodgeWaveCurvatureResidualStep.lean#L112).
**Classical tools:** C055, C082, C200.

**Proposed law / composition:** Realize formal three-sector alternating/NULL source as algebraic excess or sheaf trace.
**Decisive test:** Cancelling curvature equations doesn't create integrable cycle automatically.

### R056 — Wave Hodge-star dual anchor
**Status:** open source. **New module candidate:** GSTHodgeStarGeometricAnchor.lean.

**Inputs:** [GSTAllDegreeHodgeStarCMFold](../../../GSTAllDegreeHodgeStarCMFold.lean), [GSTHodgeGSTUnifiedPrimitiveWaveRank](../../../GSTHodgeGSTUnifiedPrimitiveWaveRank.lean), [GSTHodgePoincareStrands](../../../GSTHodgePoincareStrands.lean).
**Declaration hints:** [gradedStar_square](../../../GSTAllDegreeHodgeStarCMFold.lean#L62), [gradedCurvature_equals_twoStar](../../../GSTAllDegreeHodgeStarCMFold.lean#L77), [waveResidual_coordinates_zero](../../../GSTHodgeGSTUnifiedPrimitiveWaveRank.lean#L122), [wave_native_plus_residual](../../../GSTHodgeGSTUnifiedPrimitiveWaveRank.lean#L132), [worldHodgeCharge_dual](../../../GSTHodgePoincareStrands.lean#L45), [worldDualPullback_involutive](../../../GSTHodgePoincareStrands.lean#L184).
**Classical tools:** C003, C004, C007, C008.

**Proposed law / composition:** Construct algebraic correspondence matching Hodge-star on residual channel without assuming standard B.
**Decisive test:** Metric Hodge star need not be algebraic.

### R057 — Zeta/mass source bridge
**Status:** open source. **New module candidate:** GSTZetaActualSupport.lean.

**Inputs:** [GSTResearchUniversalMassZetaSource](../../../GSTResearchUniversalMassZetaSource.lean), [GSTMathboxCorrectedZetaActualHodge](../../../GSTMathboxCorrectedZetaActualHodge.lean), [GSTResearchZetaMeasurementAudit](../../../GSTResearchZetaMeasurementAudit.lean).
**Declaration hints:** [fixed_corrected_zeta_source_every_weight](../../../GSTResearchUniversalMassZetaSource.lean#L59), [corrected_zeta_infinite_forces_nonzero_native_class](../../../GSTMathboxCorrectedZetaActualHodge.lean#L103), [corrected_zeta_actual_irreducibility_hodge](../../../GSTMathboxCorrectedZetaActualHodge.lean#L127), [freely_adjusted_zeta_certificate_iff_nonzero_native_class](../../../GSTResearchZetaMeasurementAudit.lean#L73), [HasFreelyAdjustedZetaCertificate](../../../GSTResearchZetaMeasurementAudit.lean#L61).
**Classical tools:** C132, C142, C202.

**Proposed law / composition:** Derive an actual finite mass algebraic source from certified geometric zeta/moment data.
**Decisive test:** Convergent series or synthetic measure does not give Chow class.

### R058 — Worldtrace finite precision to geometric periods
**Status:** open source. **New module candidate:** GSTWorldtracePeriodBridge.lean.

**Inputs:** [GSTWorldtraceMahlerRelativePrecision](../../../GSTWorldtraceMahlerRelativePrecision.lean), [GSTWorldtraceArithmetic](../../../GSTWorldtraceArithmetic.lean), [GSTNativeQuantizedApproximateSource](../../../GSTNativeQuantizedApproximateSource.lean).
**Declaration hints:** [worldtrace_mahler_relative_precision_crown](../../../GSTWorldtraceMahlerRelativePrecision.lean#L257), [worldtraceWitness_factor](../../../GSTWorldtraceMahlerRelativePrecision.lean#L75), [worldtraceWindowClass_idempotent](../../../GSTWorldtraceArithmetic.lean#L1141), [worldtraceWindowClass_nested](../../../GSTWorldtraceArithmetic.lean#L1152), [integer_gap_for_scaled_native_error](../../../GSTNativeQuantizedApproximateSource.lean#L29), [approximate_native_rational_target_is_exact](../../../GSTNativeQuantizedApproximateSource.lean#L58).
**Classical tools:** C204, C218, C219.

**Proposed law / composition:** Apply exact arithmetic to denominators of actual marked cycle classes and quantify error.
**Decisive test:** Arithmetic survival property unrelated until a canonical cycle map established.

### R059 — Causal graph holonomy geometric realization
**Status:** open source. **New module candidate:** GSTCausalGeometricPath.lean.

**Inputs:** [GSTCausalFoldDefect](../../../GSTCausalFoldDefect.lean), [GSTCausalPairingGraphs](../../../GSTCausalPairingGraphs.lean), [GSTGraphV2CausalComponents](../../../GSTGraphV2CausalComponents.lean).
**Declaration hints:** [causal_path_defect](../../../GSTCausalFoldDefect.lean#L81), [torsion_annihilator_maps](../../../GSTCausalFoldDefect.lean#L422), [graph_transform](../../../GSTCausalPairingGraphs.lean#L50), [graph_special_linear_invariant](../../../GSTCausalPairingGraphs.lean#L61), [reversibleTwoState_sameWorld](../../../GSTGraphV2CausalComponents.lean#L177), [reversibleTwoState_notAcyclic](../../../GSTGraphV2CausalComponents.lean#L185).
**Classical tools:** C097, C104, C052, C050.

**Proposed law / composition:** Realize paths by actual algebraic maps on same X or localized degeneration.
**Decisive test:** Topological monodromy not fixed-fiber algebraic correspondence.

### R060 — Finite dominant cover with genuinely new ramification
**Status:** open source. **New module candidate:** GSTRamifiedNewSource.lean.

**Inputs:** [GSTFiniteDominantAllCodimensionDescent](../../../GSTFiniteDominantAllCodimensionDescent.lean), [GSTAmpleCoverTraceBudget](../../../GSTAmpleCoverTraceBudget.lean), [GSTUniversalSelfProductPrimitive](../../../GSTUniversalSelfProductPrimitive.lean).
**Declaration hints:** [GeometricFiniteDominantMap.constructNative_correct](../../../GSTFiniteDominantAllCodimensionDescent.lean#L86), [GeometricFiniteDominantMap.constructNative](../../../GSTFiniteDominantAllCodimensionDescent.lean#L74), [defect_retract](../../../GSTAmpleCoverTraceBudget.lean#L33), [invariant_operator_preserves_zero_readout](../../../GSTAmpleCoverTraceBudget.lean#L38), [universalPrimitive_zero](../../../GSTUniversalSelfProductPrimitive.lean#L52), [universalPrimitive_succ](../../../GSTUniversalSelfProductPrimitive.lean#L56).
**Classical tools:** C013, C038, C119, C164.

**Proposed law / composition:** Construct cover with exceptional or branch channel whose pushforward has missing alpha component.
**Decisive test:** Smooth cyclic ample cover trace preserves inherited primitive defect.

### R061 — Double-cover scalar-square anchor
**Status:** open source. **New module candidate:** GSTQuadraticResidueSource.lean.

**Inputs:** [GSTNativeEffectiveChowBudget](../../../GSTNativeEffectiveChowBudget.lean), [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean).
**Declaration hints:** [support_card_le_degree](../../../GSTNativeEffectiveChowBudget.lean#L37), [quadratic_anchor_exact](../../../GSTNativeEffectiveChowBudget.lean#L83), [divisor_supported_hodge_two_is_algebraic](../../../GSTUniversalResolvedSupportHodge.lean#L144), [resolved_support_hodge_class_is_algebraic](../../../GSTUniversalResolvedSupportHodge.lean#L129).
**Classical tools:** C059, C126, C219.

**Proposed law / composition:** Find nonsplit algebraic scalar-square certificate with nonzero target anti-sector return.
**Decisive test:** Automatic companion scaling has trivial anti eigenspace; actual divisor support needed.

### R062 — Nonhomogeneous padding
**Status:** open source. **New module candidate:** GSTNonhomogeneousStrictLetter.lean.

**Inputs:** [GSTStrictCollisionRecursion](../../../GSTStrictCollisionRecursion.lean), [GSTClassicalHodgeFiniteClosedCorrespondence](../../../GSTClassicalHodgeFiniteClosedCorrespondence.lean), [GSTClassicalHodgeCycleOperatorNaturality](../../../GSTClassicalHodgeCycleOperatorNaturality.lean).
**Declaration hints:** [compile](../../../GSTStrictCollisionRecursion.lean#L18), [pendingScore](../../../GSTStrictCollisionRecursion.lean#L15), [leftFiber_finite'](../../../GSTClassicalHodgeFiniteClosedCorrespondence.lean#L96), [FiniteClosedCorrespondence](../../../GSTClassicalHodgeFiniteClosedCorrespondence.lean#L72), [finite_hodge_family_from_one_seed](../../../GSTClassicalHodgeCycleOperatorNaturality.lean#L246), [cycleClass_cycleOperator](../../../GSTClassicalHodgeCycleOperatorNaturality.lean#L70).
**Classical tools:** C033, C037, C052, C219.

**Proposed law / composition:** Construct strict finite correspondence for target-sensitive probe on arbitrary X without transitive X automorphisms.
**Decisive test:** Collision recycling already mathematical; formalize exact weighted/reduced fiber comparison.

### R081 — Hodge-locus plus semiregularity
**Status:** open source. **New module candidate:** GSTSemiregularMarkedSpread.lean.

**Inputs:** [GSTNativeAlphaMarkedInfiniteSourceGate](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean), [GSTCardinalHilbertComponentSource](../../../GSTCardinalHilbertComponentSource.lean).
**Declaration hints:** [prescribed_alpha_isolated_period](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L55), [prescribedAlphaPeriodDefect](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L49), [class_of_component](../../../GSTCardinalHilbertComponentSource.lean#L52), [parameter_span_eq_component_span](../../../GSTCardinalHilbertComponentSource.lean#L61).
**Classical tools:** C083, C085, C099.

**Proposed law / composition:** On an actual marked source at a special period, prove its Hilbert component dominates the relevant Hodge locus via injective semiregularity map.
**Decisive test:** Can fail because the class stays Hodge but obstruction kernel nonzero.

### R082 — Relative Chow specialization from punctured disk
**Status:** open source. **New module candidate:** GSTPuncturedChowSpecialization.lean.

**Inputs:** [GSTNativeBoundedChowComplexityInfinityGate](../../../GSTNativeBoundedChowComplexityInfinityGate.lean), [GSTNativeQuantizedApproximateSource](../../../GSTNativeQuantizedApproximateSource.lean).
**Declaration hints:** [infinite_native_worlds_finite_chow_profile](../../../GSTNativeBoundedChowComplexityInfinityGate.lean#L31), [offFold_jordan](../../../GSTNativeBoundedChowComplexityInfinityGate.lean#L67), [approximate_native_rational_target_is_exact](../../../GSTNativeQuantizedApproximateSource.lean#L58), [integer_gap_for_scaled_native_error](../../../GSTNativeQuantizedApproximateSource.lean#L29).
**Classical tools:** C030, C073, C109.

**Proposed law / composition:** Find actual target cycles on punctured family with fixed profile and flat cohom class, take closure and specialize.
**Decisive test:** Do not specialize nonalgebraic formal cohom cycle.

### R083 — Algebraic normal-function graph
**Status:** open source. **New module candidate:** GSTAlgebraicNormalFunctionReturn.lean.

**Inputs:** [GSTFoldPeriodDescent](../../../GSTFoldPeriodDescent.lean), [GSTNativeAlphaMarkedInfiniteSourceGate](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean).
**Declaration hints:** [extension_base_change](../../../GSTFoldPeriodDescent.lean#L42), [extension_ramification](../../../GSTFoldPeriodDescent.lean#L47), [original_integral_cross_class_only_at_one](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L76), [oneVeryGeneralSource_descendsToOriginal](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L86).
**Classical tools:** C113, C114, C181, C182.

**Proposed law / composition:** Construct actual normal function via relative algebraic cycles and map singularity to original-X target.
**Decisive test:** An arbitrary admissible extension need not be a cycle normal function.

### R084 — LMHS weight-zero residue extraction
**Status:** open source. **New module candidate:** GSTLimitTateResidueSource.lean.

**Inputs:** [GSTPrimitiveMiddleHyperplaneRelative](../../../GSTPrimitiveMiddleHyperplaneRelative.lean), [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean).
**Declaration hints:** [primitive_middle_hyperplane_detection_zero](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L96), [primitive_middle_restriction_vanishes](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L71), [chowManyGeometricFactors_zero_below_grade](../../../GSTUniversalResolvedSupportHodge.lean#L2003), [lagrangeWeightSelector_other_zero](../../../GSTUniversalResolvedSupportHodge.lean#L807).
**Classical tools:** C109, C110, C111, C112.

**Proposed law / composition:** Identify primitive Tate class in limiting weight-zero after twist, produce actual cycle on intersections of semistable components and descend.
**Decisive test:** Weight splitting is not Chow splitting; ensure geometric component source.

### R085 — Singular coniveau filtration by affine open
**Status:** open source. **New module candidate:** GSTAffineSupportKernel.lean.

**Inputs:** [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean), [GSTUniversalPrimitiveDivisorConstruction](../../../GSTUniversalPrimitiveDivisorConstruction.lean).
**Declaration hints:** [all_hodge_two_of_affine_open_cycle_sources](../../../GSTUniversalResolvedSupportHodge.lean#L270), [targetCoupledVirtualSource_push_zero](../../../GSTUniversalResolvedSupportHodge.lean#L1404), [normalizeNativeDivisor_primitive](../../../GSTUniversalPrimitiveDivisorConstruction.lean#L74), [normalizeNativeDivisor_cycleClass](../../../GSTUniversalPrimitiveDivisorConstruction.lean#L91).
**Classical tools:** C012, C051, C123, C126.

**Proposed law / composition:** Choose affine open U where target restricts zero; use localization and lower-codim Hodge on complement.
**Decisive test:** Arbitrary affine complement may retain alpha; coniveau conjecture not premise.

### R086 — Perverse Leray nontrivial summand source
**Status:** open source. **New module candidate:** GSTPerverseNativeSummand.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean).
**Declaration hints:** [primitive_twist_mod_ample](../../../GSTSpecialCutDefectBudget.lean#L555), [primitive_self_pairing](../../../GSTSpecialCutDefectBudget.lean#L28), [resolved_support_hodge_class_is_algebraic](../../../GSTUniversalResolvedSupportHodge.lean#L129), [divisor_supported_hodge_two_is_algebraic](../../../GSTUniversalResolvedSupportHodge.lean#L144).
**Classical tools:** C119, C120, C122, C125.

**Proposed law / composition:** Construct actual algebraic cycles generating a relevant stratum of proper map with primitive alpha coupling.
**Decisive test:** Decomposition theorem alone gives cohomological summands, not algebraic projectors.

### R087 — Quadric-type discriminant generalization
**Status:** open source. **New module candidate:** GSTDiscriminantHigherCorank.lean.

**Inputs:** [GSTQuadricRulingLattice](../../../GSTQuadricRulingLattice.lean), [GSTQuadricPrimitiveRulingGeometry](../../../GSTQuadricPrimitiveRulingGeometry.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean).
**Declaration hints:** [quadComap_le_of_ruling](../../../GSTQuadricRulingLattice.lean#L105), [quadSideRetraction_ker](../../../GSTQuadricRulingLattice.lean#L58), [primitive_ruling_cycle_ne_zero](../../../GSTQuadricPrimitiveRulingGeometry.lean#L77), [primitive_iff_ruling_antisymmetry](../../../GSTQuadricPrimitiveRulingGeometry.lean#L93), [finite_readout_nonzero](../../../GSTSpecialCutDefectBudget.lean#L536), [deeper_rank_stratum_excluded](../../../GSTSpecialCutDefectBudget.lean#L366).
**Classical tools:** C119, C122, C223, C229.

**Proposed law / composition:** Extend diagonal SNC quadric discriminant ruling cycles to more general degenerations with actual trace and nonzero target.
**Decisive test:** Must verify local stalk and global extension at deeper strata.

### R088 — Exceptional ruling monodromy orientation
**Status:** open source. **New module candidate:** GSTRulingOrientationReturn.lean.

**Inputs:** [GSTQuadricRulingPointSwap](../../../GSTQuadricRulingPointSwap.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean).
**Declaration hints:** [quadricRulingIdealA_comap_swap](../../../GSTQuadricRulingPointSwap.lean#L140), [quadricRulingInvolution_apply_ideal](../../../GSTQuadricRulingPointSwap.lean#L164), [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50), [triangular_sum_double](../../../GSTSpecialCutDefectBudget.lean#L105).
**Classical tools:** C127, C111, C189, C223.

**Proposed law / composition:** Use actual orientation double cover of singular stratum for ruling difference, push class via finite degree and test alpha.
**Decisive test:** Sign monodromy can kill invariant; extending local ruling not enough.

### R089 — Pencil base locus amplification
**Status:** open source. **New module candidate:** GSTPencilExceptionalCoupling.lean.

**Inputs:** [GSTPrimitiveMiddleHyperplaneRelative](../../../GSTPrimitiveMiddleHyperplaneRelative.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean).
**Declaration hints:** [primitive_middle_has_relative_cohomology_lift](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L83), [primitive_middle_hyperplane_detection_zero](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L96), [inherited_span_cannot_detect](../../../GSTSpecialCutDefectBudget.lean#L40), [defect_kernel_le_period_kernel](../../../GSTSpecialCutDefectBudget.lean#L299).
**Classical tools:** C011, C058, C105.

**Proposed law / composition:** Design pencil whose base/support has target-sensitive excess and compute thimble+exceptional return.
**Decisive test:** Generic smooth complete-intersection base locus has inherited period zero.

### R090 — Singular cut via low-degree center resolution
**Status:** open source. **New module candidate:** GSTVariableCenterCut.lean.

**Inputs:** [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean), [GSTUniversalPrimitiveHyperplaneRelative](../../../GSTUniversalPrimitiveHyperplaneRelative.lean).
**Declaration hints:** [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24), [branch_ideal_split_pullback](../../../GSTNativeLocalExcessBranch.lean#L34), [SmoothMiddleHyperplaneBetti.primitive_iff_restriction_zero](../../../GSTUniversalPrimitiveHyperplaneRelative.lean#L85), [SmoothMiddleHyperplaneBetti.primitive_has_relative_betti_lift](../../../GSTUniversalPrimitiveHyperplaneRelative.lean#L109).
**Classical tools:** C021, C038, C059, C063.

**Proposed law / composition:** Construct variable-center cut with nonample strict transform and nonzero target period; test small-degree singular ideal.
**Decisive test:** Fixed high-degree center ample regime kills primitive restrictions.

### R091 — Special hypersurface defect via syzygies
**Status:** open source. **New module candidate:** GSTJacobianDefectPeriod.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTMiddleChowSupportBudget](../../../GSTMiddleChowSupportBudget.lean).
**Declaration hints:** [inherited_span_cannot_detect](../../../GSTSpecialCutDefectBudget.lean#L40), [defect_kernel_le_period_kernel](../../../GSTSpecialCutDefectBudget.lean#L299), [right_degree_budget](../../../GSTMiddleChowSupportBudget.lean#L15), [left_codegree_budget](../../../GSTMiddleChowSupportBudget.lean#L21).
**Classical tools:** C106, C116, C117, C215.

**Proposed law / composition:** Use Jacobian ideal syzygies/defect to construct a relation among vanishing classes and its Hodge evaluation.
**Decisive test:** Defect of hypersurface may be inherited or non-Tate.

### R092 — Cayley–Bacharach node constraints
**Status:** open source. **New module candidate:** GSTAdjointNodeCircuit.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean).
**Declaration hints:** [primitive_self_pairing](../../../GSTSpecialCutDefectBudget.lean#L28), [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50), [product_dvd_iff_separated](../../../GSTNativeLocalExcessBranch.lean#L11), [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24).
**Classical tools:** C062, C063, C116, C214, C241.

**Proposed law / composition:** Find node packets with special adjoint evaluation dependence and certify nonzero primitive period.
**Decisive test:** Dependence among polynomial evaluations not automatically thimble dependence.

### R093 — Lefschetz pencil monodromy plus Hodge module
**Status:** open source. **New module candidate:** GSTLocalGlobalTateObstruction.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTPrimitiveMiddleHyperplaneRelative](../../../GSTPrimitiveMiddleHyperplaneRelative.lean).
**Declaration hints:** [finite_readout_nonzero](../../../GSTSpecialCutDefectBudget.lean#L536), [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50), [no_linear_hyperplane_recovery_of_nonzero_primitive](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L205), [primitive_middle_restriction_vanishes](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L71).
**Classical tools:** C104, C113, C119.

**Proposed law / composition:** Compute Tate part of H^1(j_*L) for sufficiently high system and force any nonzero extension to have local singularity.
**Decisive test:** This is exact hard Hodge-sensitive step; simply-connected base not enough.

### R094 — Algebraic singularity cover nonétale in every sheet
**Status:** open source. **New module candidate:** GSTAllRamifiedTargetLocus.lean.

**Inputs:** [GSTImageThreeFiniteFieldSourceCertificates](../../../GSTImageThreeFiniteFieldSourceCertificates.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean).
**Declaration hints:** [originalP8Mod11_no_roots](../../../GSTImageThreeFiniteFieldSourceCertificates.lean#L39), [originalP12Mod11_no_roots](../../../GSTImageThreeFiniteFieldSourceCertificates.lean#L45), [norm_one_native_cover](../../../GSTSpecialCutDefectBudget.lean#L247), [norm_one_span_top](../../../GSTSpecialCutDefectBudget.lean#L227).
**Classical tools:** C189, C029, C129.

**Proposed law / composition:** Use the division-cover ramification scheme with constructible all-ramified locus, show nonempty for target class.
**Decisive test:** Generic branched covers may have unramified sheet at every point; Hodge condition essential.

### R095 — Finite-field circuit lift with uniform determinant
**Status:** open source. **New module candidate:** GSTModularGeometricLift.lean.

**Inputs:** [GSTImageThreeFiniteFieldSourceCertificates](../../../GSTImageThreeFiniteFieldSourceCertificates.lean), [GSTNativeQuantizedApproximateSource](../../../GSTNativeQuantizedApproximateSource.lean).
**Declaration hints:** [originalP8Mod11_no_roots](../../../GSTImageThreeFiniteFieldSourceCertificates.lean#L39), [originalP12Mod11_no_roots](../../../GSTImageThreeFiniteFieldSourceCertificates.lean#L45), [approximate_native_rational_target_is_exact](../../../GSTNativeQuantizedApproximateSource.lean#L58), [integer_gap_for_scaled_native_error](../../../GSTNativeQuantizedApproximateSource.lean#L29).
**Classical tools:** C204, C205, C207, C218.

**Proposed law / composition:** Localize mod q packets at fixed algebraic degree, exclude bad minors, recover rational period.
**Decisive test:** Modular packet in abstract graph not actual divisor.

### R096 — Microlocal polar multiplicity source
**Status:** open source. **New module candidate:** GSTPolarCycleHodgeDetector.lean.

**Inputs:** [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean).
**Declaration hints:** [product_dvd_iff_separated](../../../GSTNativeLocalExcessBranch.lean#L11), [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24), [inherited_span_cannot_detect](../../../GSTSpecialCutDefectBudget.lean#L40), [defect_kernel_le_period_kernel](../../../GSTSpecialCutDefectBudget.lean#L299).
**Classical tools:** C055, C119, C122, C198.

**Proposed law / composition:** Identify polar cycle of singularity/discriminant whose global Gysin detects alpha.
**Decisive test:** Local characteristic cycle could be inherited; must compute period.

### R097 — Chern–Mather / Segre correction
**Status:** open source. **New module candidate:** GSTSingularChernCorrection.lean.

**Inputs:** [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean), [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean).
**Declaration hints:** [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24), [branch_ideal_split_pullback](../../../GSTNativeLocalExcessBranch.lean#L34), [original_return_zero_of_localized_source](../../../GSTFilteredK0SourceConservation.lean#L101), [scaled_target_zero_of_character_zero](../../../GSTFilteredK0SourceConservation.lean#L70).
**Classical tools:** C055, C059, C068.

**Proposed law / composition:** Use singular cycle characteristic class correction on actual base ideal to extract primitive readout.
**Decisive test:** Do not count singular defect without actual nonzero original-X class.

### R098 — Target-sensitive incidence of moving complete intersections
**Status:** open source. **New module candidate:** GSTScalarTuplePrimitiveBirth.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTUniversalChowSourceSaturation](../../../GSTUniversalChowSourceSaturation.lean).
**Declaration hints:** [inherited_span_cannot_detect](../../../GSTSpecialCutDefectBudget.lean#L40), [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50), [commonReadoutOrbit_in_two_source_span](../../../GSTUniversalChowSourceSaturation.lean#L84), [sourceAction_seed_eq](../../../GSTUniversalChowSourceSaturation.lean#L49).
**Classical tools:** C021, C051, C062, C063.

**Proposed law / composition:** Vary p+1 scalar sections in fixed m and force base-induced Segre term outside inherited algebraic span.
**Decisive test:** Generic linear system yields inherited h^p; special base required.

### R099 — Hilbert/Chow incidence plus Gram determinant
**Status:** open source. **New module candidate:** GSTHilbertGramSource.lean.

**Inputs:** [GSTCardinalHilbertComponentSource](../../../GSTCardinalHilbertComponentSource.lean), [GSTHodgeGSTGeometricGramSource](../../../GSTHodgeGSTGeometricGramSource.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean).
**Declaration hints:** [class_of_component](../../../GSTCardinalHilbertComponentSource.lean#L52), [parameter_span_eq_component_span](../../../GSTCardinalHilbertComponentSource.lean#L61), [full_rank_wave_native_class](../../../GSTHodgeGSTGeometricGramSource.lean#L95), [bettiDual_atom](../../../GSTHodgeGSTGeometricGramSource.lean#L59), [not_cyclic_of_missing_channel](../../../GSTHodgeOrbitFrontier.lean#L61), [weight_of_full_realized_span](../../../GSTHodgeOrbitFrontier.lean#L386).
**Classical tools:** C035, C074, C200.

**Proposed law / composition:** Produce actual Hilbert components whose cycle-class Gram matrix against primitive basis has full rank.
**Decisive test:** Use actual cycles not dual vectors selected from target.

### R100 — Chow degree cutoff optimization
**Status:** open source. **New module candidate:** GSTEffectiveSourceDegree.lean.

**Inputs:** [GSTNativeEffectiveChowBudget](../../../GSTNativeEffectiveChowBudget.lean), [GSTNativeBoundedChowComplexityInfinityGate](../../../GSTNativeBoundedChowComplexityInfinityGate.lean).
**Declaration hints:** [support_card_le_degree](../../../GSTNativeEffectiveChowBudget.lean#L37), [signed_pair_cancels_unbounded_degree](../../../GSTNativeEffectiveChowBudget.lean#L69), [infinite_native_worlds_finite_chow_profile](../../../GSTNativeBoundedChowComplexityInfinityGate.lean#L31), [offFold_jordan](../../../GSTNativeBoundedChowComplexityInfinityGate.lean#L67).
**Classical tools:** C062, C210, C218.

**Proposed law / composition:** Derive target-dependent finite effective degree bound for actual source search.
**Decisive test:** No universal bound from finite-dimensional Hodge rank alone.

### R101 — Cycle space convex separation
**Status:** open source. **New module candidate:** GSTCycleConeResidual.lean.

**Inputs:** [GSTPolarizedHodgeResidualEnergy](../../../GSTPolarizedHodgeResidualEnergy.lean), [GSTMiddleChowSupportBudget](../../../GSTMiddleChowSupportBudget.lean).
**Declaration hints:** [residual_orthogonal_to_algebraic_projection](../../../GSTPolarizedHodgeResidualEnergy.lean#L44), [arbitrary_rational_gram_surplus_constructs_native_rank_birth](../../../GSTPolarizedHodgeResidualEnergy.lean#L375), [right_degree_budget](../../../GSTMiddleChowSupportBudget.lean#L15), [left_codegree_budget](../../../GSTMiddleChowSupportBudget.lean#L21).
**Classical tools:** C007, C131, C133, C199.

**Proposed law / composition:** Separate rational target from closure of effective cycle cone and derive contradiction using genuine algebraic positivity.
**Decisive test:** Cone closure may contain diffuse normalized limits; not equal cycle-group image automatically.

### R102 — Current compactness plus exact signed decomposition
**Status:** open source. **New module candidate:** GSTSignedIntegralCompactness.lean.

**Inputs:** [GSTNIntegralCalibrationGap](../../../GSTNIntegralCalibrationGap.lean), [GSTNativeCalibrationCancellation](../../../GSTNativeCalibrationCancellation.lean), [GSTNativeQuantizedApproximateSource](../../../GSTNativeQuantizedApproximateSource.lean).
**Declaration hints:** [integral_class_one_exists](../../../GSTNIntegralCalibrationGap.lean#L40), [no_nonnegative_integral_carrier_for_period_one](../../../GSTNIntegralCalibrationGap.lean#L45), [peel_exact](../../../GSTNativeCalibrationCancellation.lean#L29), [normal_degree_bound](../../../GSTNativeCalibrationCancellation.lean#L91), [approximate_native_rational_target_is_exact](../../../GSTNativeQuantizedApproximateSource.lean#L58), [integer_gap_for_scaled_native_error](../../../GSTNativeQuantizedApproximateSource.lean#L29).
**Classical tools:** C132, C134, C136, C218.

**Proposed law / composition:** Bound integral mass and cancellation of signed positive calibrated branches, exact closed cycle limit.
**Decisive test:** Normalize with unbounded denominators only with concentration argument.

### R103 — Metric-independent primitive density certificate
**Status:** open source. **New module candidate:** GSTPrimitiveDensityInvariant.lean.

**Inputs:** [GSTNCurrentCalibrationCompatibility](../../../GSTNCurrentCalibrationCompatibility.lean), [GSTPolarizedHodgeResidualEnergy](../../../GSTPolarizedHodgeResidualEnergy.lean).
**Declaration hints:** [native_linear_mass_nonnegative_implies_zero](../../../GSTNCurrentCalibrationCompatibility.lean#L46), [nonzero_native_linear_mass_has_negative_signed_cycle](../../../GSTNCurrentCalibrationCompatibility.lean#L58), [nonalgebraic_primitive_forces_positive_residual_energy](../../../GSTPolarizedHodgeResidualEnergy.lean#L105), [optimal_target_residual_step_energy_identity](../../../GSTPolarizedHodgeResidualEnergy.lean#L529).
**Classical tools:** C131, C137, C138, C144.

**Proposed law / composition:** Find uniform lower density of target-bearing current component by curvature or local energy.
**Decisive test:** Zero calibration defect alone insufficient.

### R104 — Approximately holomorphic top Chern source
**Status:** open source. **New module candidate:** GSTApproxHolomorphicReturn.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTNCurrentCalibrationCompatibility](../../../GSTNCurrentCalibrationCompatibility.lean).
**Declaration hints:** [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16), [filtration_character](../../../GSTFilteredK0SourceConservation.lean#L25), [native_linear_mass_nonnegative_implies_zero](../../../GSTNCurrentCalibrationCompatibility.lean#L46), [nonzero_native_linear_mass_has_negative_signed_cycle](../../../GSTNCurrentCalibrationCompatibility.lean#L58).
**Classical tools:** C078, C131, C143.

**Proposed law / composition:** Construct symplectic representative of topological E twist, isolate primitive part and seek bounded analytic degeneration.
**Decisive test:** Approx-holomorphic sections and growing m don't establish algebraic limit.

### R105 — Holomorphic extension across projective boundary
**Status:** open source. **New module candidate:** GSTProjectiveBundleExtension.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean).
**Declaration hints:** [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16), [filtration_character](../../../GSTFilteredK0SourceConservation.lean#L25), [affine_cycle_plus_divisor_boundary_represents_hodge_two](../../../GSTUniversalResolvedSupportHodge.lean#L224), [all_hodge_two_of_affine_open_cycle_sources](../../../GSTUniversalResolvedSupportHodge.lean#L270).
**Classical tools:** C043, C077, C087, C147, C149.

**Proposed law / composition:** Algebraize a Stein holomorphic bundle via controlled projective extension with boundary correction killed by lower codim.
**Decisive test:** Holomorphic on affine open can be nonalgebraic; extension not guaranteed.

### R106 — Algebraic matrix factorization / sheaf on hypersurface
**Status:** open source. **New module candidate:** GSTMatrixFactorizationSource.lean.

**Inputs:** [GSTCarrierAlgebraFlatComplex](../../../GSTCarrierAlgebraFlatComplex.lean), [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean).
**Declaration hints:** [carrierConvolution_zero_left](../../../GSTCarrierAlgebraFlatComplex.lean#L54), [carrierConvolution_zero_right](../../../GSTCarrierAlgebraFlatComplex.lean#L62), [finite_trace_reflects_zero](../../../GSTFilteredK0SourceConservation.lean#L45), [finite_filtered_source_character_zero](../../../GSTFilteredK0SourceConservation.lean#L54), [product_dvd_iff_separated](../../../GSTNativeLocalExcessBranch.lean#L11), [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24).
**Classical tools:** C064, C068, C082, C262.

**Proposed law / composition:** Construct actual determinantal/matrix-factorization sheaf on singular cut with primitive Chern period, resolve/push.
**Decisive test:** Formal matrices over cohomology not coherent sheaf over O_X.

### R107 — Derived Ext trace and Todd-corrected Euler discriminator
**Status:** open source. **New module candidate:** GSTToddPrimitiveEulerSource.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTHodgeGSTGeometricGramSource](../../../GSTHodgeGSTGeometricGramSource.lean).
**Declaration hints:** [finite_trace_reflects_zero](../../../GSTFilteredK0SourceConservation.lean#L45), [scaled_target_zero_of_character_zero](../../../GSTFilteredK0SourceConservation.lean#L70), [bettiDual_atom](../../../GSTHodgeGSTGeometricGramSource.lean#L59), [native_wave_intertwining](../../../GSTHodgeGSTGeometricGramSource.lean#L83).
**Classical tools:** C068, C069, C082, C086.

**Proposed law / composition:** Use target-sensitive virtual object with bilinear Euler pairing and Todd correction, then actual ch source.
**Decisive test:** If all test objects lie in known A, residual Euler invisible.

### R108 — Gersten residue from Deligne class
**Status:** open source. **New module candidate:** GSTDeligneGerstenBirth.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTNativeAlphaMarkedInfiniteSourceGate](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean).
**Declaration hints:** [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16), [filtration_character](../../../GSTFilteredK0SourceConservation.lean#L25), [no_algebraic_line_lift_at_first_order](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L106), [prescribed_alpha_isolated_period](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L55).
**Classical tools:** C081, C182, C183.

**Proposed law / composition:** Find algebraic K-residue representing desired Deligne class after local descent.
**Decisive test:** Regulator surjectivity is not known; exact obstruction needed.

### R109 — Nontrivial primitive bundle determinant normalization
**Status:** open source. **New module candidate:** GSTDeterminantNormalizedSource.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean).
**Declaration hints:** [scaled_target_zero_of_character_zero](../../../GSTFilteredK0SourceConservation.lean#L70), [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16), [primitive_twist_mod_ample](../../../GSTSpecialCutDefectBudget.lean#L555), [shifted_center_period](../../../GSTSpecialCutDefectBudget.lean#L375).
**Classical tools:** C023, C065, C067.

**Proposed law / composition:** Vary determinant and ample twists while preserving primitive period; seek SU-type algebraic bundles with target primitive higher ch.
**Decisive test:** First Chern cancellation is not higher ch existence.

### R110 — Chern connection integrability correction
**Status:** open source. **New module candidate:** GSTCurvatureIntegrabilityBirth.lean.

**Inputs:** [GSTGraphV2NativeCurvatureBirth](../../../GSTGraphV2NativeCurvatureBirth.lean), [GSTImageThreeCurvatureResonance](../../../GSTImageThreeCurvatureResonance.lean), [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean).
**Declaration hints:** [nativeCurvature_cycleClass](../../../GSTGraphV2NativeCurvatureBirth.lean#L54), [realizedCurvature_cycleClass](../../../GSTGraphV2NativeCurvatureBirth.lean#L72), [max_shuffle](../../../GSTImageThreeCurvatureResonance.lean#L54), [max_mirror](../../../GSTImageThreeCurvatureResonance.lean#L58), [scaled_target_zero_of_character_zero](../../../GSTFilteredK0SourceConservation.lean#L70), [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16).
**Classical tools:** C082, C087, C088, C142, C269.

**Proposed law / composition:** Solve F^{0,2}=0 for target-bearing connection with controlled ch, then GAGA.
**Decisive test:** A Hodge class in ch is necessary but no general existence theorem.

### R111 — Generalized Koszul moving fiber with controlled support
**Status:** open source. **New module candidate:** GSTKoszulMovingFiberNative.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTNativeCodimensionCyclePresentation](../../../GSTNativeCodimensionCyclePresentation.lean).
**Declaration hints:** [conormal_rank_drop_coefficient](../../../GSTSpecialCutDefectBudget.lean#L23), [defect_rank_bound](../../../GSTSpecialCutDefectBudget.lean#L311), [realizeFiniteCodimensionPresentation_zero](../../../GSTNativeCodimensionCyclePresentation.lean#L64), [realizeFiniteCodimensionPresentation_add](../../../GSTNativeCodimensionCyclePresentation.lean#L70).
**Classical tools:** C051, C063, C076.

**Proposed law / composition:** Express target as zero of actual rank-p quotient after graph modification; prove exact native support and Chow class.
**Decisive test:** Known construction only if algebraic E already exists.

### R112 — Finite transport of relative Chow across countable field
**Status:** open source. **New module candidate:** GSTCountableFieldChowBirth.lean.

**Inputs:** [GSTCardinalAlephOneChowDescent](../../../GSTCardinalAlephOneChowDescent.lean), [GSTNativeAlphaMarkedInfiniteSourceGate](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean).
**Declaration hints:** [uncountably_many_inputs_share_unbounded_Chow_profile](../../../GSTCardinalAlephOneChowDescent.lean#L65), [uncountable_source_worlds_have_uncountable_profile](../../../GSTCardinalAlephOneChowDescent.lean#L43), [prescribed_alpha_isolated_period](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L55), [original_integral_cross_class_only_at_one](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L76).
**Classical tools:** C030, C074, C150, C157, C270.

**Proposed law / composition:** Descend actual cycle from a bounded marked family to field of definition and original period.
**Decisive test:** Uncountability does not make Hodge class algebraic by itself.

### R113 — Exact Chow component birth via singular fibers
**Status:** open source. **New module candidate:** GSTSpecialFiberComponentBirth.lean.

**Inputs:** [GSTCardinalHilbertComponentSource](../../../GSTCardinalHilbertComponentSource.lean), [GSTImageThreeGeometricTwoSourceBirth](../../../GSTImageThreeGeometricTwoSourceBirth.lean).
**Declaration hints:** [class_of_component](../../../GSTCardinalHilbertComponentSource.lean#L52), [parameter_span_eq_component_span](../../../GSTCardinalHilbertComponentSource.lean#L61), [two_detectors_force_independence_mod_old](../../../GSTImageThreeGeometricTwoSourceBirth.lean#L36), [originalX_two_native_source_directions_independent](../../../GSTImageThreeGeometricTwoSourceBirth.lean#L86).
**Classical tools:** C035, C073, C110.

**Proposed law / composition:** Use actual degenerating components with new primitive period on special X and quantify specialized Chow class.
**Decisive test:** Flat specialization preserves given classes; can't manufacture new source by labels.

### R114 — Arithmetic specialization and lift
**Status:** open source. **New module candidate:** GSTArithmeticMarkedLift.lean.

**Inputs:** [GSTNativeCMMonodromyTwistedConstantFamily](../../../GSTNativeCMMonodromyTwistedConstantFamily.lean), [GSTNativeBoundedChowComplexityInfinityGate](../../../GSTNativeBoundedChowComplexityInfinityGate.lean).
**Declaration hints:** [originalCMCurvature_twice_algebraicSwap](../../../GSTNativeCMMonodromyTwistedConstantFamily.lean#L47), [originalSwap_involutive](../../../GSTNativeCMMonodromyTwistedConstantFamily.lean#L53), [infinite_native_worlds_finite_chow_profile](../../../GSTNativeBoundedChowComplexityInfinityGate.lean#L31), [offFold_jordan](../../../GSTNativeBoundedChowComplexityInfinityGate.lean#L67).
**Classical tools:** C184, C185, C186, C187, C171, C188.

**Proposed law / composition:** Construct algebraic reductions in good characteristics with marked compatible classes and prove lift back.
**Decisive test:** Tate conjecture and lifting obstruction both distinct; no assumption; C171 is an open general conjecture, not a premise.

### R115 — Motivic support projector via known algebraic submotive
**Status:** open source. **New module candidate:** GSTMotivicTargetProjector.lean.

**Inputs:** [GSTPrimitiveAlgebraicMotiveProjector](../../../GSTPrimitiveAlgebraicMotiveProjector.lean), [GSTUniversalChowRetractToTarget](../../../GSTUniversalChowRetractToTarget.lean).
**Declaration hints:** [algebraicProjector_apply](../../../GSTPrimitiveAlgebraicMotiveProjector.lean#L81), [algebraicProjector_idempotent](../../../GSTPrimitiveAlgebraicMotiveProjector.lean#L94), [no_unrepresented_target_from_algebraic_source](../../../GSTUniversalChowRetractToTarget.lean#L125), [actual_target_cycle_of_geometric_multi_source_birth](../../../GSTUniversalChowRetractToTarget.lean#L192).
**Classical tools:** C075, C177, C179.

**Proposed law / composition:** Find actual algebraic projector onto target using support decomposition and prove primitive seed.
**Decisive test:** General Chow–Künneth/finite dimensionality open; only known families.

### R116 — Decomposition of diagonal on auxiliary variety
**Status:** open source. **New module candidate:** GSTAuxiliaryDiagonalReturn.lean.

**Inputs:** [GSTUniversalSelfProductHodgeEquivalence](../../../GSTUniversalSelfProductHodgeEquivalence.lean), [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean).
**Declaration hints:** [representable_on_X_iff_marked_product_section_representable](../../../GSTUniversalSelfProductHodgeEquivalence.lean#L71), [every_Hodge_on_X_iff_every_marked_product_section_algebraic](../../../GSTUniversalSelfProductHodgeEquivalence.lean#L91), [targetCoupledVirtualSource_nonzero_of_period](../../../GSTUniversalResolvedSupportHodge.lean#L1511), [chowGradedConvolution_first_nonzero_product](../../../GSTUniversalResolvedSupportHodge.lean#L1903).
**Classical tools:** C179, C013, C014, C180.

**Proposed law / composition:** Find dominated/auxiliary variety with small Chow and correspondence returning target to X.
**Decisive test:** Small Chow assumption not universal; correspondence must have nonzero alpha readout.

### R117 — Kuga–Satake-type Clifford source
**Status:** open source. **New module candidate:** GSTCliffordActualReturn.lean.

**Inputs:** [GSTClassicalHodgeExactKugaSatakeCliffordAction](../../../GSTClassicalHodgeExactKugaSatakeCliffordAction.lean), [GSTK3GeometricSourceToArbitraryX](../../../GSTK3GeometricSourceToArbitraryX.lean).
**Declaration hints:** [exactKugaSatakeMap_apply](../../../GSTClassicalHodgeExactKugaSatakeCliffordAction.lean#L73), [exactKugaSatakeMap_one](../../../GSTClassicalHodgeExactKugaSatakeCliffordAction.lean#L80), [every_target_Hodge_from_scalar_K3_Chow_retract](../../../GSTK3GeometricSourceToArbitraryX.lean#L58), [all_target_Hodge_classes_covered_from_K3_source](../../../GSTK3GeometricSourceToArbitraryX.lean#L88).
**Classical tools:** C168, C151, C153.

**Proposed law / composition:** Construct actual comparison correspondence to abelian Hodge tensors for a primitive K3-type structure.
**Decisive test:** Classical KS Hodge embedding not automatically algebraic.

### R118 — Motivic finite-dimensional tensor saturation
**Status:** open source. **New module candidate:** GSTMotivicNilpotentLift.lean.

**Inputs:** [GSTFullWaveCyclicSourceCommutant](../../../GSTFullWaveCyclicSourceCommutant.lean), [GSTPrimitiveAlgebraicMotiveProjector](../../../GSTPrimitiveAlgebraicMotiveProjector.lean).
**Declaration hints:** [sourceRankOne_apply](../../../GSTFullWaveCyclicSourceCommutant.lean#L54), [scalar_commutant_of_source_cyclic](../../../GSTFullWaveCyclicSourceCommutant.lean#L64), [algebraicProjector_apply](../../../GSTPrimitiveAlgebraicMotiveProjector.lean#L81), [complementProjector_apply](../../../GSTPrimitiveAlgebraicMotiveProjector.lean#L86).
**Classical tools:** C151, C154, C177, C178, C176.

**Proposed law / composition:** Use actual correspondences and nilpotence to lift cohomological projectors if motive known finite-dimensional.
**Decisive test:** Cannot assume finite-dimensional motive for arbitrary X; C176 records open motivic conjectures, not proof inputs.

### R119 — Absolute Hodge plus explicit algebraic descent
**Status:** open source. **New module candidate:** GSTAbsoluteHodgeChowReturn.lean.

**Inputs:** [GSTNativeCMMonodromyTwistedConstantFamily](../../../GSTNativeCMMonodromyTwistedConstantFamily.lean), [GSTCardinalHilbertComponentSource](../../../GSTCardinalHilbertComponentSource.lean).
**Declaration hints:** [originalCMCurvature_twice_algebraicSwap](../../../GSTNativeCMMonodromyTwistedConstantFamily.lean#L47), [two_world_invariant_target_requires_original_source](../../../GSTNativeCMMonodromyTwistedConstantFamily.lean#L115), [class_of_component](../../../GSTCardinalHilbertComponentSource.lean#L52), [parameter_span_eq_component_span](../../../GSTCardinalHilbertComponentSource.lean#L61).
**Classical tools:** C157, C169, C175, C173.

**Proposed law / composition:** For absolute Hodge class, find algebraic witness in one period and prove marked spread/lift to target.
**Decisive test:** Absolute Hodge is weaker than algebraicity; C173 is an open conjecture, not a premise.

### R120 — Product-to-original cross-channel contraction
**Status:** open source. **New module candidate:** GSTCrossProductPrimitiveSource.lean.

**Inputs:** [GSTUniversalExternalProductCurrentSurgery](../../../GSTUniversalExternalProductCurrentSurgery.lean), [GSTUniversalSelfProductPrimitive](../../../GSTUniversalSelfProductPrimitive.lean).
**Declaration hints:** [external_surgery_zero_defect_iff_original_calibrated](../../../GSTUniversalExternalProductCurrentSurgery.lean#L104), [external_surgery_retains_primitive_defect](../../../GSTUniversalExternalProductCurrentSurgery.lean#L98), [universalPrimitive_zero](../../../GSTUniversalSelfProductPrimitive.lean#L52), [universalPrimitive_succ](../../../GSTUniversalSelfProductPrimitive.lean#L56).
**Classical tools:** C014, C052, C054.

**Proposed law / composition:** Find actual non-factorwise correspondence on product whose primitive evaluation survives pushdown.
**Decisive test:** External products and diagonal contractions alone preserve algebraic span.

### R160 — Combined residual decision theorem
**Status:** open source. **New module candidate:** GSTResidualSourceDichotomy.lean.

**Inputs:** [GSTOriginalXAllWeightsLefschetzResidual](../../../GSTOriginalXAllWeightsLefschetzResidual.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTNativeEffectiveChowBudget](../../../GSTNativeEffectiveChowBudget.lean).
**Declaration hints:** [residualProjector_class](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L135), [prescribedHodgeResidual_detector_zero](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L150), [not_cyclic_of_missing_channel](../../../GSTHodgeOrbitFrontier.lean#L61), [span_eq_top_of_approximate_residual_frame](../../../GSTHodgeOrbitFrontier.lean#L141), [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50), [finite_readout_nonzero](../../../GSTSpecialCutDefectBudget.lean#L536), [support_card_le_degree](../../../GSTNativeEffectiveChowBudget.lean#L37), [signed_budget_of_one_controlled_leg](../../../GSTNativeEffectiveChowBudget.lean#L53).
**Classical tools:** C007, C009, C199, C218.

**Proposed law / composition:** Prove every nonzero residual either actual geometric support or controlled algebraic approximation or another independently sufficient source mechanism; compile after branch resolved.
**Decisive test:** A disjunction of unproved existence claims not proof; each branch must be exhaustive by proved theorem.

### R161 — Aleph-one marked Chow descent
**Status:** open source. **New module candidate:** GSTMarkedAlephOneChowBirth.lean.

**Inputs:** [GSTCardinalAlephOneChowDescent](../../../GSTCardinalAlephOneChowDescent.lean), [GSTCardinalHilbertComponentSource](../../../GSTCardinalHilbertComponentSource.lean), [GSTNativeEffectiveChowBudget](../../../GSTNativeEffectiveChowBudget.lean).
**Declaration hints:** [uncountably_many_inputs_share_unbounded_Chow_profile](../../../GSTCardinalAlephOneChowDescent.lean#L65), [uncountable_source_worlds_have_uncountable_profile](../../../GSTCardinalAlephOneChowDescent.lean#L43), [class_of_component](../../../GSTCardinalHilbertComponentSource.lean#L52), [parameter_span_eq_component_span](../../../GSTCardinalHilbertComponentSource.lean#L61), [support_card_le_degree](../../../GSTNativeEffectiveChowBudget.lean#L37), [signed_pair_cancels_unbounded_degree](../../../GSTNativeEffectiveChowBudget.lean#L69).
**Classical tools:** C099, C150, C252, C073.

**Proposed law / composition:** Produce a genuine marked Hodge curve with uncountably many actual source fibers; use owner cardinal profile theorem to obtain dominating fixed-degree Chow component and specialize to original X.
**Decisive test:** Uncountably many world labels are insufficient; actual distinct source-bearing fibers and Hodge marking needed.

### R162 — Connected Hilbert component escape
**Status:** open source. **New module candidate:** GSTGeometricComponentEscape.lean.

**Inputs:** [GSTCardinalHilbertComponentSource](../../../GSTCardinalHilbertComponentSource.lean), [GSTCardinalConnectedNavigation](../../../GSTCardinalConnectedNavigation.lean), [GSTCardinalSimultaneousOriginalXCompiler](../../../GSTCardinalSimultaneousOriginalXCompiler.lean).
**Declaration hints:** [parameter_span_eq_component_span](../../../GSTCardinalHilbertComponentSource.lean#L61), [no_new_class_inside_component](../../../GSTCardinalHilbertComponentSource.lean#L78), [canonical_square](../../../GSTCardinalConnectedNavigation.lean#L71), [CrossWorldEdge](../../../GSTCardinalConnectedNavigation.lean#L39), [nativeWord_fresh_of_detector](../../../GSTCardinalSimultaneousOriginalXCompiler.lean#L118), [nativeCurvature_fresh_of_detector](../../../GSTCardinalSimultaneousOriginalXCompiler.lean#L138).
**Classical tools:** C251, C252, C074.

**Proposed law / composition:** Construct geometric degeneration that reaches a new actual cycle component with independent period, then use cardinal compiler and old-span detector.
**Decisive test:** Existing no_new_class_inside_component theorem excludes mere connected navigation within one cycle component.

### R163 — Graded incidence plus projective dimension transfer
**Status:** open source. **New module candidate:** GSTGradedIncidencePeriodBirth.lean.

**Inputs:** [GSTCardinalGradedIncidenceBirth](../../../GSTCardinalGradedIncidenceBirth.lean), [GSTCardinalLowHalfLefschetzTransfer](../../../GSTCardinalLowHalfLefschetzTransfer.lean), [GSTOriginalXAllWeightsLefschetzResidual](../../../GSTOriginalXAllWeightsLefschetzResidual.lean).
**Declaration hints:** [GradedIncidenceAtlas](../../../GSTCardinalGradedIncidenceBirth.lean#L47), [originalX_hodge_of_incidence_source_span](../../../GSTCardinalGradedIncidenceBirth.lean#L113), [upper_hodge_of_lower_native_sources](../../../GSTCardinalLowHalfLefschetzTransfer.lean#L38), [missing_upper_implies_missing_lower](../../../GSTCardinalLowHalfLefschetzTransfer.lean#L59), [selectedLefschetzCycle_class](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L62), [nativeLefschetzProjector_idempotent_apply](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L73).
**Classical tools:** C013, C057, C258.

**Proposed law / composition:** Construct actual incidence I between auxiliary source variety and original X with degree-correct primitive transfer; use dimensional landing bound and nonzero period.
**Decisive test:** Degree identity and formal full-rank incidence atlas cannot replace existence of actual incidence sources.

### R164 — Principal cut stalk kernel to algebraic local support
**Status:** open source. **New module candidate:** GSTPrincipalCutLocalizedChern.lean.

**Inputs:** [GSTClassicalHodgePrincipalCutKernelSheaf](../../../GSTClassicalHodgePrincipalCutKernelSheaf.lean), [GSTClassicalHodgeCanonicalIncidenceKernelReduction](../../../GSTClassicalHodgeCanonicalIncidenceKernelReduction.lean), [GSTClassicalHodgePrincipalCutNativeCycle](../../../GSTClassicalHodgePrincipalCutNativeCycle.lean).
**Declaration hints:** [closurePrincipalCut_kernel_eq_relativePrincipalCutIdeal](../../../GSTClassicalHodgePrincipalCutKernelSheaf.lean#L43), [relative_principal_cut_kernel_crown](../../../GSTClassicalHodgePrincipalCutKernelSheaf.lean#L76), [supplied_cycleClass_nativeOperator_of_directLaw](../../../GSTClassicalHodgeCanonicalIncidenceKernelReduction.lean#L220), [CanonicalMiddleBettiKernel](../../../GSTClassicalHodgeCanonicalIncidenceKernelReduction.lean#L58), [principalCutCycle_eq_sum](../../../GSTClassicalHodgePrincipalCutNativeCycle.lean#L55), [principalCutCycle_is_codimension_one](../../../GSTClassicalHodgePrincipalCutNativeCycle.lean#L88).
**Classical tools:** C236, C237, C243, C247.

**Proposed law / composition:** Extend owner principal-cut kernel/stalk constructions to actual sheaves and support-localized Chern class with target period.
**Decisive test:** Stalk-exactness of abstract kernel cannot assert existence of a global target-bearing section or cycle.

### R165 — Transverse node divisor globalization
**Status:** open source. **New module candidate:** GSTTransverseNodeWeilBirth.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean), [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean).
**Declaration hints:** [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50), [deeper_rank_stratum_excluded](../../../GSTSpecialCutDefectBudget.lean#L366), [product_dvd_iff_separated](../../../GSTNativeLocalExcessBranch.lean#L11), [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24), [divisor_supported_hodge_two_is_algebraic](../../../GSTUniversalResolvedSupportHodge.lean#L144), [ResolvedSupportGysin.nativeCycle_correct](../../../GSTUniversalResolvedSupportHodge.lean#L102).
**Classical tools:** C231, C235, C240, C236.

**Proposed law / composition:** Build actual nonfactorial local codim-three stratum and global Weil divisor on singular (p+1)-fold, then use exact excess Gysin return.
**Decisive test:** Isolated high-dimensional nodes are factorial; analytic rulings not automatically global Weil divisors.

### R166 — Thomas criterion refinement with owner signed local words
**Status:** open source. **New module candidate:** GSTThomasSignedLocalBirth.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean), [GSTNativeEffectiveChowBudget](../../../GSTNativeEffectiveChowBudget.lean).
**Declaration hints:** [signed_relation_replay](../../../GSTSpecialCutDefectBudget.lean#L584), [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50), [product_dvd_iff_separated](../../../GSTNativeLocalExcessBranch.lean#L11), [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24), [signed_budget_of_one_controlled_leg](../../../GSTNativeEffectiveChowBudget.lean#L53), [exact_trace_and_budget](../../../GSTNativeEffectiveChowBudget.lean#L18).
**Classical tools:** C232, C104, C234.

**Proposed law / composition:** Translate corrected p>=2 nodal criterion into exact marked local affine relation and stable-base period; construct independently target-bearing nodal parameter.
**Decisive test:** Criterion is equivalent research target, not an unconditional existence theorem; preserve p=1 correction.

### R167 — Formal Chow sheaf effectivity
**Status:** open source. **New module candidate:** GSTFormalSheafPeriodAlgebraization.lean.

**Inputs:** [GSTNativeEffectiveChowBudget](../../../GSTNativeEffectiveChowBudget.lean), [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTCardinalHilbertComponentSource](../../../GSTCardinalHilbertComponentSource.lean).
**Declaration hints:** [exact_trace_and_budget](../../../GSTNativeEffectiveChowBudget.lean#L18), [support_card_le_degree](../../../GSTNativeEffectiveChowBudget.lean#L37), [finite_trace_reflects_zero](../../../GSTFilteredK0SourceConservation.lean#L45), [finite_filtered_source_character_zero](../../../GSTFilteredK0SourceConservation.lean#L54), [class_of_component](../../../GSTCardinalHilbertComponentSource.lean#L52), [parameter_span_eq_component_span](../../../GSTCardinalHilbertComponentSource.lean#L61).
**Classical tools:** C237, C238, C239, C251.

**Proposed law / composition:** Try formal family of sheaves with fixed primitive ch_p period and all-order lifting; formal existence then algebraization and Chow return.
**Decisive test:** Finite jets or formal class not formal coherent sheaf; no blanket unobstructedness.

### R168 — Determinantal syzygy base-ideal birth
**Status:** open source. **New module candidate:** GSTSyzygyBaseIdealPrimitive.lean.

**Inputs:** [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTNativeEffectiveChowBudget](../../../GSTNativeEffectiveChowBudget.lean).
**Declaration hints:** [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24), [branch_ideal_split_pullback](../../../GSTNativeLocalExcessBranch.lean#L34), [inherited_span_cannot_detect](../../../GSTSpecialCutDefectBudget.lean#L40), [defect_kernel_le_period_kernel](../../../GSTSpecialCutDefectBudget.lean#L299), [support_card_le_degree](../../../GSTNativeEffectiveChowBudget.lean#L37), [exact_trace_and_budget](../../../GSTNativeEffectiveChowBudget.lean#L18).
**Classical tools:** C242, C244, C245, C063.

**Proposed law / composition:** Build base ideal from actual determinantal matrix with independent scheme Segre period, using grade and syzygy constraints.
**Decisive test:** Ambient polynomial matrices often yield only inherited Chern classes, needing new bundle or support.

### R169 — Localized Chern class on singular support
**Status:** open source. **New module candidate:** GSTLocalizedKSupportSource.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTConcentrationBudget](../../../GSTConcentrationBudget.lean), [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean).
**Declaration hints:** [localized_source_has_support](../../../GSTFilteredK0SourceConservation.lean#L86), [localized_source_zero_if_support_zero](../../../GSTFilteredK0SourceConservation.lean#L93), [covered_mass_bound](../../../GSTConcentrationBudget.lean#L14), [smooth_mass_at_dimension_gap](../../../GSTConcentrationBudget.lean#L32), [resolved_support_hodge_class_is_algebraic](../../../GSTUniversalResolvedSupportHodge.lean#L129), [targetCoupledVirtualSource_nonzero_of_period](../../../GSTUniversalResolvedSupportHodge.lean#L1511).
**Classical tools:** C247, C248, C249, C250.

**Proposed law / composition:** Produce genuine support-localized algebraic K class and bivariant push with nonzero residual period.
**Decisive test:** Localized operations preserve algebraic image; need new actual complex or section.

### R170 — Residual linked scheme via excess incidence
**Status:** open source. **New module candidate:** GSTLinkedResidualPeriod.lean.

**Inputs:** [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean), [GSTClassicalHodgePrincipalCutNativeCycle](../../../GSTClassicalHodgePrincipalCutNativeCycle.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean).
**Declaration hints:** [product_dvd_iff_separated](../../../GSTNativeLocalExcessBranch.lean#L11), [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24), [principalCutCycle_eq_sum](../../../GSTClassicalHodgePrincipalCutNativeCycle.lean#L55), [principalCutCycle_is_codimension_one](../../../GSTClassicalHodgePrincipalCutNativeCycle.lean#L88), [distinct_incidence_length_budget](../../../GSTSpecialCutDefectBudget.lean#L113), [defect_kernel_le_period_kernel](../../../GSTSpecialCutDefectBudget.lean#L299).
**Classical tools:** C246, C055, C064.

**Proposed law / composition:** Use linkage of actual schemes to isolate previously uncomputed period; derive exact residual cycle and saturation.
**Decisive test:** Residual of known zero-period algebraic cycles still zero; must create target-sensitive independently realized excess.

### R171 — Gauge-theoretic bubbling with exact primitive period
**Status:** open source. **New module candidate:** GSTGaugePrimitiveConcentration.lean.

**Inputs:** [GSTNCurrentCalibrationCompatibility](../../../GSTNCurrentCalibrationCompatibility.lean), [GSTConcentrationBudget](../../../GSTConcentrationBudget.lean), [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean).
**Declaration hints:** [nonzero_native_linear_mass_has_negative_signed_cycle](../../../GSTNCurrentCalibrationCompatibility.lean#L58), [nonzero_native_linear_mass_not_globally_nonnegative](../../../GSTNCurrentCalibrationCompatibility.lean#L71), [covered_mass_bound](../../../GSTConcentrationBudget.lean#L14), [smooth_mass_at_dimension_gap](../../../GSTConcentrationBudget.lean#L32), [original_return_zero_of_localized_source](../../../GSTFilteredK0SourceConservation.lean#L101), [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16).
**Classical tools:** C266, C267, C131, C087.

**Proposed law / composition:** Construct actual integrable Kähler gauge sequence with bounded energy and marked Chern charge, prove nonzero analytic bubble period and Chow return.
**Decisive test:** No guaranteed sequence of connections; energy concentration may carry only known directions.

### R172 — Complex Plateau filling for signed primitive source
**Status:** open source. **New module candidate:** GSTComplexBoundaryChowReturn.lean.

**Inputs:** [GSTUniversalExternalProductCurrentSurgery](../../../GSTUniversalExternalProductCurrentSurgery.lean), [GSTNCurrentCalibrationCompatibility](../../../GSTNCurrentCalibrationCompatibility.lean), [GSTNativeCalibrationCancellation](../../../GSTNativeCalibrationCancellation.lean).
**Declaration hints:** [external_surgery_retains_primitive_defect](../../../GSTUniversalExternalProductCurrentSurgery.lean#L98), [base_homology_preserved](../../../GSTUniversalExternalProductCurrentSurgery.lean#L71), [nonzero_native_linear_mass_has_negative_signed_cycle](../../../GSTNCurrentCalibrationCompatibility.lean#L58), [nonzero_native_linear_mass_not_globally_nonnegative](../../../GSTNCurrentCalibrationCompatibility.lean#L71), [normal_second_moment](../../../GSTNativeCalibrationCancellation.lean#L105), [absolute_le_of_relative](../../../GSTNativeCalibrationCancellation.lean#L18).
**Classical tools:** C268, C135, C136, C141.

**Proposed law / composition:** Build genuine boundary cycles satisfying analytic moment conditions, fill by complex chains, glue signed differences with marked rational class.
**Decisive test:** Arbitrary topological surgery is not complex Plateau admissible; preserve homology and positivity where used.

### R173 — Holomorphic direct image of marked object
**Status:** open source. **New module candidate:** GSTProperHolomorphicKReturn.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTUniversalChowRetractToTarget](../../../GSTUniversalChowRetractToTarget.lean), [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean).
**Declaration hints:** [scaled_target_zero_of_character_zero](../../../GSTFilteredK0SourceConservation.lean#L70), [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16), [construct_target_cycle_from_source_hodge_lift](../../../GSTUniversalChowRetractToTarget.lean#L71), [every_target_hodge_class_from_solved_source](../../../GSTUniversalChowRetractToTarget.lean#L90), [targetCoupledVirtualSource_nonzero_of_period](../../../GSTUniversalResolvedSupportHodge.lean#L1511), [first_chern_finite_flat_Todd_cancel](../../../GSTUniversalResolvedSupportHodge.lean#L1733).
**Classical tools:** C265, C087, C068.

**Proposed law / composition:** Find proper holomorphic auxiliary map and actual coherent object with source period; use Grauert, GAGA, GRR to land on X.
**Decisive test:** Analytic map or source must exist, and Todd correction cannot cancel target.

### R174 — Koszul source via Hartshorne–Serre reverse problem
**Status:** open source. **New module candidate:** GSTRankTwoPrimitiveBirth.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean), [GSTNativeEffectiveChowBudget](../../../GSTNativeEffectiveChowBudget.lean).
**Declaration hints:** [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16), [filtration_character](../../../GSTFilteredK0SourceConservation.lean#L25), [product_dvd_iff_separated](../../../GSTNativeLocalExcessBranch.lean#L11), [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24), [exact_trace_and_budget](../../../GSTNativeEffectiveChowBudget.lean#L18), [support_card_le_degree](../../../GSTNativeEffectiveChowBudget.lean#L37).
**Classical tools:** C261, C263, C082.

**Proposed law / composition:** For p=2 seek actual holomorphic rank-two bundle and regular section with prescribed nonzero c2 period, not starting from known codim-two subscheme.
**Decisive test:** Hartshorne–Serre direction requires existing subvariety; cannot reverse without existence theorem.

### R176 — Generically finite source transfer and exceptional correction
**Status:** open source. **New module candidate:** GSTDegreeTraceIndependentSource.lean.

**Inputs:** [GSTUniversalChowRetractToTarget](../../../GSTUniversalChowRetractToTarget.lean), [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean), [GSTStrictFiberPadding](../../../GSTStrictFiberPadding.lean).
**Declaration hints:** [SchemeFiniteDominantTwoTransfer.constructNative_correct](../../../GSTUniversalChowRetractToTarget.lean#L750), [SchemeFiniteDominantTwoTransfer.constructNative](../../../GSTUniversalChowRetractToTarget.lean#L733), [twofold_finite_diagonal_degree_cancellation](../../../GSTUniversalResolvedSupportHodge.lean#L2581), [affine_boundary_induction_constructs_original_hodge_cycle](../../../GSTUniversalResolvedSupportHodge.lean#L356), [class_sum_after_padding](../../../GSTStrictFiberPadding.lean#L14), [middleFilter_zero_of_outer](../../../GSTStrictFiberPadding.lean#L32).
**Classical tools:** C258, C058, C013.

**Proposed law / composition:** Construct a genuinely simpler smooth projective cover or modification whose relevant source is proved; trace back with degree and exceptional corrections.
**Decisive test:** Arbitrary covers preserve original Hodge problem as summand; need simplifying geometry.

### R179 — Normal-function Tate residue by nested supports
**Status:** open source. **New module candidate:** GSTNestedTateSupportBirth.lean.

**Inputs:** [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTCardinalGradedIncidenceBirth](../../../GSTCardinalGradedIncidenceBirth.lean).
**Declaration hints:** [ResolvedSupportGysin.nativeCycle_correct](../../../GSTUniversalResolvedSupportHodge.lean#L102), [targetCoupledVirtualSource_nonzero_of_period](../../../GSTUniversalResolvedSupportHodge.lean#L1511), [ordered_sizes_lower](../../../GSTSpecialCutDefectBudget.lean#L96), [defect_kernel_le_period_kernel](../../../GSTSpecialCutDefectBudget.lean#L299), [landed_class](../../../GSTCardinalGradedIncidenceBirth.lean#L80), [top_degree_necessary_for_same_codimension](../../../GSTCardinalGradedIncidenceBirth.lean#L88).
**Classical tools:** C233, C234, C119, C257.

**Proposed law / composition:** Use marked Hodge extension to attempt an actual nested support with nonzero Gysin period; descend to codim lower or small-dimensional source.
**Decisive test:** Singularity existence and support comparison remain substantive; decomposition theorem alone insufficient.

### R180 — Algebraic cobordism source atlas
**Status:** open source. **New module candidate:** GSTCobordismPrimitiveAtlas.lean.

**Inputs:** [GSTUniversalChowSourceSaturation](../../../GSTUniversalChowSourceSaturation.lean), [GSTCardinalGradedIncidenceBirth](../../../GSTCardinalGradedIncidenceBirth.lean), [GSTUniversalChowRetractToTarget](../../../GSTUniversalChowRetractToTarget.lean).
**Declaration hints:** [sourceAction_seed_eq](../../../GSTUniversalChowSourceSaturation.lean#L49), [all_native_sources_reached_from_one_seed](../../../GSTUniversalChowSourceSaturation.lean#L60), [GradedIncidenceAtlas](../../../GSTCardinalGradedIncidenceBirth.lean#L47), [landed_class](../../../GSTCardinalGradedIncidenceBirth.lean#L80), [algebraic_iff_rational_blowup_middle_class](../../../GSTUniversalChowRetractToTarget.lean#L1107), [SchemeFiniteDominantTwoTransfer.constructNative_correct](../../../GSTUniversalChowRetractToTarget.lean#L750).
**Classical tools:** C259, C260, C258.

**Proposed law / composition:** Try to construct projective maps from smooth generators with actual cobordism-to-Chow class detecting primitive alpha.
**Decisive test:** Cobordism still starts from actual algebraic maps; no rational Betti surjectivity supplied.

## P2

### R063 — Native per-letter degree naturality
**Status:** formalization. **New module candidate:** GSTNativeResidueDegreeSquare.lean.

**Inputs:** [GSTClassicalHodgeStrictCorrespondenceBettiTracePushPull](../../../GSTClassicalHodgeStrictCorrespondenceBettiTracePushPull.lean), [GSTClassicalHodgeStrictCorrespondenceBettiObstruction](../../../GSTClassicalHodgeStrictCorrespondenceBettiObstruction.lean), [GSTClassicalHodgeFiniteClosedCorrespondenceTranspose](../../../GSTClassicalHodgeFiniteClosedCorrespondenceTranspose.lean).
**Declaration hints:** [forwardAction](../../../GSTClassicalHodgeStrictCorrespondenceBettiTracePushPull.lean#L272), [transposeAction](../../../GSTClassicalHodgeStrictCorrespondenceBettiTracePushPull.lean#L276), [canonicalBettiOperator_spec](../../../GSTClassicalHodgeStrictCorrespondenceBettiObstruction.lean#L168), [canonicalBettiOperator_unique](../../../GSTClassicalHodgeStrictCorrespondenceBettiObstruction.lean#L180), [rightFiber_finite'](../../../GSTClassicalHodgeFiniteClosedCorrespondenceTranspose.lean#L100), [transpose_rightFiber_finite](../../../GSTClassicalHodgeFiniteClosedCorrespondenceTranspose.lean#L160).
**Classical tools:** C013, C052, C219.

**Proposed law / composition:** Prove actual reduced fiber residue action agrees with canonical class map for eligible letters.
**Decisive test:** Transposed finite ramified map missing left multiplicities.

### R064 — Finite flat determinantal realization
**Status:** formalization. **New module candidate:** GSTFiniteDeterminantalLetter.lean.

**Inputs:** [GSTClassicalHodgeSpineRankOneGeometricRealization](../../../GSTClassicalHodgeSpineRankOneGeometricRealization.lean), [GSTStrictCollisionRecursion](../../../GSTStrictCollisionRecursion.lean).
**Declaration hints:** [explicit_spine_native_cycle_of_rank_one](../../../GSTClassicalHodgeSpineRankOneGeometricRealization.lean#L44), [every_rank_one_hodge_class_is_native](../../../GSTClassicalHodgeSpineRankOneGeometricRealization.lean#L60), [compile](../../../GSTStrictCollisionRecursion.lean#L18), [pendingScore](../../../GSTStrictCollisionRecursion.lean#L15).
**Classical tools:** C023, C033, C063, C064.

**Proposed law / composition:** Build determinantal finite-flat probe over X×P, transfer to actual source Z, then weight-layer correction.
**Decisive test:** Check all fibers nonempty and finite, not just general fiber.

### R065 — Rank-one matrix-unit compiler
**Status:** formalization. **New module candidate:** GSTStrictMatrixUnitCompiler.lean.

**Inputs:** [GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra](../../../GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean).
**Declaration hints:** [MatrixUnitReachableByClosedCorrespondences](../../../GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean#L286), [algebraicHodgeSubspace_eq_top_of_closedCorrespondenceReachability](../../../GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean#L308), [cyclic_iff_no_invariant_seed_channel](../../../GSTHodgeOrbitFrontier.lean#L36), [not_cyclic_of_missing_channel](../../../GSTHodgeOrbitFrontier.lean#L61).
**Classical tools:** C008, C199, C201.

**Proposed law / composition:** From actual source basis and complementary algebraic probes create successor and cyclic seed.
**Decisive test:** No arbitrary Hodge dual inverse assumed.

### R066 — Rank-free realized word span
**Status:** formalization. **New module candidate:** GSTRealizedSpanCompiler.lean.

**Inputs:** [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean), [GSTClassicalHodgeRealizedCorrespondenceExpressionAlgebra](../../../GSTClassicalHodgeRealizedCorrespondenceExpressionAlgebra.lean).
**Declaration hints:** [word_of_mem_realized_span](../../../GSTHodgeOrbitFrontier.lean#L313), [weight_of_realized_span_cyclic_fold](../../../GSTHodgeOrbitFrontier.lean#L346), [ofWord_operatorPair](../../../GSTClassicalHodgeRealizedCorrespondenceExpressionAlgebra.lean#L115), [operatorPair](../../../GSTClassicalHodgeRealizedCorrespondenceExpressionAlgebra.lean#L64).
**Classical tools:** C158, C160, C201.

**Proposed law / composition:** Use actual operator algebra span and cyclic matrix condition; build rational word in certificates.
**Decisive test:** Check exact word syntax and each native letter.

### R067 — Hankel moment orbit certificate
**Status:** formalization. **New module candidate:** GSTMomentGeometryReceipt.lean.

**Inputs:** [GSTClassicalHodgeGeometricKrylovMomentDeterminant](../../../GSTClassicalHodgeGeometricKrylovMomentDeterminant.lean), [GSTHodgeFoldGaugeMomentRigidity](../../../GSTHodgeFoldGaugeMomentRigidity.lean).
**Declaration hints:** [gstSpectralMoment_det_nonzero](../../../GSTClassicalHodgeGeometricKrylovMomentDeterminant.lean#L227), [native_cycle_of_nonzero_krylov_hankel_determinant](../../../GSTClassicalHodgeGeometricKrylovMomentDeterminant.lean#L107), [foldHankel_det_gauge](../../../GSTHodgeFoldGaugeMomentRigidity.lean#L104), [foldMoment_gauge](../../../GSTHodgeFoldGaugeMomentRigidity.lean#L67).
**Classical tools:** C200, C201, C202, C217.

**Proposed law / composition:** Derive nonzero moment determinant from actual geometric pairing and same word; eliminate weights.
**Decisive test:** Hankel det synthetic signal insufficient.

### R068 — Rational spectral CRT compiler
**Status:** formalization. **New module candidate:** GSTPrimaryBlockWord.lean.

**Inputs:** [GSTQuadraticBlockOrbit](../../../GSTQuadraticBlockOrbit.lean), [GSTHodgeWeilForwardOrbit](../../../GSTHodgeWeilForwardOrbit.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean).
**Declaration hints:** [span_of_eigen_quadratic_blocks](../../../GSTQuadraticBlockOrbit.lean#L18), [surjective_of_eigen_quadratic_blocks](../../../GSTQuadraticBlockOrbit.lean#L95), [forwardGraph_weight_discharge_mixed_seed](../../../GSTHodgeWeilForwardOrbit.lean#L82), [weight_of_spanning_native_seed](../../../GSTHodgeWeilForwardOrbit.lean#L120), [cyclic_iff_no_invariant_seed_channel](../../../GSTHodgeOrbitFrontier.lean#L36), [weight_of_realized_span_cyclic_fold](../../../GSTHodgeOrbitFrontier.lean#L346).
**Classical tools:** C158, C159, C206.

**Proposed law / composition:** Separate genuine coprime primary blocks of actual fold, join seed channels.
**Decisive test:** Repeated eigenvalue may block cyclicity; no seed from zero block.

### R069 — Forward graph degree adjoint
**Status:** formalization. **New module candidate:** GSTGraphAdjointDegree.lean.

**Inputs:** [GSTHodgeWeilForwardOrbit](../../../GSTHodgeWeilForwardOrbit.lean), [GSTQuadraticBlockOrbit](../../../GSTQuadraticBlockOrbit.lean), [GSTClassicalHodgeGeometricCycleClassSpine](../../../GSTClassicalHodgeGeometricCycleClassSpine.lean).
**Declaration hints:** [forwardGraph_weight_discharge](../../../GSTHodgeWeilForwardOrbit.lean#L41), [forwardGraph_weight_discharge_mixed_seed](../../../GSTHodgeWeilForwardOrbit.lean#L82), [span_of_forward_degree_dual](../../../GSTQuadraticBlockOrbit.lean#L140), [push_pull_eq_degree_of_top_pairing](../../../GSTQuadraticBlockOrbit.lean#L124), [spine_laws_do_not_force_hodge](../../../GSTClassicalHodgeGeometricCycleClassSpine.lean#L186), [pointClass_is_hodge](../../../GSTClassicalHodgeGeometricCycleClassSpine.lean#L97).
**Classical tools:** C013, C163.

**Proposed law / composition:** Use forward pushforward graph and ST=d id on genuine Hodge fiber.
**Decisive test:** Naturality on already-realized range not sufficient to establish ST on all classes.

### R070 — Universal same-X fibration readout
**Status:** formalization. **New module candidate:** GSTStrictFibrationLetters.lean.

**Inputs:** [GSTClassicalHodgeFiniteClosedCorrespondence](../../../GSTClassicalHodgeFiniteClosedCorrespondence.lean), [GSTClassicalHodgeOneSidedFiniteCorrespondenceKrylovFinale](../../../GSTClassicalHodgeOneSidedFiniteCorrespondenceKrylovFinale.lean).
**Declaration hints:** [leftFiber_finite'](../../../GSTClassicalHodgeFiniteClosedCorrespondence.lean#L96), [mem_leftFiberFinset](../../../GSTClassicalHodgeFiniteClosedCorrespondence.lean#L107), [nativeOrbit_cycleClass](../../../GSTClassicalHodgeOneSidedFiniteCorrespondenceKrylovFinale.lean#L105), [exists_cycle](../../../GSTClassicalHodgeOneSidedFiniteCorrespondenceKrylovFinale.lean#L148).
**Classical tools:** C037, C052, C219.

**Proposed law / composition:** For actual morphism X→P^m with source of dimension m, form finite-left fiber-product letter and prove readout.
**Decisive test:** Degree and residue sum per input cycle; map may not be flat.

### R071 — Transpose correction with exceptional multiplicities
**Status:** formalization. **New module candidate:** GSTTransposeMultiplicityCorrection.lean.

**Inputs:** [GSTClassicalHodgeFiniteClosedCorrespondenceTranspose](../../../GSTClassicalHodgeFiniteClosedCorrespondenceTranspose.lean), [GSTStrictCollisionRecursion](../../../GSTStrictCollisionRecursion.lean).
**Declaration hints:** [transpose_left](../../../GSTClassicalHodgeFiniteClosedCorrespondenceTranspose.lean#L132), [transpose_right](../../../GSTClassicalHodgeFiniteClosedCorrespondenceTranspose.lean#L141), [compile](../../../GSTStrictCollisionRecursion.lean#L18), [pendingScore](../../../GSTStrictCollisionRecursion.lean#L15).
**Classical tools:** C052, C055, C219.

**Proposed law / composition:** Expand reduced versus weighted fibers and construct correction carriers or reject.
**Decisive test:** Never equate reduced-to-flat without explicit correction.

### R072 — Algebraic image invariance firewall
**Status:** proved obstruction. **New module candidate:** GSTSourceImageFirewall.lean.

**Inputs:** [GSTGraphV2NativeCurvatureBirth](../../../GSTGraphV2NativeCurvatureBirth.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean), [GSTClassicalHodgeArsenalNonCircularity](../../../GSTClassicalHodgeArsenalNonCircularity.lean).
**Declaration hints:** [realizedCurvature_cycleClass](../../../GSTGraphV2NativeCurvatureBirth.lean#L72), [realizedCurvatureCycle](../../../GSTGraphV2NativeCurvatureBirth.lean#L66), [realizedWordPair_append_cohomology](../../../GSTHodgeOrbitFrontier.lean#L280), [scaleRealizedWord_cohomology](../../../GSTHodgeOrbitFrontier.lean#L298), [algebraicHodgeSubspace_eq_top_iff](../../../GSTClassicalHodgeArsenalNonCircularity.lean#L80), [rankFreeInvariant_of_eq_top](../../../GSTClassicalHodgeArsenalNonCircularity.lean#L39).
**Classical tools:** C199, C160.

**Proposed law / composition:** Any already-realized operator preserves entire actual cycle image; no linear word generates outside it.
**Decisive test:** Use as rejection test for all proposed pure matrix routes.

### R073 — Native finite point class equivalence
**Status:** formalization. **New module candidate:** GSTPointClassSemantics.lean.

**Inputs:** [GSTClassicalHodgeGeometricCycleClassPointRigidity](../../../GSTClassicalHodgeGeometricCycleClassPointRigidity.lean), [GSTClassicalHodgeNativePointRelationDescent](../../../GSTClassicalHodgeNativePointRelationDescent.lean).
**Declaration hints:** [cycleClassFromPointGeometry_eq_finite_sum](../../../GSTClassicalHodgeGeometricCycleClassPointRigidity.lean#L144), [cycleClassFromPointGeometry_point](../../../GSTClassicalHodgeGeometricCycleClassPointRigidity.lean#L71), [rawNativeOperator_point](../../../GSTClassicalHodgeNativePointRelationDescent.lean#L325), [rawPresentationOperator_single](../../../GSTClassicalHodgeNativePointRelationDescent.lean#L305).
**Classical tools:** C052, C071.

**Proposed law / composition:** Prove operator factors through genuine cycle class equality on all native generators.
**Decisive test:** One pair of equal input classes with unequal outputs refutes.

### R074 — Cross-weight fibered compiler
**Status:** formalization. **New module candidate:** GSTCrossWeightNativeReturn.lean.

**Inputs:** [GSTClassicalHodgeCrossWeightNativePropagation](../../../GSTClassicalHodgeCrossWeightNativePropagation.lean), [GSTOriginalXAllWeightsLefschetzResidual](../../../GSTOriginalXAllWeightsLefschetzResidual.lean), [GSTHodgeProofTransport](../../../GSTHodgeProofTransport.lean).
**Declaration hints:** [maps_algebraic_hodge](../../../GSTClassicalHodgeCrossWeightNativePropagation.lean#L74), [target_algebraic_of_source_algebraic](../../../GSTClassicalHodgeCrossWeightNativePropagation.lean#L146), [selectedLefschetzCycle_class](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L62), [nativeLefschetzProjector_idempotent_apply](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L73), [orbit_readout](../../../GSTHodgeProofTransport.lean#L20), [isKrylovCyclic_of_GST_readout](../../../GSTHodgeProofTransport.lean#L36).
**Classical tools:** C005, C013, C052.

**Proposed law / composition:** Return actual lower-weight sources via algebraic cup/Gysin; correct grade .
**Decisive test:** Differing weights and codim conventions cannot be silently identified.

### R075 — Canonical cycle map functoriality
**Status:** formalization. **New module candidate:** GSTBettiChowNaturality.lean.

**Inputs:** [GSTClassicalHodgeCycleOperatorNaturality](../../../GSTClassicalHodgeCycleOperatorNaturality.lean), [GSTClassicalHodgeAnalytificationFunctoriality](../../../GSTClassicalHodgeAnalytificationFunctoriality.lean), [GSTGeometricRealizationStage2F](../../../GSTGeometricRealizationStage2F.lean).
**Declaration hints:** [cycleClass_cycleOperator](../../../GSTClassicalHodgeCycleOperatorNaturality.lean#L70), [cycleClass_range_stable](../../../GSTClassicalHodgeCycleOperatorNaturality.lean#L80), [EndomorphismAnalytification](../../../GSTClassicalHodgeAnalytificationFunctoriality.lean#L158), [complexPointMap_id](../../../GSTClassicalHodgeAnalytificationFunctoriality.lean#L65), [rationalSingularCohomologyObj](../../../GSTGeometricRealizationStage2F.lean#L89), [RationalSingularCohomology](../../../GSTGeometricRealizationStage2F.lean#L96).
**Classical tools:** C013, C016, C052.

**Proposed law / composition:** Construct cycle-class naturality for proper push and regular/flat pull across actual analytification.
**Decisive test:** Abstract maps not enough; typecheck comparison to actual singular cohomology.

### R076 — Universal canonical top pairing
**Status:** formalization. **New module candidate:** GSTCanonicalPrimitivePairing.lean.

**Inputs:** [GSTWorldPoincareDuality](../../../GSTWorldPoincareDuality.lean), [GSTHodgePoincareStrands](../../../GSTHodgePoincareStrands.lean), [GSTClassicalHodgeIntegralLefschetzTransport](../../../GSTClassicalHodgeIntegralLefschetzTransport.lean).
**Declaration hints:** [worldTopPairing_nondegenerate_left](../../../GSTWorldPoincareDuality.lean#L155), [worldTopPairing_nondegenerate_right](../../../GSTWorldPoincareDuality.lean#L165), [worldTopPairing_charge_strands_zero](../../../GSTHodgePoincareStrands.lean#L207), [worldHodgeCharge_dual](../../../GSTHodgePoincareStrands.lean#L45), [sheetDiagonalAtom_eq_smul_basis](../../../GSTClassicalHodgeIntegralLefschetzTransport.lean#L49), [sheetAtom_lefschetz_forward_exact](../../../GSTClassicalHodgeIntegralLefschetzTransport.lean#L58).
**Classical tools:** C007, C008, C013.

**Proposed law / composition:** Build rational nondegenerate primitive duality on actual X and identify canonical cup readout.
**Decisive test:** Pairing based on chosen basis not canonical without comparison.

### R077 — Actual Chow/K0 source class match
**Status:** formalization. **New module candidate:** GSTAlgebraicChernNativeMap.lean.

**Inputs:** [GSTNativeCodimensionCyclePresentation](../../../GSTNativeCodimensionCyclePresentation.lean), [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean).
**Declaration hints:** [finite_presentation_is_native_codimension_cycle](../../../GSTNativeCodimensionCyclePresentation.lean#L122), [realizeFiniteCodimensionPresentation_zero](../../../GSTNativeCodimensionCyclePresentation.lean#L64), [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16), [filtration_character](../../../GSTFilteredK0SourceConservation.lean#L25).
**Classical tools:** C067, C068, C070, C076.

**Proposed law / composition:** Integrate actual ch leading term and native codimension-cycle presentation.
**Decisive test:** Do not use topological E with same ch as algebraic.

### R078 — Bigraded canonical family independence
**Status:** formalization. **New module candidate:** GSTHodgeDataCanonicity.lean.

**Inputs:** [GSTHodgeProofScope](../../../GSTHodgeProofScope.lean), [GSTGeometricRealizationStage2G](../../../GSTGeometricRealizationStage2G.lean), [GSTClassicalHodgeExactClayStatement](../../../GSTClassicalHodgeExactClayStatement.lean).
**Declaration hints:** [noOrbitLawForZeroCycleClass](../../../GSTHodgeProofScope.lean#L14), [bigraded_betti_hodge_of_stage2g_family](../../../GSTGeometricRealizationStage2G.lean#L279), [bigraded_betti_hodge_of_stage2g_compact_family](../../../GSTGeometricRealizationStage2G.lean#L358), [exact_rational_hodge_conjecture_normal_form](../../../GSTClassicalHodgeExactClayStatement.lean#L113), [exact_rational_hodge_conjecture_finite_sum](../../../GSTClassicalHodgeExactClayStatement.lean#L119).
**Classical tools:** C001, C009, C016.

**Proposed law / composition:** Prove construction of G0 natural under actual projective isomorphisms and independent of auxiliary choices.
**Decisive test:** Arbitrary family input not proof of canonical family.

### R079 — Primitive moving-fiber base-ideal compiler
**Status:** formalization. **New module candidate:** GSTBaseIdealPowerCompiler.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTOriginalXAllWeightsLefschetzResidual](../../../GSTOriginalXAllWeightsLefschetzResidual.lean).
**Declaration hints:** [primitive_spread_power](../../../GSTSpecialCutDefectBudget.lean#L474), [primitive_twist_mod_ample](../../../GSTSpecialCutDefectBudget.lean#L555), [selectedLefschetzCycle_class](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L62), [nativeLefschetzProjector_idempotent_apply](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L73).
**Classical tools:** C039, C051, C059.

**Proposed law / composition:** Formalize mu_*(m h-E)^p and annihilation of mixed terms; actual map source interface.
**Decisive test:** Geometry of blowup and Chow pushforward not merely ring formula.

### R080 — Fixed-degree rank receipt and good primes
**Status:** formalization. **New module candidate:** GSTFixedDegreeRankReceipt.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTImageThreeFiniteFieldSourceCertificates](../../../GSTImageThreeFiniteFieldSourceCertificates.lean).
**Declaration hints:** [defect_rank_bound](../../../GSTSpecialCutDefectBudget.lean#L311), [conormal_rank_drop_coefficient](../../../GSTSpecialCutDefectBudget.lean#L23), [originalP8Mod11_no_roots](../../../GSTImageThreeFiniteFieldSourceCertificates.lean#L39), [originalP12Mod11_no_roots](../../../GSTImageThreeFiniteFieldSourceCertificates.lean#L45).
**Classical tools:** C015, C129, C204.

**Proposed law / composition:** Prove rank of stacked actual restriction/fiber finite matrices preserved outside finite primes.
**Decisive test:** Need fixed degree and exact integral lattices.

### R141 — Mayer–Vietoris generic engine
**Status:** formalization. **New module candidate:** GSTMathlibRelativeMV.lean.

**Inputs:** [MayerVietorisSES](../../../HamSandwich/SphereOddDegree/AlgebraicTopology/MayerVietorisSES.lean), [MayerVietoris](../../../HamSandwich/SphereOddDegree/AlgebraicTopology/MayerVietoris.lean).
**Declaration hints:** [mvSplitSC_shortExact](../../../HamSandwich/SphereOddDegree/AlgebraicTopology/MayerVietorisSES.lean#L666), [mvShortComplex_degreewise_shortExact](../../../HamSandwich/SphereOddDegree/AlgebraicTopology/MayerVietorisSES.lean#L790), [isIso_shortExact_δ](../../../HamSandwich/SphereOddDegree/AlgebraicTopology/MayerVietoris.lean#L81), [mvShortExact](../../../HamSandwich/SphereOddDegree/AlgebraicTopology/MayerVietoris.lean#L96).
**Classical tools:** C190, C191.

**Proposed law / composition:** Extend actual singular cohomology API and derive affine paving or relative exact sequence computations.
**Decisive test:** Do not infer Hodge algebraicity from cohom ranks.

### R142 — Projective space and Künneth API
**Status:** formalization. **New module candidate:** GSTMathlibProjectiveKunneth.lean.

**Inputs:** [GSTProjectiveOverC](../../../GSTProjectiveOverC.lean), [GSTSingularCohomologyMaps](../../../GSTSingularCohomologyMaps.lean), [GSTWorldPoincareDuality](../../../GSTWorldPoincareDuality.lean).
**Declaration hints:** [ProjectiveCoordinateRing](../../../GSTProjectiveOverC.lean#L40), [projectiveSpace](../../../GSTProjectiveOverC.lean#L49), [singularCohomologyOf_eq](../../../GSTSingularCohomologyMaps.lean#L79), [singularCohomologyObjOf](../../../GSTSingularCohomologyMaps.lean#L62), [complementFin_involutive](../../../GSTWorldPoincareDuality.lean#L37), [worldDual_involutive](../../../GSTWorldPoincareDuality.lean#L50).
**Classical tools:** C014, C192, C193.

**Proposed law / composition:** Develop actual CP^n Betti cohomology and tensor comparison, needed for canonical model checks.
**Decisive test:** Synthetic truncated graded ring not automatically singular cohomology.

### R143 — Gysin and Thom API
**Status:** formalization. **New module candidate:** GSTMathlibGysin.lean.

**Inputs:** [GSTClassicalHodgeBettiCupGysinPrimitives](../../../GSTClassicalHodgeBettiCupGysinPrimitives.lean), [GSTGeometricRealizationStage2F](../../../GSTGeometricRealizationStage2F.lean).
**Declaration hints:** [sndGysin_swap](../../../GSTClassicalHodgeBettiCupGysinPrimitives.lean#L132), [fstGysin_swap](../../../GSTClassicalHodgeBettiCupGysinPrimitives.lean#L141), [hodge_class_has_betti_cycle](../../../GSTGeometricRealizationStage2F.lean#L181), [bettiCycleSelector_spec](../../../GSTGeometricRealizationStage2F.lean#L207).
**Classical tools:** C013, C053, C193.

**Proposed law / composition:** Formalize oriented regular embedding Thom and Gysin maps with cycle-class naturality.
**Decisive test:** Correct push/pull dimensions and orientation.

### R144 — Blowup Chow and Segre API
**Status:** formalization. **New module candidate:** GSTMathlibBlowupSegre.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean).
**Declaration hints:** [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50), [extract_native_line](../../../GSTSpecialCutDefectBudget.lean#L79), [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24), [branch_ideal_split_pullback](../../../GSTNativeLocalExcessBranch.lean#L34).
**Classical tools:** C051, C058, C059.

**Proposed law / composition:** Build relative projective blowup, exceptional normal line and pushforward top powers in Mathlib modules.
**Decisive test:** Ring identity is not geometric construction.

### R145 — Chern classes and determinantal API
**Status:** formalization. **New module candidate:** GSTMathlibDeterminantalChow.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean).
**Declaration hints:** [scaled_target_zero_of_character_zero](../../../GSTFilteredK0SourceConservation.lean#L70), [localized_source_has_support](../../../GSTFilteredK0SourceConservation.lean#L86), [conormal_rank_drop_coefficient](../../../GSTSpecialCutDefectBudget.lean#L23), [sign_channel_not_in_fixed_span](../../../GSTSpecialCutDefectBudget.lean#L50).
**Classical tools:** C063, C064, C065, C067.

**Proposed law / composition:** Develop algebraic Chern classes, Whitney, Thom–Porteous regular locus to support rank-p source.
**Decisive test:** Do not encode target as axiom c_p(E)=alpha.

### R146 — Proper Chow/Hilbert family API
**Status:** formalization. **New module candidate:** GSTMathlibRelativeChow.lean.

**Inputs:** [GSTCardinalHilbertComponentSource](../../../GSTCardinalHilbertComponentSource.lean), [GSTNativeBoundedChowComplexityInfinityGate](../../../GSTNativeBoundedChowComplexityInfinityGate.lean).
**Declaration hints:** [parameter_span_eq_component_span](../../../GSTCardinalHilbertComponentSource.lean#L61), [ParameterSource](../../../GSTCardinalHilbertComponentSource.lean#L33), [infinite_native_worlds_finite_chow_profile](../../../GSTNativeBoundedChowComplexityInfinityGate.lean#L31), [offFold_jordan](../../../GSTNativeBoundedChowComplexityInfinityGate.lean#L67).
**Classical tools:** C030, C035, C073.

**Proposed law / composition:** Formalize bounded cycle parameter properness, canonical class specialization and finite profile descent.
**Decisive test:** Actual Hilbert family demanded, not abstract finite set.

### R147 — MHS and top-weight comparison API
**Status:** formalization. **New module candidate:** GSTMathlibMixedHodge.lean.

**Inputs:** [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean), [GSTPrimitiveMiddleHyperplaneRelative](../../../GSTPrimitiveMiddleHyperplaneRelative.lean).
**Declaration hints:** [proper_blowup_mixed_push](../../../GSTUniversalResolvedSupportHodge.lean#L2638), [affine_boundary_hodge_weight_successor](../../../GSTUniversalResolvedSupportHodge.lean#L415), [primitive_middle_restriction_vanishes](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L71), [primitive_middle_has_relative_cohomology_lift](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L83).
**Classical tools:** C111, C112, C119.

**Proposed law / composition:** Build pure-to-mixed strictness, proper resolution top-weight injection, lower codim return.
**Decisive test:** Requires real MHS comparisons, not arbitrary graded vector spaces.

### R148 — Vanishing cycle relative monodromy API
**Status:** formalization. **New module candidate:** GSTMathlibVanishingCycles.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTPrimitiveMiddleHyperplaneRelative](../../../GSTPrimitiveMiddleHyperplaneRelative.lean).
**Declaration hints:** [picard_one_threshold](../../../GSTSpecialCutDefectBudget.lean#L125), [conormal_rank_drop_coefficient](../../../GSTSpecialCutDefectBudget.lean#L23), [relative_middle_image_eq_primitive_kernel](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L137), [primitive_middle_has_relative_cohomology_lift](../../../GSTPrimitiveMiddleHyperplaneRelative.lean#L83).
**Classical tools:** C104, C106, C107, C190.

**Proposed law / composition:** Formalize local nodal trace sequence, Picard–Lefschetz variation and actual R_G image.
**Decisive test:** Separate topology proof from geometric localization conjecture.

### R149 — Lattice denominator API
**Status:** formalization. **New module candidate:** GSTMathlibBettiLattice.lean.

**Inputs:** [GSTNativeQuantizedApproximateSource](../../../GSTNativeQuantizedApproximateSource.lean), [GSTNativeEffectiveChowBudget](../../../GSTNativeEffectiveChowBudget.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean).
**Declaration hints:** [approximate_native_rational_target_is_exact](../../../GSTNativeQuantizedApproximateSource.lean#L58), [integer_gap_for_scaled_native_error](../../../GSTNativeQuantizedApproximateSource.lean#L29), [exact_trace_and_budget](../../../GSTNativeEffectiveChowBudget.lean#L18), [support_card_le_degree](../../../GSTNativeEffectiveChowBudget.lean#L37), [span_eq_top_of_approximate_residual_frame](../../../GSTHodgeOrbitFrontier.lean#L141), [cyclic_of_approximate_residual_orbit_frame](../../../GSTHodgeOrbitFrontier.lean#L169).
**Classical tools:** C015, C204, C218.

**Proposed law / composition:** Generalize exact trace, rational lattice gap, finite residual rank approximation to canonical Betti lattice.
**Decisive test:** Requires genuine integral class and degree bound.

### R150 — Current and calibrated chain API
**Status:** formalization. **New module candidate:** GSTMathlibCalibratedCurrents.lean.

**Inputs:** [GSTNCurrentCalibrationCompatibility](../../../GSTNCurrentCalibrationCompatibility.lean), [GSTNIntegralCalibrationGap](../../../GSTNIntegralCalibrationGap.lean), [GSTNPrimitiveGeometricSurgery](../../../GSTNPrimitiveGeometricSurgery.lean).
**Declaration hints:** [nonzero_native_linear_mass_not_globally_nonnegative](../../../GSTNCurrentCalibrationCompatibility.lean#L71), [native_linear_mass_nonnegative_implies_zero](../../../GSTNCurrentCalibrationCompatibility.lean#L46), [rational_carrier_is_calibrated](../../../GSTNIntegralCalibrationGap.lean#L77), [mass](../../../GSTNIntegralCalibrationGap.lean#L35), [surgery_mass_exact_drop](../../../GSTNPrimitiveGeometricSurgery.lean#L79), [currentMass_ge_homology_l1](../../../GSTNPrimitiveGeometricSurgery.lean#L271).
**Classical tools:** C131, C132, C136.

**Proposed law / composition:** Build typed current mass/weak convergence/rectifiability interface with exact calibration equality.
**Decisive test:** Analytic theorems not substitute for existence of minimizer.

### R151 — Period and Hodge locus API
**Status:** formalization. **New module candidate:** GSTMathlibMarkedPeriod.lean.

**Inputs:** [GSTNativeAlphaMarkedInfiniteSourceGate](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean), [GSTNativeCMMonodromyTwistedConstantFamily](../../../GSTNativeCMMonodromyTwistedConstantFamily.lean).
**Declaration hints:** [prescribed_alpha_isolated_period](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L55), [no_algebraic_line_lift_at_first_order](../../../GSTNativeAlphaMarkedInfiniteSourceGate.lean#L106), [originalCMCurvature_twice_algebraicSwap](../../../GSTNativeCMMonodromyTwistedConstantFamily.lean#L47), [originalSwap_involutive](../../../GSTNativeCMMonodromyTwistedConstantFamily.lean#L53).
**Classical tools:** C097, C098, C099.

**Proposed law / composition:** Define marked flat classes, Hodge locus and comparison with proper algebraic source component.
**Decisive test:** Isolated period and source nonexistence must remain permitted.

### R152 — Algebraic K0 and topological comparison API
**Status:** formalization. **New module candidate:** GSTMathlibK0Comparison.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTCarrierAlgebraFlatComplex](../../../GSTCarrierAlgebraFlatComplex.lean).
**Declaration hints:** [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16), [filtration_character](../../../GSTFilteredK0SourceConservation.lean#L25), [carrierConvolution_zero_left](../../../GSTCarrierAlgebraFlatComplex.lean#L54), [carrierConvolution_zero_right](../../../GSTCarrierAlgebraFlatComplex.lean#L62).
**Classical tools:** C076, C077, C078, C080.

**Proposed law / composition:** Define algebraic vs topological K0 distinctly, canonical ch map and lower filtration.
**Decisive test:** No implicit inverse from topological to algebraic.

### R153 — GAGA and integrability comparison API
**Status:** formalization. **New module candidate:** GSTMathlibAlgebraization.lean.

**Inputs:** [GSTFilteredK0SourceConservation](../../../GSTFilteredK0SourceConservation.lean), [GSTGraphV2NativeCurvatureBirth](../../../GSTGraphV2NativeCurvatureBirth.lean).
**Declaration hints:** [filtration_total](../../../GSTFilteredK0SourceConservation.lean#L16), [filtration_character](../../../GSTFilteredK0SourceConservation.lean#L25), [nativeCurvature_cycleClass](../../../GSTGraphV2NativeCurvatureBirth.lean#L54), [realizedCurvature_cycleClass](../../../GSTGraphV2NativeCurvatureBirth.lean#L72).
**Classical tools:** C082, C087, C088.

**Proposed law / composition:** Formalize holomorphic coherent sheaf algebraization and actual Atiyah ch comparison.
**Decisive test:** Do not assert arbitrary smooth bundle integrable.

### R154 — Actual graph module representation
**Status:** formalization. **New module candidate:** GSTNativeGraphAlgebra.lean.

**Inputs:** [GSTClassicalHodgeGeometricCycleClassSpine](../../../GSTClassicalHodgeGeometricCycleClassSpine.lean), [GSTClassicalHodgeNativeArsenalRepresentation](../../../GSTClassicalHodgeNativeArsenalRepresentation.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean).
**Declaration hints:** [principalCut_maps_algebraic_hodge](../../../GSTClassicalHodgeGeometricCycleClassSpine.lean#L127), [projectiveOperatorPair](../../../GSTClassicalHodgeGeometricCycleClassSpine.lean#L107), [algebraicHodgeSubspace_invariant](../../../GSTClassicalHodgeNativeArsenalRepresentation.lean#L85), [algebraicHodgeSubspace_eq_top](../../../GSTClassicalHodgeNativeArsenalRepresentation.lean#L114), [orbit_le_invariant_channel](../../../GSTHodgeOrbitFrontier.lean#L19), [cyclic_iff_no_invariant_seed_channel](../../../GSTHodgeOrbitFrontier.lean#L36).
**Classical tools:** C153, C158, C160.

**Proposed law / composition:** Define actual algebra of geometric graphs and finite rational words, compile actual invariant channels.
**Decisive test:** Algebraic graph invariance only, no synthetic operator substitution.

### R155 — Exact local word rank stress tests
**Status:** experiment. **New module candidate:** GSTSignedWordAudit.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTImageThreeFiniteFieldSourceCertificates](../../../GSTImageThreeFiniteFieldSourceCertificates.lean).
**Declaration hints:** [defect_rank_bound](../../../GSTSpecialCutDefectBudget.lean#L311), [packet_capacity](../../../GSTSpecialCutDefectBudget.lean#L498), [originalP8Mod11_no_roots](../../../GSTImageThreeFiniteFieldSourceCertificates.lean#L39), [originalP12Mod11_no_roots](../../../GSTImageThreeFiniteFieldSourceCertificates.lean#L45).
**Classical tools:** C200, C204, C216.

**Proposed law / composition:** Enumerate signed diagonal radical and long circuit rank under good primes; compare common-fixed and single-word detector.
**Decisive test:** Finite packet tests arithmetic only, actual geometry separate.

### R156 — Determinant fiber computational validation
**Status:** experiment. **New module candidate:** GSTDeterminantalExampleAudit.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTHodgeGSTGeometricGramSource](../../../GSTHodgeGSTGeometricGramSource.lean).
**Declaration hints:** [primitive_self_pairing](../../../GSTSpecialCutDefectBudget.lean#L28), [inherited_span_cannot_detect](../../../GSTSpecialCutDefectBudget.lean#L40), [bettiDual_atom](../../../GSTHodgeGSTGeometricGramSource.lean#L59), [native_wave_intertwining](../../../GSTHodgeGSTGeometricGramSource.lean#L83).
**Classical tools:** C063, C200, C209.

**Proposed law / composition:** Compute explicit minors and degeneracy ideals on algebraic example; verify fiber cohomological class and target pairing.
**Decisive test:** Matrix fixture alone cannot certify X.

### R157 — Actual source class degree and Chow family enumeration
**Status:** experiment. **New module candidate:** GSTChowDegreeExperiment.lean.

**Inputs:** [GSTNativeEffectiveChowBudget](../../../GSTNativeEffectiveChowBudget.lean), [GSTCardinalHilbertComponentSource](../../../GSTCardinalHilbertComponentSource.lean).
**Declaration hints:** [support_card_le_degree](../../../GSTNativeEffectiveChowBudget.lean#L37), [signed_pair_cancels_unbounded_degree](../../../GSTNativeEffectiveChowBudget.lean#L69), [class_of_component](../../../GSTCardinalHilbertComponentSource.lean#L52), [parameter_span_eq_component_span](../../../GSTCardinalHilbertComponentSource.lean#L61).
**Classical tools:** C062, C209, C210.

**Proposed law / composition:** For explicit X, enumerate bounded degree Hilbert/Chow components and their actual primitive periods.
**Decisive test:** Not finite complete universal all-degree search.

### R158 — Counterexample suite for source laws
**Status:** experiment. **New module candidate:** GSTUniversalSourceAdversarialSuite.lean.

**Inputs:** [GSTHodgeProofScope](../../../GSTHodgeProofScope.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean), [GSTGraphV2NativeCurvatureBirth](../../../GSTGraphV2NativeCurvatureBirth.lean).
**Declaration hints:** [noOrbitLawForZeroCycleClass](../../../GSTHodgeProofScope.lean#L14), [span_eq_top_of_approximate_frame](../../../GSTHodgeOrbitFrontier.lean#L77), [span_eq_top_of_approximate_residual_frame](../../../GSTHodgeOrbitFrontier.lean#L141), [nativeCurvature_cycleClass](../../../GSTGraphV2NativeCurvatureBirth.lean#L54), [realizedCurvature_cycleClass](../../../GSTGraphV2NativeCurvatureBirth.lean#L72).
**Classical tools:** C199, C201, C218.

**Proposed law / composition:** Add zero-map, invariant-span, bad denominator, non-Hodge global monodromy, surface nodal and high-defect-zero-period fixtures.
**Decisive test:** A failing candidate refutes only that law, not HC.

### R159 — Canonical axiom receipt audit
**Status:** experiment. **New module candidate:** GSTUniversalAxiomReceipt.lean.

**Inputs:** [GSTHodgeProofReceipts](../../../GSTHodgeProofReceipts.lean), [GSTHodgeProofSpine](../../../GSTHodgeProofSpine.lean), [GSTHodgeProofScope](../../../GSTHodgeProofScope.lean).
**Declaration hints:** [triangular_originalX_both_forms](../../../GSTHodgeProofReceipts.lean#L12), [closeAt](../../../GSTHodgeProofSpine.lean#L22), [closeFamily](../../../GSTHodgeProofSpine.lean#L28), [noOrbitLawForZeroCycleClass](../../../GSTHodgeProofScope.lean#L14).
**Classical tools:** C199.

**Proposed law / composition:** Run exact pinned toolchain, transitive import inventory, #print axioms, identify theorem hypotheses and canonical data.
**Decisive test:** Green conditional theorem not closed G2.

### R177 — Canonical operational Chow comparison for singular carriers
**Status:** formalization. **New module candidate:** GSTMathlibBivariantCycle.lean.

**Inputs:** [GSTClassicalHodgePrincipalCutGradedOperator](../../../GSTClassicalHodgePrincipalCutGradedOperator.lean), [GSTClassicalHodgeFiniteClosedCorrespondenceOperator](../../../GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean), [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean).
**Declaration hints:** [zeroToOnePresentationOperator_single](../../../GSTClassicalHodgePrincipalCutGradedOperator.lean#L79), [zeroToOneNativeOperator_point](../../../GSTClassicalHodgePrincipalCutGradedOperator.lean#L120), [presentationOperator_single](../../../GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean#L103), [nativeOperator_point](../../../GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean#L124), [product_dvd_iff_separated](../../../GSTNativeLocalExcessBranch.lean#L11), [branch_ideal_split](../../../GSTNativeLocalExcessBranch.lean#L24).
**Classical tools:** C248, C249, C053.

**Proposed law / composition:** Formalize actual bivariant operations on singular incidence and comparison to ordinary Chow on smooth original X.
**Decisive test:** Operations must be well-defined in correct variance; abstract maps not enough.

### R178 — Cardinal geometric profile and Hilbert component API
**Status:** formalization. **New module candidate:** GSTMathlibMarkedChowProfile.lean.

**Inputs:** [GSTCardinalAlephOneChowDescent](../../../GSTCardinalAlephOneChowDescent.lean), [GSTCardinalHilbertComponentSource](../../../GSTCardinalHilbertComponentSource.lean), [GSTCardinalSimultaneousOriginalXCompiler](../../../GSTCardinalSimultaneousOriginalXCompiler.lean).
**Declaration hints:** [uncountably_many_inputs_share_unbounded_Chow_profile](../../../GSTCardinalAlephOneChowDescent.lean#L65), [uncountable_source_worlds_have_uncountable_profile](../../../GSTCardinalAlephOneChowDescent.lean#L43), [class_of_component](../../../GSTCardinalHilbertComponentSource.lean#L52), [parameter_span_eq_component_span](../../../GSTCardinalHilbertComponentSource.lean#L61), [NativeGeometricFamily](../../../GSTCardinalSimultaneousOriginalXCompiler.lean#L39), [bettiWord](../../../GSTCardinalSimultaneousOriginalXCompiler.lean#L56).
**Classical tools:** C252, C253, C150.

**Proposed law / composition:** Formalize profile countability, finite connected components and locally constant actual Betti classes; prove proper specialization under marked-family premises.
**Decisive test:** Do not conclude uncountably many good source fibers without independent geometry.

## P3

### R121 — Weil fourfold mixed seed
**Status:** special family. **New module candidate:** GSTWeilSeedActualConstruction.lean.

**Inputs:** [GSTWeilFourfoldAuxiliaryExtraction](../../../GSTWeilFourfoldAuxiliaryExtraction.lean), [GSTHodgeWeilForwardOrbit](../../../GSTHodgeWeilForwardOrbit.lean), [GSTQuadraticBlockOrbit](../../../GSTQuadraticBlockOrbit.lean).
**Declaration hints:** [secantSeedCanonicalExtractedWeilComponent_nonzero](../../../GSTWeilFourfoldAuxiliaryExtraction.lean#L219), [secantSeed_exceptional_coefficient_nonzero](../../../GSTWeilFourfoldAuxiliaryExtraction.lean#L1097), [forwardGraph_weight_discharge_mixed_seed](../../../GSTHodgeWeilForwardOrbit.lean#L82), [forwardGraph_weight_of_algebraic_weil_pair](../../../GSTHodgeWeilForwardOrbit.lean#L141), [weil_ambient_quadratic_value](../../../GSTQuadraticBlockOrbit.lean#L81), [weil_ambient_quadratic_pos](../../../GSTQuadraticBlockOrbit.lean#L86).
**Classical tools:** C155, C163, C170, C162.

**Proposed law / composition:** Construct actual nonzero exceptional Weil seed and apply already checked forward graph quadratic block.
**Decisive test:** A single special family not universal; verify exact classical theorem scope.

### R122 — Generic simple Weil non-Lefschetz period
**Status:** special family. **New module candidate:** GSTWeilResidualBenchmark.lean.

**Inputs:** [GSTWeilFourfoldAuxiliaryExtraction](../../../GSTWeilFourfoldAuxiliaryExtraction.lean), [GSTCMQuadraticNativeRankForcing](../../../GSTCMQuadraticNativeRankForcing.lean).
**Declaration hints:** [extracted_fourth_power_orbit_has_rank_two](../../../GSTWeilFourfoldAuxiliaryExtraction.lean#L167), [secantSeedCanonicalExtractedWeilComponent_nonzero](../../../GSTWeilFourfoldAuxiliaryExtraction.lean#L219), [CM_NM_period_graph_rank_two_hodge](../../../GSTCMQuadraticNativeRankForcing.lean#L211), [CM_NM_dual_period_graph_rank_two_hodge](../../../GSTCMQuadraticNativeRankForcing.lean#L285).
**Classical tools:** C152, C155, C169.

**Proposed law / composition:** Test any new universal source mechanism on two exceptional directions of simple Weil fourfold.
**Decisive test:** Divisor algebra alone fails; no synthetic exceptional vector.

### R123 — CM Hilbert-basis primitive relations
**Status:** special family. **New module candidate:** GSTCMHilbertBasisNative.lean.

**Inputs:** [GSTCMRankTwoKrylovDischarge](../../../GSTCMRankTwoKrylovDischarge.lean), [GSTGraphV2CMNMPrimitiveLefschetzBridge](../../../GSTGraphV2CMNMPrimitiveLefschetzBridge.lean).
**Declaration hints:** [everyHodgeClass_is_finite_rational_combination_of_dead_or_rank_two_CM_weights](../../../GSTCMRankTwoKrylovDischarge.lean#L316), [everyHodgeClass_is_rational_algebraic_of_dead_or_rank_two_CM_weights](../../../GSTCMRankTwoKrylovDischarge.lean#L297), [cmNMNativeGraphCycle_preserves_primitive_kernel](../../../GSTGraphV2CMNMPrimitiveLefschetzBridge.lean#L52), [projectiveProductPrimitiveProfile_exact](../../../GSTGraphV2CMNMPrimitiveLefschetzBridge.lean#L93).
**Classical tools:** C155, C156, C157.

**Proposed law / composition:** Enumerate indecomposable rational Hodge character relations; construct actual cycles only for those, then tensor compile.
**Decisive test:** Finite character list not proof of their geometric realization.

### R124 — CM norm-one field generation
**Status:** special family. **New module candidate:** GSTCMNormOneGeometric.lean.

**Inputs:** [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [GSTK3TranscendentalProjector](../../../GSTK3TranscendentalProjector.lean).
**Declaration hints:** [cayley_norm_one](../../../GSTSpecialCutDefectBudget.lean#L159), [norm_one_field_top](../../../GSTSpecialCutDefectBudget.lean#L206), [divisorCorrespondenceProjector_on_divisor](../../../GSTK3TranscendentalProjector.lean#L64), [divisorCorrespondenceProjector_idempotent](../../../GSTK3TranscendentalProjector.lean#L82).
**Classical tools:** C157, C163, C167.

**Proposed law / composition:** Use algebraic isometry graph sources for norm-one elements; Cayley transform spans full CM field.
**Decisive test:** Totally real case signs collapse; verify actual isometry correspondences.

### R125 — K3 rational endomorphism source
**Status:** special family. **New module candidate:** GSTK3EndFieldNative.lean.

**Inputs:** [GSTK3TranscendentalHodgeCompleteness](../../../GSTK3TranscendentalHodgeCompleteness.lean), [GSTK3PrimitiveGram](../../../GSTK3PrimitiveGram.lean), [GSTK3TranscendentalProjector](../../../GSTK3TranscendentalProjector.lean).
**Declaration hints:** [genuineDivisorWords_algebraic](../../../GSTK3TranscendentalHodgeCompleteness.lean#L76), [diagonal_generates_hodge_mod_divisors](../../../GSTK3TranscendentalHodgeCompleteness.lean#L96), [diagonal_primitive_square](../../../GSTK3PrimitiveGram.lean#L68), [divisor_primitive_square](../../../GSTK3PrimitiveGram.lean#L76), [transcendentalCorrespondenceProjector_kills_divisor](../../../GSTK3TranscendentalProjector.lean#L113), [transcendentalCorrespondenceProjector_fixes_orthogonal](../../../GSTK3TranscendentalProjector.lean#L125).
**Classical tools:** C167, C163, C220.

**Proposed law / composition:** Generate transcendental endomorphism field from actual algebraic Hodge isometries where applicable, assemble diagonal and divisor channels.
**Decisive test:** Totally real nonscalar endomorphism case requires separate source.

### R126 — K3 scalar diagonal rank-two
**Status:** special family. **New module candidate:** GSTK3ScalarCycleBasis.lean.

**Inputs:** [GSTK3ScalarEndGhostExtinction](../../../GSTK3ScalarEndGhostExtinction.lean), [GSTK3DiagonalPrimitive](../../../GSTK3DiagonalPrimitive.lean), [GSTK3ActualPrimitiveRankTwo](../../../GSTK3ActualPrimitiveRankTwo.lean).
**Declaration hints:** [all_hodge_of_scalar_K3_geometry](../../../GSTK3ScalarEndGhostExtinction.lean#L66), [no_omniversal_ghost_on_scalar_K3_selfproduct](../../../GSTK3ScalarEndGhostExtinction.lean#L96), [diagonalPrimitiveCycle_outside_divisor_words](../../../GSTK3DiagonalPrimitive.lean#L140), [diagonalPrimitiveCycle_class](../../../GSTK3DiagonalPrimitive.lean#L63), [secondNativePrimitive_divisor_pairing](../../../GSTK3ActualPrimitiveRankTwo.lean#L95), [two_actual_native_primitives_independent](../../../GSTK3ActualPrimitiveRankTwo.lean#L107).
**Classical tools:** C008, C014, C167.

**Proposed law / composition:** Use actual diagonal and divisor tensor directions for End_Hdg T=Q.
**Decisive test:** No inference to arbitrary K3 powers with exceptional determinant tensors.

### R127 — K3 orthogonal determinant tensor
**Status:** special family. **New module candidate:** GSTK3DeterminantCycle.lean.

**Inputs:** [GSTK3PrimitiveOmniversalGraph](../../../GSTK3PrimitiveOmniversalGraph.lean), [GSTK3GeometricSourceToArbitraryX](../../../GSTK3GeometricSourceToArbitraryX.lean).
**Declaration hints:** [k3_primitive_graph_realized](../../../GSTK3PrimitiveOmniversalGraph.lean#L51), [k3_primitive_graph_lefschetz_zero](../../../GSTK3PrimitiveOmniversalGraph.lean#L62), [every_target_Hodge_from_scalar_K3_Chow_retract](../../../GSTK3GeometricSourceToArbitraryX.lean#L58), [all_target_Hodge_classes_covered_from_K3_source](../../../GSTK3GeometricSourceToArbitraryX.lean#L88).
**Classical tools:** C153, C154, C168.

**Proposed law / composition:** Construct actual orientation/determinant tensor where SO differs from O via Clifford or geometric correspondence.
**Decisive test:** Invariant alternating tensor is not automatically algebraic.

### R128 — Full symplectic abelian powers
**Status:** special family. **New module candidate:** GSTSymplecticPowerCompiler.lean.

**Inputs:** [GSTClassicalHodgeGeometricCycleClassSpine](../../../GSTClassicalHodgeGeometricCycleClassSpine.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean).
**Declaration hints:** [pointClass_is_hodge](../../../GSTClassicalHodgeGeometricCycleClassSpine.lean#L97), [correspondenceSpan_kernelStable](../../../GSTClassicalHodgeGeometricCycleClassSpine.lean#L115), [realizedWordPair_append_cohomology](../../../GSTHodgeOrbitFrontier.lean#L280), [scaleRealizedWord_cohomology](../../../GSTHodgeOrbitFrontier.lean#L298).
**Classical tools:** C152, C153, C165, C166.

**Proposed law / composition:** Use contraction generators from polarizations, graph isogenies and strict collision to close source and word.
**Decisive test:** Only actual stated Hodge group and power family.

### R129 — CM elliptic powers
**Status:** special family. **New module candidate:** GSTCMEllipticStrictWord.lean.

**Inputs:** [GSTGraphV2CMNMPrimitiveUpgrade](../../../GSTGraphV2CMNMPrimitiveUpgrade.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean).
**Declaration hints:** [cmNMNativeGraphCycle_cycleClass](../../../GSTGraphV2CMNMPrimitiveUpgrade.lean#L82), [cmNMNativeGraphCycle](../../../GSTGraphV2CMNMPrimitiveUpgrade.lean#L72), [not_cyclic_of_missing_channel](../../../GSTHodgeOrbitFrontier.lean#L61), [cyclic_iff_no_invariant_seed_channel](../../../GSTHodgeOrbitFrontier.lean#L36).
**Classical tools:** C155, C157, C166, C226.

**Proposed law / composition:** Generate Hodge tensor invariants through graph/divisor products, then native cyclic word.
**Decisive test:** Do not infer general CM abelian primitive relations generated by divisors.

### R130 — Products of generic curves
**Status:** special family. **New module candidate:** GSTCurvePowerStrictWord.lean.

**Inputs:** [GSTHodgeOneSidedOrbitBridge](../../../GSTHodgeOneSidedOrbitBridge.lean), [GSTStrictCollisionRecursion](../../../GSTStrictCollisionRecursion.lean).
**Declaration hints:** [singleton_cohomology](../../../GSTHodgeOneSidedOrbitBridge.lean#L27), [singleton_step](../../../GSTHodgeOneSidedOrbitBridge.lean#L44), [compile](../../../GSTStrictCollisionRecursion.lean#L18), [pendingScore](../../../GSTStrictCollisionRecursion.lean#L15).
**Classical tools:** C153, C225, C052.

**Proposed law / composition:** Use diagonals and divisors for full symplectic Hodge group; repair graph-only multiplicities in weight two.
**Decisive test:** Special curves may have extra Hodge tensors; multiplicity exactness.

### R131 — Products Y×C even channel
**Status:** special family. **New module candidate:** GSTProductCurveEvenReturn.lean.

**Inputs:** [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean), [GSTOriginalXAllWeightsLefschetzResidual](../../../GSTOriginalXAllWeightsLefschetzResidual.lean).
**Declaration hints:** [nonzero_middle_primitive_has_nonzero_affine_restriction](../../../GSTUniversalResolvedSupportHodge.lean#L551), [normalizedVirtualPrimitive_cross_polarization_birth](../../../GSTUniversalResolvedSupportHodge.lean#L1063), [selectedLefschetzCycle_class](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L62), [bettiLefschetzProjector_idempotent_apply](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L96).
**Classical tools:** C005, C014, C013.

**Proposed law / composition:** Primitive theta on Y gives alpha=(h_C−h_Y)theta with nonzero projection to Y, construct source under lower p.
**Decisive test:** Odd cross H^(2p−1)(Y)⊗H¹(C) killed by projection.

### R132 — Odd cross-channel via algebraic intermediate Jacobian
**Status:** special family. **New module candidate:** GSTCurveCrossChannelSource.lean.

**Inputs:** [GSTUniversalSelfProductHodgeEquivalence](../../../GSTUniversalSelfProductHodgeEquivalence.lean), [GSTK3GeometricSourceToArbitraryX](../../../GSTK3GeometricSourceToArbitraryX.lean).
**Declaration hints:** [representable_on_X_iff_marked_product_section_representable](../../../GSTUniversalSelfProductHodgeEquivalence.lean#L71), [every_Hodge_on_X_iff_every_marked_product_section_algebraic](../../../GSTUniversalSelfProductHodgeEquivalence.lean#L91), [every_target_Hodge_from_scalar_K3_Chow_retract](../../../GSTK3GeometricSourceToArbitraryX.lean#L58), [all_target_Hodge_classes_covered_from_K3_source](../../../GSTK3GeometricSourceToArbitraryX.lean#L88).
**Classical tools:** C014, C181, C230.

**Proposed law / composition:** For Y with representable relevant odd Hodge part, use actual correspondence from curve/Jacobian to realize cross Hodge morphism.
**Decisive test:** Representability in general is a generalized Hodge issue.

### R133 — Cubic fourfold plane primitive
**Status:** special family. **New module candidate:** GSTCubicPrimitiveSource.lean.

**Inputs:** [GSTCubicFourfoldPlanePrimitive](../../../GSTCubicFourfoldPlanePrimitive.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean).
**Declaration hints:** [twoPlaneCubic_individually_primitive](../../../GSTCubicFourfoldPlanePrimitive.lean#L603), [twoPlaneCubic_primitiveGram](../../../GSTCubicFourfoldPlanePrimitive.lean#L613), [cubic_plane_checkpoint](../../../GSTSpecialCutDefectBudget.lean#L33), [primitive_spread_power](../../../GSTSpecialCutDefectBudget.lean#L474).
**Classical tools:** C063, C227, C007.

**Proposed law / composition:** Verify candidate primitive period on actual plane-bearing cubic, then compare general cubic known Hodge theorem.
**Decisive test:** Plane need not exist generally; source spread requires class compatibility.

### R134 — Even quadric all-weight actual geometry
**Status:** special family. **New module candidate:** GSTQuadricCanonicalClosure.lean.

**Inputs:** [GSTQuadricWorld](../../../GSTQuadricWorld.lean), [GSTQuadricHodgeData](../../../GSTQuadricHodgeData.lean), [GSTQuadricFinalAssembly](../../../GSTQuadricFinalAssembly.lean).
**Declaration hints:** [quadricEmbedding_over_base](../../../GSTQuadricWorld.lean#L93), [quadricWorld_carrier](../../../GSTQuadricWorld.lean#L131), [quadricWeightCycleClass_seed](../../../GSTQuadricHodgeData.lean#L555), [quadricRulingOneFunctional_seedA](../../../GSTQuadricHodgeData.lean#L608), [quadricRulingSwapWord_gates](../../../GSTQuadricFinalAssembly.lean#L614), [quadric_world_hodge_closure_of_gates](../../../GSTQuadricFinalAssembly.lean#L201).
**Classical tools:** C192, C223, C008.

**Proposed law / composition:** Complete honest point topology, ruling cohomology and graph action, exercise strict compiler at all m.
**Decisive test:** Gates from synthetic quadric data cannot replace canonical proof.

### R135 — Quadric affine paving cohomology
**Status:** special family. **New module candidate:** GSTQuadricCellularBetti.lean.

**Inputs:** [GSTQuadricWorld](../../../GSTQuadricWorld.lean), [GSTQuadricRulingLattice](../../../GSTQuadricRulingLattice.lean), [GSTQuadricTruncationTower](../../../GSTQuadricTruncationTower.lean).
**Declaration hints:** [quadricEmbedding_over_base](../../../GSTQuadricWorld.lean#L93), [quadricWorld_carrier](../../../GSTQuadricWorld.lean#L131), [quadComap_le_of_ruling](../../../GSTQuadricRulingLattice.lean#L105), [quadSideRetraction_ker](../../../GSTQuadricRulingLattice.lean#L58), [quadricZLinear_ne_zero](../../../GSTQuadricTruncationTower.lean#L109), [QuadricLinearLattice](../../../GSTQuadricTruncationTower.lean#L93).
**Classical tools:** C191, C192, C223, C221.

**Proposed law / composition:** Construct cell filtration and exact cohomology rank middle 2 with actual ruling classes.
**Decisive test:** A topological cell count needs class-cycle comparison.

### R136 — Grassmannian and flag Schubert source
**Status:** special family. **New module candidate:** GSTFlagSchubertWorld.lean.

**Inputs:** [GSTGeometricRealizationStage2G](../../../GSTGeometricRealizationStage2G.lean), [GSTHodgeOrbitFrontier](../../../GSTHodgeOrbitFrontier.lean).
**Declaration hints:** [bigradedCycleSelector_spec](../../../GSTGeometricRealizationStage2G.lean#L215), [hodge_class_has_bigraded_cycle](../../../GSTGeometricRealizationStage2G.lean#L253), [realizedWordPair_append_cohomology](../../../GSTHodgeOrbitFrontier.lean#L280), [scaleRealizedWord_cohomology](../../../GSTHodgeOrbitFrontier.lean#L298).
**Classical tools:** C057, C192, C222.

**Proposed law / composition:** Build actual Schubert cycle basis and strict word as a reusable complete geometric family.
**Decisive test:** Special family only; restrictions may create primitive classes.

### R137 — Blowup of surface at arbitrary points
**Status:** special family. **New module candidate:** GSTSurfaceBlowupStrict.lean.

**Inputs:** [GSTHodgeOneSidedOrbitBridge](../../../GSTHodgeOneSidedOrbitBridge.lean), [GSTStrictCollisionRecursion](../../../GSTStrictCollisionRecursion.lean).
**Declaration hints:** [singleton_cohomology](../../../GSTHodgeOneSidedOrbitBridge.lean#L27), [singleton_step](../../../GSTHodgeOneSidedOrbitBridge.lean#L44), [compile](../../../GSTStrictCollisionRecursion.lean#L18), [pendingScore](../../../GSTStrictCollisionRecursion.lean#L15).
**Classical tools:** C010, C058, C052.

**Proposed law / composition:** Use actual pencil graph and exceptional curves, corank-one compiler; compare general smooth-center blowup.
**Decisive test:** Graph-only probe common kernel≥2 prevents same narrow scheme.

### R138 — Projective bundles and smooth blowups
**Status:** special family. **New module candidate:** GSTBirationalFamilyClosure.lean.

**Inputs:** [GSTPrimitiveProductTowerStabilization](../../../GSTPrimitiveProductTowerStabilization.lean), [GSTOriginalXAllWeightsLefschetzResidual](../../../GSTOriginalXAllWeightsLefschetzResidual.lean).
**Declaration hints:** [primitive_projective_product_power_zero](../../../GSTPrimitiveProductTowerStabilization.lean#L58), [ellipticPairSignedGram_exact](../../../GSTPrimitiveProductTowerStabilization.lean#L448), [selectedLefschetzCycle_class](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L62), [nativeLefschetzProjector_idempotent_apply](../../../GSTOriginalXAllWeightsLefschetzResidual.lean#L73).
**Classical tools:** C057, C058, C224.

**Proposed law / composition:** Transport actual algebraic basis of base/center to all weights, then strict compiler.
**Decisive test:** No proof of base/center algebraicity by formal decomposition.

### R139 — Finite-line points and one-line world
**Status:** special family. **New module candidate:** GSTFiniteLineRegression.lean.

**Inputs:** [GSTFiniteLinePointsGateDischarge](../../../GSTFiniteLinePointsGateDischarge.lean), [GSTFiniteLineHonestHodgeData](../../../GSTFiniteLineHonestHodgeData.lean), [GSTFiniteLineWorldDischarge](../../../GSTFiniteLineWorldDischarge.lean).
**Declaration hints:** [finiteLinePointsGate](../../../GSTFiniteLinePointsGateDischarge.lean#L172), [finiteLineAnalytificationUnconditional_space](../../../GSTFiniteLinePointsGateDischarge.lean#L193), [finiteLineHodgeDataHonest_analytification](../../../GSTFiniteLineHonestHodgeData.lean#L220), [finiteLineHodgeDataHonest_hone](../../../GSTFiniteLineHonestHodgeData.lean#L230), [native_GST_single_fold_orbit_law_finiteLineWorld](../../../GSTFiniteLineWorldDischarge.lean#L78).
**Classical tools:** C010, C192, C191.

**Proposed law / composition:** Reuse fully typed canonical comparison as regression for actual data; verify family scope.
**Decisive test:** Finite-line world cannot serve as universal carrier.

### R140 — Small Chow middle source
**Status:** special family. **New module candidate:** GSTSmallChowSource.lean.

**Inputs:** [GSTMiddleChowSupportBudget](../../../GSTMiddleChowSupportBudget.lean), [GSTUniversalResolvedSupportHodge](../../../GSTUniversalResolvedSupportHodge.lean).
**Declaration hints:** [right_degree_budget](../../../GSTMiddleChowSupportBudget.lean#L15), [left_codegree_budget](../../../GSTMiddleChowSupportBudget.lean#L21), [mixed_support_koszul_firstChow_source](../../../GSTUniversalResolvedSupportHodge.lean#L1934), [ResolvedSupportGysin.nativeCycle_correct](../../../GSTUniversalResolvedSupportHodge.lean#L102).
**Classical tools:** C179, C228, C013.

**Proposed law / composition:** Use support decomposition under small CH hypotheses to reduce middle source to lower-dimensional variety.
**Decisive test:** Hypothesis not universal.

### R175 — Hilbert scheme incidence and K3 determinant
**Status:** special family. **New module candidate:** GSTHilbertDeterminantIncidence.lean.

**Inputs:** [GSTPrimitiveAlgebraicMotiveProjector](../../../GSTPrimitiveAlgebraicMotiveProjector.lean), [GSTCardinalGradedIncidenceBirth](../../../GSTCardinalGradedIncidenceBirth.lean), [GSTClassicalHodgePointNormalForm](../../../GSTClassicalHodgePointNormalForm.lean).
**Declaration hints:** [algebraicProjector_apply](../../../GSTPrimitiveAlgebraicMotiveProjector.lean#L81), [complementProjector_apply](../../../GSTPrimitiveAlgebraicMotiveProjector.lean#L86), [GradedIncidenceAtlas](../../../GSTCardinalGradedIncidenceBirth.lean#L47), [originalX_hodge_of_incidence_source_span](../../../GSTCardinalGradedIncidenceBirth.lean#L113), [limitless_global_atlas_to_fibered_gst_algebraicity](../../../GSTClassicalHodgePointNormalForm.lean#L260), [realizeFiniteCodimensionPresentation_apply](../../../GSTClassicalHodgePointNormalForm.lean#L42).
**Classical tools:** C254, C255, C256, C153.

**Proposed law / composition:** Use actual partition incidence on Hilbert schemes and compare tensor block threshold with owner graded transfer law; isolate determinant channel.
**Decisive test:** Known partition bounds are not determinant algebraicity proof above threshold.

