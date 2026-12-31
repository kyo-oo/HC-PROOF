# Additional actual native verification, 00:53 IST round

Checkpoint 20c3fe7ebd6a22a3678b09723c98edd99962982e now extended by FOUR direct Lean-verified modules plus universe-generalization repair to GSTNativeVerticalPhasePulse (its main axioms checked again). Total thirteen new source modules in this round so far.

- GSTNativeRelativeVertical: genuine square-zero lift of arbitrary K-derivations to relative polynomial-base derivations. Full actual relative Jacobian ideal of the normal/tangent potential equals maximal ideal mapped to R[U] plus all variables. All relative derivations, not merely chosen rows.
- GSTNativeRelativeVerticalResidue: exact quotient by full relative ideal is canonically the genuine residue field κ at the origin. Using native actual tangent rows this holds for all r≤trdeg_K κ, with no formal tangent supply. The relative component is reduced and vertical.
- GSTNativeHomogeneousVerticalPulse: a genuine homogeneous original-X section with local Jacobian length one has length zero after any nonzero scalar times common degree axis power at the selected chart prime. True glued stalk length is measured, not a formal mask. No other primes screened.
- GSTNativeFixedActualSeamRead: nontrivial eigenread on actual closed singular chains vanishes on any fixed-locus inclusion. Uses actual chain map structure and native cocycle evaluation without importing large classical Hodge dependencies.
- GSTNativeVerticalPhasePulse: independent universe parameters for finite normal/tangent indexes; previously verified theorem statements remain unchanged except generalization.

All direct checks below use pinned local Lean v4.33.0-rc2, standard axioms only. No full remote CI dispatched or claimed. The combined checkpoint in earlier commit remains intact. Further whole-family homogenization and singular finite projection verification are pending in this supplement.

```text
gst0053/GSTNativeRelativeVertical-final.log:'GSTNativeRelativeVertical.liftRelative_C' depends on axioms: [propext, Classical.choice, Quot.sound]
gst0053/GSTNativeRelativeVertical-final.log:'GSTNativeRelativeVertical.relative_vertical_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
--
gst0053/GSTNativeRelativeVerticalResidue-final2.log:'GSTNativeRelativeVerticalResidue.origin_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
gst0053/GSTNativeRelativeVerticalResidue-final2.log:'GSTNativeRelativeVerticalResidue.actual_relative_vertical_origin' depends on axioms: [propext,
gst0053/GSTNativeRelativeVerticalResidue-final2.log- Classical.choice,
gst0053/GSTNativeRelativeVerticalResidue-final2.log- Quot.sound]
--
gst0053/GSTNativeHomogeneousVerticalPulse-final2.log:'GSTNativeHomogeneousVerticalPulse.actual_vertical_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
--
gst0053/fixed-actual.log:'GSTNativeFixedActualSeamRead.fixed_seam_read_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
--
gst0053/vertical-universe.log:'GSTNativeVerticalPhasePulse.maximal_of_length_one' depends on axioms: [propext, Classical.choice, Quot.sound]
gst0053/vertical-universe.log:'GSTNativeVerticalPhasePulse.actual_unit_scalar_extinction' depends on axioms: [propext, Classical.choice, Quot.sound]
gst0053/vertical-universe.log:'GSTNativeVerticalPhasePulse.exact_multiaxis_extinction' depends on axioms: [propext, Classical.choice, Quot.sound]

```

The precise remaining issue is independently calibrated nonzero non-seam original-X target read. Relative nonflat source and exact homogeneous extinction must not be confused with an absolute universal Hodge-class source. The top-homology/triangulation argument in the preceding report remains paper-level.
