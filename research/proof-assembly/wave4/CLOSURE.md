# GST UNIVERSAL HYPOTHESIS — THE CLOSURE VERDICT (Wave 4, task 5-a)

Module: `campaign/wave4/GSTUniversalClosure.lean` (namespace `GSTUniversalClosure`).
Every leg is a composition of the four CI-green Wave-3 modules; zero
`sorry`/`axiom`/`native_decide`; `#print axioms` on all 22 audited declarations.

## REFUTED — the literal universal is FALSE in-model
- `not_forall_data_GSTHypothesis : ¬ ∀ data : HodgeDataFamily, GSTHypothesis data`.
- Witness (Wave-3 D1): `degenerateFamily` (discrete analytification + `stashBigrading`
  + zero cycle-class map), killed at `twelvePointWorld`, weight 0, by the nonzero
  augmentation class via `noOrbitLawForZeroCycleClass`.
- Consequence: the provable universal target is G2-for-G0 (an independently
  justified canonical family), never `∀ data`.

## PROVED — unconditional
- Law ⇒ payload: `hodgeConclusion_of_GSTHypothesis` (the spine's `closeFamily`) —
  every rational Hodge class of every world is the class of an actual native cycle
  and a finite rational combination of point-cycle classes.
- Payload ⟺ Stage-2G statement: `hodgeConclusion_iff_bigradedBetti`.
- Free territory: `chart_level_free_territory` — on every chart whose rational Hodge
  fiber is `= ⊥` (`exists_cyclic_certificate_of_empty_fiber_chart`), subsingleton
  (`exists_cyclic_certificate_of_subsingleton_chart`), or monogenic by the class of
  one genuine algebraic cycle (`exists_cyclic_certificate_of_monogenic_chart`),
  cyclicity is FREE (empty word, seed = 0 or the generator); world-level
  `native_GST_single_fold_orbit_law_of_dead_or_monogenic_weights`; per-family
  `native_GST_law_of_dead_or_monogenic_world_for_family`. Landing-module mirrors.
- Cross-world: `hodgeAtWeight_of_GSTHypothesis_at_middle_world` — a family law
  realizes the Hodge statement on every exceptional center stabilized to a family
  middle world (F1 transfer composed with the law).

## EQUIVALENT TO HC — the honest closure
- `universal_GSTHypothesis_iff` (data) (hsupply : RealizedLetterSupply data) :
  `GSTHypothesis data ↔ BigradedBettiHodgeFamily data` — assembler ⟸, `stage2G_of_GST` ⟹.
- `universal_GSTHypothesis_iff_hodge_conjecture`: the same equivalence with
  `EveryHodgeClassIsRationalAlgebraic (data V)` at every world — modulo the
  realized-letter operator supply, the law IS the rational Hodge conjecture.
- The supply is NOT free: `exists_cycle_of_letter_supply_and_seed` (+ the Wave-3
  orbit-trap firewall) — a full realized letter span plus ONE algebraic seed already
  gives every Hodge class of that weight a native cycle representative; the BBHS
  premise of the assembler is exactly this seed. One frontier remains, and it is
  HC-grade (no-free-lunch: cyclicity at a live weight forces a nonzero algebraic class).

## NOT CLAIMED
- Empty-VARIETY charts (WAVE2 D3): reduces to the dead-chart case but still needs
  the uncommitted empty-space cohomology step (`Subsingleton (RationalSingularCohomology A n)`).
- Live charts of rank ≥ 2: the HC-grade core, untouched (by design and by theorem).
- No total honest family (G0) is constructed anywhere in the campaign.

## CI / registration (for the push agent)
- Append `"GSTUniversalClosure"` to the `GSTHodgeProofSpineLib` roots
  (lakefile.toml:2137-2139); regenerate the module inventory; push per WAVE2 §P.
- The module imports `GSTDegenerateFamilyRefutation` (twelve-point cone), so it is
  root-only — it can NEVER be a lane entry; roots are not in any lane closure.
- Expected axiom audit: `[propext, Classical.choice, Quot.sound]` only.

Summary: the forall-data question is answered NO (`not_forall_data_GSTHypothesis`);
the law's content is exactly the Hodge conjecture modulo the operator supply
(`universal_GSTHypothesis_iff_hodge_conjecture`); everything outside the live
rank-≥-2 core is discharged for free (`chart_level_free_territory`).
