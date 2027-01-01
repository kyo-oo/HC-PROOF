# GLM Session 037 — swarm launch ledger (honest record)

Owner: BOSS (GitHub `kyo-oo`). Integrator: the GLM coordinator of this chat. Branch:
`glm53/universal-gst-word`. Sandbox: z.ai cloud sandbox, **maximum 4 concurrent sub-agents**
(observed; a 5th launch is refused), 2 CPUs, no Lean toolchain (campaign law: Lean runs on
GitHub Actions only). Every worker ran alone (no sub-agents), wrote only its own report and at
most one new `GLMProposed/GLMS37W<NN>.lean`, never touched git or credentials.

## Counts (as of 08:15 UTC)

| quantity | value |
|---|---|
| distinct worker tasks ordered | 40 (A.1–8, B.9–16, C.17–24, D.25–32, E.33–40) |
| simultaneous limit observed | 4 |
| launched | 40 of 40 |
| completed | 40 (W10 by a lighter re-run after the first run was stopped) |
| stopped and reassigned | 1 (W10: first run killed after 15+ min on a sympy/Groebner sweep) |
| failed launches (API limit) | 0 |
| repair workers (not among the 40) | R1 (W35, W20, W23, W13, W11, W22: 79 errors addressed), R2 (W16, W14, W27, W26, W28: 37 errors addressed); integrator repairs on W06, W07, W09, W15, W18, W24, W30, W53, PairD, PairE, PairW3A, RulingFold |

## Per-worker record

State on run 53108040899 (commit `136ef5b9`); the final state on the last commit is the table in
`SESSION-037-RETURN.md` §6/§7b.


"Lean" = the worker's Mathlib-only file (all labelled `ABSTRACT-LEAN-UNCHECKED` until CI
elaborates them). "CI" refers to the run on the commit that first carried the file; the final
state is the table in `SESSION-037-RETURN.md`.

| worker | task | status | Lean file | first CI run | state at first CI |
|---|---|---|---|---|---|
| W01 | A.1 target signature sheet | completed | — | — | — |
| W02 | A.2 detector from residual | completed | GLMS37W02 | 53097120434 | green |
| W37 | repair GLMJanAcceptance | completed | (repair) | 53099410139 | green |
| W38 | circularity audit | completed | GLMS37W38 | 53097120434 | green |
| W03 | A.3 q-sensitive parameter | completed | GLMS37W03 | 53099410139 | green |
| W08 | A.8 preselected bank, degenerate record | completed | GLMS37W08 | 53099410139 | green |
| W17 | C.17 native pivot trap | completed | GLMS37W17 | 53099410139 | green |
| W19 | C.19 lower-grade descent | completed | GLMS37W19 | 53099410139 | green |
| W04 | A.4 degree acquisition law | completed | GLMS37W04 | 53102094626 | green |
| W05 | A.5 selected factors | completed | GLMS37W05 | 53102094626 | green |
| W18 | C.18 complementary probe | completed | GLMS37W18 | 53105773707 | red (3 first-compile errors; repaired locally, run 53108040899) |
| W20 | C.20 radical case | completed | GLMS37W20 | 53105773707 | red (12; repair R1) |
| W21 | C.21 finite left geometry | completed | GLMS37W21 | 53102094626 | green |
| W22 | C.22 atoms pair signal | completed | GLMS37W22 | 53105773707 | red (9; repair R1) |
| W23 | C.23 commutator escape | completed | GLMS37W23 | 53105773707 | red (9; repair R1) |
| W24 | C.24 point gap audit | completed | GLMS37W24 | 53105773707 | red (2; repaired locally, run 53108040899) |
| W36 | repairs round 2 | completed | (repair GLMW52) | 53105773707 | green |
| W06 | A.6 nonreduced lengths | completed | GLMS37W06 | 53105773707 | red (2; repaired locally, run 53108040899) |
| W07 | A.7 signed push detector | completed | GLMS37W07 | 53105773707 | red (3; repaired locally, run 53108040899) |
| W09 | B.9 lower-grade centre | completed | GLMS37W09 | 53105773707 | red (1; repaired locally, run 53108040899) |
| W11 | B.11 expected codimension | completed | GLMS37W11 | 53105773707 | red (5; repair R1) |
| W13 | B.13 excess singular contacts | completed | GLMS37W13 | 53105773707 | red (8; repair R1) |
| W15 | B.15 exceptional transport | completed | GLMS37W15 | 53105773707 | red (1; repaired locally, run 53108040899) |
| W35 | E.35 fold supply lemma | completed | GLMS37W35 | 53105773707 | red (36; repair R1) |
| W14 | B.14 symbolic mutation | completed | GLMS37W14 | 53108040899 | pending |
| W16 | B.16 trace detector audit | completed | GLMS37W16 | 53108040899 | pending |
| W25 | D.25 moving conductor | completed | GLMS37W25 | 53108040899 | pending |
| W26 | D.26 anti-restriction | completed | GLMS37W26 | 53108040899 | pending |
| W27 | D.27 node bank | completed | GLMS37W27 | 53108040899 | pending |
| W28 | D.28 orientation transfer | completed | GLMS37W28 | 53108040899 | pending |
| W29 | D.29 nonsplit incidence | completed | GLMS37W29 | next push | pending |
| W30 | D.30 hypersurface cokernel | completed | GLMS37W30 | next push | pending |
| W31 | D.31 lower-grade trace transport | completed | GLMS37W31 | next push | pending |
| W39 | repair Mathlib modules | completed | (repair GLMJanW14 statements corrected) | 53105773707 | green after correction |
| W10 | A.10 (symbolic sweep) | stopped, re-run queued | — | — | — |
| W12 | B.12 exceptional multiplicity | completed | — | — | — |
| W32 | D.32 blindness stress test | running | GLMS37W32 (optional) | — | — |
| W33 | E.33 live seeds, empty fibres | running | GLMS37W33 | — | — |
| W34 | E.34 monogenic chart cyclic | running | GLMS37W34 | — | — |
| W40 | E.40 adversarial reproduction | queued | — | — | — |

W12 wrote no Lean file (its deliverable is the two-method exact integer check of the exceptional
multiplicity, 1330 triples, 0 mismatches — evidence, not proof).

## Repairs made by the integrator between runs

* Run 53105773707 → push `136ef5b9`: GLMS37W06 (drop a closing `omega`, add `mul_one`),
  GLMS37W07 (`map_smul` before `hq`, `simp at h`, explicit `constructor` for `mul_ne_zero`),
  GLMS37W09 (`show` to beta-reduce), GLMS37W15 (`rcases` instead of `Or.resolve_left`),
  GLMS37W18 (`LinearMap.sum_apply`, `LinearMap.flip B w`), GLMS37W24 (swap the two outputs of
  `Submodule.exists_dual_map_eq_bot_of_notMem`), GLMW53 (`sup_le (α := Submodule ℚ F)`),
  GLMPairE (type ascription of `⊤`). None of these changes a statement.
* Lake roots: 15 owner modules of `GLMPairD`'s import cone registered in `GLMOwnerSupportLib`
  (they existed as files but in no library, so Lake could not resolve the imports).
