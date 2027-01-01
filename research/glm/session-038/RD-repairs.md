# R-D repairs — GLMProposed/GLMJanW12.lean (session 038, run 53132184924, commit cee8cfc6)

No Lean toolchain in the sandbox: NOTHING below was compiled; all repairs are UNVERIFIED BY CI.
Scope: edited only `GLMProposed/GLMJanW12.lean` (+ this report and the FALSE-CLAIMS.md appendix).
No git writes. No sorry/admit/native_decide/axiom/opaque/maxHeartbeats. `#print axioms` kept.
Statement texts: untouched (`git diff` = 1 proof line changed, comments, and ONE attribute line).

The log holds 9 errors, not 14 (counted: 392, 411, 412, 433, 434, 459, 460, 511, 513).

| line | error | cause | fix | status |
|---|---|---|---|---|
| 392:19 | `ht c hc`: `t c ∈ P b` vs `t c ∈ P c` | FALSE PROOF STEP `hsP` (FALSE-CLAIMS.md): product of clearing elements need not avoid a mark `P b` for `b ≠ c` | none — whole `←` proof must be rewritten (Bézout mod `J` + `n ∈ √J`) | UNREPAIRED, stays red. The Bézout-from-maximal lemma has no pin/owner hit; not guessed. |
| 411:15 | `inferInstanceAs` failed (metavariables) | instance taken from `inferInstanceAs (P b).IsMaximal` | `apply (hmax b).eq_of_le hM.ne_top` — same lemma, same args, instance = hypothesis `hmax b` | repaired (UNVERIFIED). `Ideal.IsMaximal.eq_of_le` argument order is not in the pins; if it is wrong this line is still red. |
| 412:12 | no goals to be solved | cascade of 411 | closes with 411 | as 411 |
| 433:38, 434:32 (`interior_is_cut_mask`), 459:38, 460:32 (`jet_masks`) | cannot synthesise `(RingHom.ker (ev i)).IsPrime` | `Localization.AtPrime (RingHom.ker (ev i))` in the STATEMENT needs the instance at statement time; the `haveI` inside the proofs (437/465) is too late | added `attribute [local instance] RingHom.ker_isPrime` after `variable` in section F (owner pattern GSTNativeHomogeneousBilinearPencil.lean:20; same class of fix as W11a's W11:366). This is the one non-proof line in the diff. | repaired (UNVERIFIED) |
| 511:14, 513:14 | unknown constant | cascade: F1/F3 declarations failed | closes with 433–460 | repaired once 433–460 elaborate (UNVERIFIED) |

Note on 510: `#print axioms cut_eq_inf_marks` will keep listing `sorryAx` while 392 is open.

## Honest summary
* `cut_eq_inf_marks` — statement TRUE (FALSE-CLAIMS.md paper proof), file STAYS RED on this theorem.
  The correct Lean proof was not written; the only missing name is the maximal-Bézout step
  (`Ideal.IsMaximal.eq_of_le` signature / `Ideal.exists_add_eq_one…`), all radical-side lemmas are pinned.
* Expected error count after CI: 9 → 1 (line 392) if 411 and the attribute line both work;
  if `eq_of_le`'s order differs, 9 → 2.
