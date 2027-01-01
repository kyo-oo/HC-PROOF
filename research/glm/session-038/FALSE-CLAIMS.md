# FALSE CLAIMS — session 038, W11a (four prior red jobs, checked against ORIGINAL statements)

Scope: `GLMProposed/GLMJanW11.lean`, `GLMJanW12.lean`, `GLMJanW16.lean`, `GLMProposed/GLMPairW3Atk.lean`
(original = first commit: W11/W12/W16 `884663c7`, W3Atk `f7bb59e8`). Statement texts were never changed.
Honest labels: no Lean toolchain in this sandbox; nothing here was compiled. Truth verdicts are
paper mathematics against the owner definitions.

## Result: NO ORIGINAL THEOREM STATEMENT SHOWN FALSE

No statement in the four files was shown false, so nothing is listed below as a false claim.

### Checked and found TRUE (paper proof)

* GLMJanW11, all 24 theorem statements (see W11a-four-red-red-files report for the per-error table).
  In particular `marks_coprime_of_jets` (f=1 mod M0, f=0 mod M1, order m>=1, forces `1 = (1-f) + f`
  with `1-f = -(f-1) ∈ M0^m ⊆ M0`, `f ∈ M1^m ⊆ M1`), `eval_kernels_coprime` (explicit Bezout
  witness `1 - (v - c(ev j v)) * c((ev i v - ev j v)⁻¹)`), `coprime_of_distinct_maximal`.
* GLMJanW12 `cut_eq_inf_marks` — TRUE, but the committed PROOF is wrong (see below). Paper proof:
  let x ∈ ⋂ P b. For each b, `x/1 ∈ m_{P b} = J_{P b}` gives t b ∉ P b with t b * x ∈ J.
  P b maximal ⇒ `1 = p b + r b * t b`, hence `x ≡ p b * x (mod J)` for every b. Multiplying the
  congruences gives `x ≡ n * x (mod J)` with `n = ∏ p b ∈ ⋂ P b`. Every prime Q ⊇ J contains a
  minimal prime of J, which is some mark, so `n ∈ ⋂ P b ⊆ √J`, i.e. `n^k ∈ J` for some k.
  Then `(1 - n^k) * x = (1 + n + … + n^(k-1)) * ((1 - n) * x) ∈ J` and `n^k * x ∈ J`, so `x ∈ J`.
* GLMJanW12 `interior_is_cut_mask`, `interior_not_in_center`, `jet_masks`: TRUE given
  `cut_eq_inf_marks` (direct from its conclusion plus `maskOf_val`).

### NOT a false statement, but a FALSE PROOF STEP (recorded so it is not re-committed)

GLMJanW12 `cut_eq_inf_marks`, proof step `hsP : ∀ b, (∏ c, t c) ∉ P b` (file lines ~388-391 at
original commit). The step claims the product of the clearing elements avoids every mark because
"some factor `t c ∈ P b` contradicts `ht c : t c ∉ P c`". That only works when `c = b`; for
`c ≠ b` the element `t c` may perfectly well lie in `P b`. Counterexample to the STEP:
R = k × k, P 0 = k × 0, P 1 = 0 × k, t 0 = (0, 1), t 1 = (1, 0); then `t 0 ∉ P 0`, `t 1 ∉ P 1`,
yet `t 0 * t 1 = 0 ∈ P 0 ∩ P 1`. (The theorem itself is still true by the different argument above.)
Status: left UNREPAIRED in this session (time); the whole proof needs replacing by the argument above.

### Not reached

`GLMJanW16.lean` and `GLMPairW3Atk.lean` were NOT checked statement-by-statement in this session
(deadline). The W16 CI log shows a PARSE error at :99 (`λ` where `⟩` expected) which makes later
names unknown; several W16 errors are unknown constants created by that cascade
(`threeMark_interaction`, `silent_under_word`, `silent_under_products`, `witness_target_true`).
No truth verdict is claimed for W16 / W3Atk statements.

## R-D follow-up (session 038, run 53132184924 / cee8cfc6) — `cut_eq_inf_marks` still UNREPAIRED

The false step `hsP` is still in `GLMProposed/GLMJanW12.lean` (now line ~392) and the theorem stays
red on it, by decision: the rewrite (Bézout mod `J` + `n ∈ √J`) could not be written with lemma
names confirmed in the repo before the deadline, so nothing was guessed. Lemmas CONFIRMED in the
pins (`research/pin/mathlib-51e6992/`): `Ideal.mem_radical_iff` (Operations:805), `Ideal.le_radical`
(Operations:811), `Ideal.radical_eq_sInf` (Operations:932), `Ideal.mem_sInf` (Ideal_Lattice:82),
`Ideal.exists_minimalPrimes_le` (MinimalPrime_Basic:75, already compiles in this proof).
Lemma with NO pin/owner hit, needed for the Bézout step "P maximal, t ∉ P ⇒ ∃ p ∈ P, r, p + r*t = 1":
`Ideal.IsMaximal.eq_of_le` (argument order unconfirmed; the same unconfirmed order is what the
existing line 411 uses) and any `Ideal.exists_add_eq_one…`/maximal-Bézout lemma. The correct proof
was NOT attempted in Lean. See RD-repairs.md for the per-error table.
