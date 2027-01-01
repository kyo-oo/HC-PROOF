# W11a — four prior red jobs vs. their ORIGINAL statements (session 038)

Worker W11a. Edited only the four allowed files + these two reports. No Lean toolchain in the
sandbox: nothing was compiled; every repair below is UNVERIFIED BY CI and must go through CI.
Statements were never edited (W11: 1 commit, current = original; W12: 2nd commit changed 3 proof
lines only; W16, W3Atk: 1 commit each). No sorry/admit/native_decide/axiom/opaque added.

## 1. GLMProposed/GLMJanW11.lean (9 CI errors) — all repaired, statements untouched

| line (orig) | error | class | repair |
|---|---|---|---|
| 64 | `ring` leaves `p ∈ M i` after `rw [← hpq]` | PROOF | `have h1 : 1 - q = p := by rw [← hpq]; ring; rw [h1]; exact hp` |
| 175/176 | `IsCoprime`/`≤` term applied without coercion | PROOF | `have hP : P ^ m ≤ P := Ideal.pow_le_self hm` (same for Q); `exact coprime_of_jet_contrast (hP hf) (hQ hQ)` — `pow_le_self {n} (hn : n ≠ 0) : I ^ n ≤ I` per pin `RingTheory_Ideal_Operations.lean:358` |
| 191 | `all_goals first · …` syntax | PARSE | `all_goals first | … | …` |
| 296/298 | `map_natCast` unused, goal `φ 14 * φ f * φ g = 14 * φ f * φ g` | PROOF/API | `simp only [map_mul, map_ofNat]` (pattern used in owner files, e.g. GSTNativeConormalUnitPulse.lean:29) |
| 338 | `Ideal.le_comap_pow φ (ker ψ i)` arg order | PROOF/API | `Ideal.le_comap_pow (K := RingHom.ker (ψ i)) φ m hx` — signature `(n : ℕ) : K.comap f ^ n ≤ (K ^ n).comap f` (pin RingTheory_Ideal_Maps_pin.lean:693) |
| 330 | unsolved (cascade of 338) | — | closed by the 338 repair |
| 366 | `failed to synthesize GradedRing grade` | NOTATION/instance | added `attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq` in section `OriginalChart` (exactly what owner files do, e.g. GSTNativeIncidenceBranchPulse.lean:13). Statement unchanged. |

Truth on paper: all 24 W11 statements TRUE (owner `sectionAt = H+a*f+b*g+a*b*f*g`, `sevenReturn = 14*f*g`,
`incoming_left/right`, `interior`, `exact_jets`). No false claim. `#print axioms` lines kept.

## 2. GLMProposed/GLMJanW12.lean (17 CI errors) — partially repaired, statements untouched

| line | error | class | status |
|---|---|---|---|
| 351, 374, 432, 457 | `maximalIdeal` unknown identifier (autoImplicit junk `maximalIdeal : x✝`, which also poisoned `hlen` in later goals) | NOTATION | REPAIRED: `IsLocalRing.maximalIdeal (Localization.AtPrime …)` (owner spelling, GSTNativeHomogeneousBilinearPencil.lean:48). This is a name repair inside hypotheses, not a change of content. |
| 384 | `rw [Finset.mul_prod_erase …]` pattern not found (wrong direction) | PROOF | REPAIRED: proved `(∏ b, t b) * x = (t b₀ * x) * ∏ b ∈ univ.erase b₀, t b` by `rw [Finset.mul_prod_erase Finset.univ t (Finset.mem_univ b₀)]; ring`, then `J.mul_mem_right`. |
| 365 | `M.exists_minimalPrimes_le hJM` arg mismatch | PROOF/API | UNFIXED. Real signature (pin RingTheory_Ideal_MinimalPrime_Basic.lean:75): `Ideal.exists_minimalPrimes_le [J.IsPrime] (e : I ≤ J) : ∃ p ∈ I.minimalPrimes, p ≤ J`. Needs the `M.IsPrime` instance in scope and `(I := J)`. |
| 391 | `ht c hc` : `t c ∈ P b` vs `t c ∉ P c` | PROOF ERROR (the step is mathematically wrong) | UNFIXED — see FALSE-CLAIMS.md: the step `hsP` ("product of clearing elements avoids every mark") is false for `c ≠ b`; the THEOREM `cut_eq_inf_marks` is TRUE by a different argument (there). Whole proof must be rewritten. |
| 406 | heartbeat timeout | cascade (junk context) | UNFIXED, same signature fix as 365. |
| 431, 456 | `(RingHom.ker (ev i)).IsPrime` not synthesised | cascade | expected to disappear once `maximalIdeal` is fixed (instance `mark_isPrime` context); UNVERIFIED. |
| 434, 461 | unsolved goals | cascade | same. |
| 507, 509 | unknown `interior_is_cut_mask`, `jet_masks` | cascade | same. |

W12 theorems not listed compiled green in run9 (first 24 `#print axioms` lines clean, incl. `sorryAx` only
for `cut_eq_inf_marks`).

## 3. GLMProposed/GLMJanW16.lean (23 errors) — NOT REACHED

Not edited. PARSE error at :99 (`unexpected token 'λ'; expected '⟨⟩'`) makes later names unknown
(`threeMark_interaction`, `silent_under_word`, `silent_under_products`, `witness_target_true`).
No truth verdict claimed.

## 4. GLMProposed/GLMPairW3Atk.lean (101 errors) — NOT REACHED (last by instruction)

Not edited, not guessed at.

## Identifier verification (grep of repo .lean files, excluding GLMProposed)
`Ideal.pow_le_self` (9 files), `Ideal.le_comap_pow` (pin), `RingHom.comap_ker` (pin + 2 files),
`Ideal.isCoprime_of_isMaximal` (pin :725), `map_ofNat` (8 files), `IsLocalRing.maximalIdeal` (owner files),
`Finset.mul_prod_erase` (GSTOwnerMatchingWaveBirth.lean:415), `MvPolynomial.gradedAlgebra` local instance
(GSTNativeIncidenceBranchPulse.lean:13). All introduced identifiers occur in the repo.

## Next step
Push the two edited files to CI. W12 needs a second pass on `cut_eq_inf_marks` (rewrite with the
Bezout-mod-J argument), then W16 parse fix, then W3Atk.
