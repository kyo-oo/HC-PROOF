/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W32).

Task D.32 (blindness stress test), abstract content.  Mathlib-only; no repository import; never
compiled here (no toolchain in the sandbox).

Setting of every statement: `F` is a ℚ-vector space (abstractly the Hodge fibre / the degree-`2p`
cohomology), `C` the ℚ-space of genuine cycles, `cl : C →ₗ[ℚ] F` the cycle-class map, and a
*detector* is a linear functional `q : F →ₗ[ℚ] ℚ`.  A cycle `c` is *read* by `q` when `q (cl c) ≠ 0`.

Three abstract blindness laws, one per kind of blind example recorded by DOT:

* §1 `supplied_cycles_blind`, `no_read_when_supplied_in_S`: a detector vanishing on a submodule `S`
  reads nothing in `S`; if every supplied cycle has class in `S`, no supplied cycle is read.
  `no_read_at_zero_record` is BRIEF F4 (the zero cycle-class record): every detector with
  `q α ≠ 0` reads no supplied cycle at all.
* §2–§3 `cyclic_word_pays`: an honest letter (`cl ∘ cyc = T ∘ cl`) whose orbit of a genuine seed is
  cyclic can never be blind — for every `α` and every `q` with `q α ≠ 0` some orbit cycle is read.
  `blind_orbit_not_cyclic` is the contrapositive: a blind orbit is not cyclic.
* §4 `blind_detector_unique`: a bank whose span has codimension one (every vector is `s + t • α`)
  faces exactly one blind detector up to scalar — the separating detector of W08/W02 is forced.
* §5 `witness_*`: the arithmetic of DOT's example `X = P¹ × P¹`, `α = H − V` (graph bank blind,
  fibres read): a q-blind cycle is a legal seed (`e₀ z ≠ 0`) and its orbit is read.
-/
import Mathlib

namespace GLMS37W32

variable {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]

/-! ## §1 A detector vanishing on a submodule reads nothing of it -/

/-- **Blindness law (submodule form).**  If `q` vanishes on `S` (`S.map q = ⊥`), then `q x = 0`
for every `x ∈ S`. -/
theorem detector_blind_on_submodule (S : Submodule ℚ F) (q : F →ₗ[ℚ] ℚ)
    (hS : S.map q = ⊥) {x : F} (hx : x ∈ S) : q x = 0 := by
  have h : q x ∈ S.map q := Submodule.mem_map_of_mem hx
  simp only [hS, Submodule.mem_bot] at h
  exact h

/-- **Blindness law (supplied cycles).**  If every supplied cycle has class in `S` and `q` vanishes
on `S`, then no supplied cycle is read by `q`. -/
theorem supplied_cycles_blind (cl : C →ₗ[ℚ] F) (S : Submodule ℚ F) (q : F →ₗ[ℚ] ℚ)
    (hS : S.map q = ⊥) (hsup : ∀ c : C, cl c ∈ S) (c : C) : q (cl c) = 0 :=
  detector_blind_on_submodule S q hS (hsup c)

theorem no_read_when_supplied_in_S (cl : C →ₗ[ℚ] F) (S : Submodule ℚ F) (q : F →ₗ[ℚ] ℚ)
    (hS : S.map q = ⊥) (hsup : ∀ c : C, cl c ∈ S) : ¬ ∃ c : C, q (cl c) ≠ 0 := by
  rintro ⟨c, hc⟩
  exact hc (supplied_cycles_blind cl S q hS hsup c)

/-- **The degenerate record (BRIEF F4).**  With zero cycle-class map every detector is blind on
every cycle, whatever `α` it sees. -/
theorem zero_class_universally_blind (cl : C →ₗ[ℚ] F) (hcl : cl = 0) (q : F →ₗ[ℚ] ℚ) (c : C) :
    q (cl c) = 0 := by
  simp [hcl]

theorem no_read_at_zero_record (cl : C →ₗ[ℚ] F) (hcl : cl = 0) (q : F →ₗ[ℚ] ℚ) (α : F)
    (hα : q α ≠ 0) : ¬ ∃ c : C, q (cl c) ≠ 0 := by
  rintro ⟨c, hc⟩
  exact hc (zero_class_universally_blind cl hcl q c)

/-- **The blind detector of a bank (W02/W08 shape).**  A class outside `range cl` is seen by a
detector that is blind on every supplied cycle.  Proof shape of `GLMS37W08.fixed_bank_cannot_pay`. -/
theorem exists_blind_detector_of_notMem_range (cl : C →ₗ[ℚ] F) (α : F)
    (hα : α ∉ LinearMap.range cl) :
    ∃ q : F →ₗ[ℚ] ℚ, q α ≠ 0 ∧ ∀ c : C, q (cl c) = 0 := by
  obtain ⟨q, hqα, hq⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hα inferInstance
  exact ⟨q, hqα, fun c =>
    detector_blind_on_submodule _ q hq (LinearMap.mem_range.mpr ⟨c, rfl⟩)⟩

/-! ## §2 Iterates of a word and of its cycle operator -/

/-- The `n`-th iterate of the word `T` (on classes). -/
def iterT (T : F →ₗ[ℚ] F) : ℕ → (F →ₗ[ℚ] F)
  | 0 => LinearMap.id
  | n + 1 => T ∘ₗ iterT T n

/-- The `n`-th iterate of the cycle operator `cyc` (on cycles). -/
def iterC (cyc : C →ₗ[ℚ] C) : ℕ → (C →ₗ[ℚ] C)
  | 0 => LinearMap.id
  | n + 1 => cyc ∘ₗ iterC cyc n

/-- An honest letter commutes with the class map at every iterate (naturality, iterated). -/
theorem iter_comm (cl : C →ₗ[ℚ] F) (T : F →ₗ[ℚ] F) (cyc : C →ₗ[ℚ] C)
    (h : ∀ x : C, cl (cyc x) = T (cl x)) (n : ℕ) (x : C) :
    cl (iterC cyc n x) = iterT T n (cl x) := by
  induction n with
  | zero => simp only [iterC, iterT, LinearMap.id_apply]
  | succ k ih => simp only [iterC, iterT, LinearMap.comp_apply, h, ih]

/-! ## §3 A cyclic word is never blind -/

/-- **Cyclicity kills blindness.**  If the orbit of `z` spans `F`, a detector vanishing on the
whole orbit vanishes identically. -/
theorem cyclic_orbit_never_blind (T : F →ₗ[ℚ] F) (z : F)
    (hcyc : Submodule.span ℚ (Set.range fun n => iterT T n z) = ⊤)
    (q : F →ₗ[ℚ] ℚ) (hq : ∀ n, q (iterT T n z) = 0) : ∀ x, q x = 0 := by
  have hle : Submodule.span ℚ (Set.range fun n => iterT T n z) ≤ LinearMap.ker q :=
    Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact LinearMap.mem_ker.mpr (hq n))
  intro x
  have hx : x ∈ Submodule.span ℚ (Set.range fun n => iterT T n z) := by
    rw [hcyc]; exact Submodule.mem_top
  exact LinearMap.mem_ker.mp (hle hx)

/-- Contrapositive: a detector seeing `α` reads some orbit term of a cyclic orbit. -/
theorem cyclic_orbit_is_read (T : F →ₗ[ℚ] F) (z : F)
    (hcyc : Submodule.span ℚ (Set.range fun n => iterT T n z) = ⊤)
    (q : F →ₗ[ℚ] ℚ) (α : F) (hα : q α ≠ 0) : ∃ n, q (iterT T n z) ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hα (cyclic_orbit_never_blind T z hcyc q h α)

/-- **MAIN (`cyclic_word_pays`).**  Let `cyc` be the cycle operator of an honest letter with class
operator `T` (`cl (cyc x) = T (cl x)`), let `Z` be a genuine seed whose orbit spans `F`.  Then for
every Hodge class `α` and every detector `q` with `q α ≠ 0`, some orbit cycle `iterC cyc n Z` is a
genuine cycle read by `q`.  A construction that outputs a cyclic honest word therefore never outputs
a blind orbit: blindness of the whole orbit is exactly failure of cyclicity (`blind_orbit_not_cyclic`). -/
theorem cyclic_word_pays (cl : C →ₗ[ℚ] F) (T : F →ₗ[ℚ] F) (cyc : C →ₗ[ℚ] C)
    (h : ∀ x : C, cl (cyc x) = T (cl x)) (Z : C)
    (hcyc : Submodule.span ℚ (Set.range fun n => iterT T n (cl Z)) = ⊤)
    (q : F →ₗ[ℚ] ℚ) (α : F) (hα : q α ≠ 0) :
    ∃ n : ℕ, q (cl (iterC cyc n Z)) ≠ 0 := by
  obtain ⟨n, hn⟩ := cyclic_orbit_is_read T (cl Z) hcyc q α hα
  exact ⟨n, by rwa [iter_comm cl T cyc h n Z]⟩

/-- The contrapositive of `cyclic_word_pays`: if every orbit cycle of an honest word is blind to a
detector that sees `α`, the orbit does not span (the word is not cyclic from that seed). -/
theorem blind_orbit_not_cyclic (cl : C →ₗ[ℚ] F) (T : F →ₗ[ℚ] F) (cyc : C →ₗ[ℚ] C)
    (h : ∀ x : C, cl (cyc x) = T (cl x)) (Z : C) (q : F →ₗ[ℚ] ℚ) (α : F) (hα : q α ≠ 0)
    (hblind : ∀ n : ℕ, q (cl (iterC cyc n Z)) = 0) :
    Submodule.span ℚ (Set.range fun n => iterT T n (cl Z)) ≠ ⊤ := by
  intro hcyc
  obtain ⟨n, hn⟩ := cyclic_word_pays cl T cyc h Z hcyc q α hα
  exact hn (hblind n)

/-! ## §4 A codimension-one bank faces a single blind detector -/

/-- **Forced detector.**  If every vector of `F` is `s + t • α` with `s ∈ S`, then all detectors
vanishing on `S` agree up to a scalar: a construction answering through a bank with span `S`
cannot trade DOT's blind detector for a different one. -/
theorem blind_detector_unique (S : Submodule ℚ F) (α : F)
    (hline : ∀ v : F, ∃ s ∈ S, ∃ t : ℚ, v = s + t • α)
    (q q' : F →ₗ[ℚ] ℚ) (hq : S.map q = ⊥) (hqα : q α ≠ 0) (hq' : S.map q' = ⊥) :
    ∃ r : ℚ, q' = r • q := by
  refine' ⟨q' α / q α, ?_⟩
  ext v
  obtain ⟨s, hs, t, rfl⟩ := hline v
  have hqs : q s = 0 := detector_blind_on_submodule S q hq hs
  have hq's : q' s = 0 := detector_blind_on_submodule S q' hq' hs
  simp only [LinearMap.smul_apply, map_add, map_smul, smul_eq_mul, hqs, hq's, zero_add]
  field_simp [hqα] <;> ring

/-! ## §5 DOT's example `P¹ × P¹`: a blind seed is a legal seed -/

/-- The rank-one shift letter `v ↦ (fst v) • (0, 1)` of W35 on the two-dimensional fibre
(`α₀ = (1,0)`, `α₁ = (0,1)`); on `P¹ × P¹` it is the honest correspondence `V × V ⊂ X × X`. -/
def witnessShift : (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ := (LinearMap.fst ℚ ℚ ℚ).smulRight (0, 1)

/-- The seed `(1,1) = H + V`: the class of any `(1,1)`-curve (a Möbius graph) on `P¹ × P¹`. -/
def witnessSeed : ℚ × ℚ := (1, 1)

/-- DOT's detector `v ↦ v₂ - v₁` (pairing with `α = H − V` up to sign): reads `(1,0)` as `-1`,
`(0,1)` as `1`, and every `(1,1)`-curve as `0`. -/
def witnessQ : (ℚ × ℚ) →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ - LinearMap.fst ℚ ℚ ℚ

/-- The seed condition `e₀ z ≠ 0` of W35 holds for the blind seed. -/
theorem witness_seed_condition : (LinearMap.fst ℚ ℚ ℚ) witnessSeed ≠ 0 := by
  simp [witnessSeed]

/-- The seed is blind: `q (cl Z) = 0`. -/
theorem witness_seed_blind : witnessQ witnessSeed = 0 := by
  simp [witnessQ, witnessSeed]

/-- The next orbit cycle is read. -/
theorem witness_orbit_read : witnessQ (witnessShift witnessSeed) ≠ 0 := by
  simp [witnessQ, witnessSeed, witnessShift]

/-- The word `W = 1 + S` is cyclic from the blind seed. -/
theorem witness_cyclic :
    Submodule.span ℚ (Set.range fun n => iterT witnessShift n witnessSeed) = ⊤ := by
  have h0 : iterT witnessShift 0 witnessSeed ∈
      Set.range fun n => iterT witnessShift n witnessSeed := Set.mem_range_self 0
  have h1 : iterT witnessShift 1 witnessSeed ∈
      Set.range fun n => iterT witnessShift n witnessSeed := Set.mem_range_self 1
  have hz : witnessSeed ∈ Submodule.span ℚ (Set.range fun n => iterT witnessShift n witnessSeed) := by
    simpa [iterT, witnessSeed] using Submodule.subset_span h0
  have hv : (0, 1) ∈ Submodule.span ℚ (Set.range fun n => iterT witnessShift n witnessSeed) := by
    simpa [iterT, witnessShift, witnessSeed] using Submodule.subset_span h1
  rw [Submodule.eq_top_iff']
  intro x
  obtain ⟨a, b⟩ := x
  have hab : ((a, b) : ℚ × ℚ) = a • witnessSeed + (b - a) • (0, 1) := by
    have h₁ : ((a, b) : ℚ × ℚ).1 = (a • witnessSeed + (b - a) • ((0, 1) : ℚ × ℚ)).1 := by
      show a = a * (1 : ℚ) + (b - a) * 0
      ring
    have h₂ : ((a, b) : ℚ × ℚ).2 = (a • witnessSeed + (b - a) • ((0, 1) : ℚ × ℚ)).2 := by
      show b = a * (1 : ℚ) + (b - a) * 1
      ring
    exact Prod.ext h₁ h₂
  rw [hab]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hz) (Submodule.smul_mem _ _ hv)

/-- Summary: a `q`-blind genuine cycle satisfies the seed condition of the shift-supply lemma and
generates a cyclic, hence read, orbit. -/
theorem blind_seed_is_legal_seed :
    ∃ (T : (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ) (z : ℚ × ℚ) (q : (ℚ × ℚ) →ₗ[ℚ] ℚ) (e : (ℚ × ℚ) →ₗ[ℚ] ℚ),
      e z ≠ 0 ∧ q z = 0 ∧ q (T z) ≠ 0 ∧
      Submodule.span ℚ (Set.range fun n => iterT T n z) = ⊤ :=
  ⟨witnessShift, witnessSeed, witnessQ, LinearMap.fst ℚ ℚ ℚ, witness_seed_condition, witness_seed_blind,
    witness_orbit_read, witness_cyclic⟩

#print axioms detector_blind_on_submodule
#print axioms supplied_cycles_blind
#print axioms no_read_when_supplied_in_S
#print axioms zero_class_universally_blind
#print axioms no_read_at_zero_record
#print axioms exists_blind_detector_of_notMem_range
#print axioms iter_comm
#print axioms cyclic_orbit_never_blind
#print axioms cyclic_orbit_is_read
#print axioms cyclic_word_pays
#print axioms blind_orbit_not_cyclic
#print axioms blind_detector_unique
#print axioms witness_seed_condition
#print axioms witness_seed_blind
#print axioms witness_orbit_read
#print axioms witness_cyclic
#print axioms blind_seed_is_legal_seed
