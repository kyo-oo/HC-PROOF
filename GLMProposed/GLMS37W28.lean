/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W28)

# Signed-transfer law on SNC multi-component carriers (task D.28)

Abstract content of DOT `research/proof-assembly/gst-auto-runs/2027-01-01-1023-ist.md`, §4
"Multi-component actual SNC smoothing source transfer":

  :79 "Explicit q law orient tree toward root, A_e union on child side, its class unit
       contact at e and zero other edges. For actual B with contact c_e, q(B)=Σ_e c_e(B)q(A_e).
       [...] if all blind, all signed W blind regardless coefficients."
  :81 "R² stalk restricts to double-seam contacts c_ij=v_i−v_j, jointly injective, triangle
       cocycle relations at actual triple g-zero. [...] H¹=0 ⇒ coboundaries of component
       potentials. [...] Therefore ANY independently detector-visible signed p-cycle in such W
       forces one genuine A_i q≠0."

Formalised here over ℚ-vector spaces only (no geometry): a cycle space `C`, a class map
`cl : C →ₗ[ℚ] F`, a detector `q : F →ₗ[ℚ] ℚ`, components `A : Fin n → C`, a signed cycle
`B` with contact expansion `cl B = ∑ i, c i • cl (A i)`.

  (a) `signed_reading`                         : `q (cl B) = ∑ i, c i * q (cl (A i))`;
  (b) `read_signed_forces_read_component`      : `q (cl B) ≠ 0 → ∃ i, q (cl (A i)) ≠ 0`
      `blind_components_blind_cycle`           : contrapositive ("if all blind, all blind");
      `read_expansion_forces_read_component`   : the same, packaged with `∃ c`;
  (c) `contact_signs_irrelevant_for_visibility`: `|c i| ≠ 0 ↔ c i ≠ 0`, so WHICH contacted
      components are read is sign-free; `cancellation_witness`, `cancellation_witness_inhabited`:
      the TOTAL reading is not sign-free (`c = ![1, -1]`, both read, `q (cl B) = 0`);
  (d) `contact_cocycle_identity`, `telescopes_to_zero`, `closed_path_contacts_sum_zero`,
      `path_contacts_telescope` : the coboundary identities behind `c_ij = v_i − v_j`.

NOT here: the components `A_i` are the SNC cut of a SUPPLIED ample carrier, and the signed
cycle `B` visible in `W` is SUPPLIED input. Nothing below produces either.
-/

import Mathlib

namespace GLMS37W28

open scoped BigOperators

variable {C F : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup F] [Module ℚ F]
variable {n : ℕ}

/-- `B` has a signed contact expansion on the components `A i`. -/
def SignedContactExpansion (cl : C →ₗ[ℚ] F) (A : Fin n → C) (B : C) : Prop :=
  ∃ c : Fin n → ℚ, cl B = ∑ i, c i • cl (A i)

/-- (a) **Signed reading law.** A detector reads a signed cycle contact by contact. -/
theorem signed_reading (cl : C →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (A : Fin n → C) (c : Fin n → ℚ)
    (B : C) (h : cl B = ∑ i, c i • cl (A i)) :
    q (cl B) = ∑ i, c i * q (cl (A i)) := by
  rw [h, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- (b) **Sign-free transfer.** A nonzero signed reading of `B` forces a read component. -/
theorem read_signed_forces_read_component (cl : C →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (A : Fin n → C)
    (c : Fin n → ℚ) (B : C) (h : cl B = ∑ i, c i • cl (A i)) (hB : q (cl B) ≠ 0) :
    ∃ i, q (cl (A i)) ≠ 0 := by
  by_contra hzero
  push_neg at hzero
  apply hB
  rw [signed_reading cl q A c B h]
  refine Finset.sum_eq_zero ?_
  intro i _
  rw [hzero i, mul_zero]

/-- (b) Contrapositive: if every component is `q`-blind, so is every signed cycle on them,
whatever the contacts ("if all blind, all signed W blind regardless coefficients"). -/
theorem blind_components_blind_cycle (cl : C →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (A : Fin n → C)
    (c : Fin n → ℚ) (B : C) (h : cl B = ∑ i, c i • cl (A i))
    (hblind : ∀ i, q (cl (A i)) = 0) : q (cl B) = 0 := by
  rw [signed_reading cl q A c B h]
  exact Finset.sum_eq_zero fun i _ => by rw [hblind i, mul_zero]

/-- (b) The same transfer in packaged form. -/
theorem read_expansion_forces_read_component (cl : C →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (A : Fin n → C)
    (B : C) (h : SignedContactExpansion cl A B) (hB : q (cl B) ≠ 0) :
    ∃ i, q (cl (A i)) ≠ 0 := by
  obtain ⟨c, hc⟩ := h
  exact read_signed_forces_read_component cl q A c B hc hB

/-- (c) **Signs are irrelevant for visibility.** A component has nonzero contact after
forgetting the signs iff it has nonzero contact: `|c i| ≠ 0 ↔ c i ≠ 0`. -/
theorem contact_signs_irrelevant_for_visibility (c : Fin n → ℚ) (P : Fin n → Prop) :
    (∃ i, c i ≠ 0 ∧ P i) ↔ (∃ i, |c i| ≠ 0 ∧ P i) := by
  constructor
  · rintro ⟨i, hi, hP⟩
    exact ⟨i, fun hz => hi (abs_eq_zero.mp hz), hP⟩
  · rintro ⟨i, hi, hP⟩
    exact ⟨i, fun hz => hi (abs_eq_zero.mpr hz), hP⟩

/-- (c) Specialised to the reading: which contacted components are read is sign-free. -/
theorem contact_signs_irrelevant_for_reading (cl : C →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ)
    (A : Fin n → C) (c : Fin n → ℚ) :
    (∃ i, c i ≠ 0 ∧ q (cl (A i)) ≠ 0) ↔ (∃ i, |c i| ≠ 0 ∧ q (cl (A i)) ≠ 0) :=
  contact_signs_irrelevant_for_visibility c fun i => q (cl (A i)) ≠ 0

/-- (c) **Cancellation.** The TOTAL reading does depend on the signs: contacts `![1, -1]`
with both components read equally make `B` blind although both components are read. -/
theorem cancellation_witness (cl : C →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (A : Fin 2 → C) (B : C)
    (h0 : q (cl (A 0)) = 1) (h1 : q (cl (A 1)) = 1)
    (h : cl B = ∑ i, (![1, -1] : Fin 2 → ℚ) i • cl (A i)) :
    q (cl B) = 0 := by
  rw [signed_reading cl q A ![1, -1] B h, Fin.sum_univ_two]
  have e0 : (![1, -1] : Fin 2 → ℚ) 0 = 1 := by simp
  have e1 : (![1, -1] : Fin 2 → ℚ) 1 = -1 := by simp
  rw [e0, e1, h0, h1]
  ring

/-- (c) The witness is inhabited: `cl = id`, `q =` sum of the two coordinates,
components = the two coordinate vectors. -/
theorem cancellation_witness_inhabited :
    ∃ (cl : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) (q : (Fin 2 → ℚ) →ₗ[ℚ] ℚ)
      (A : Fin 2 → (Fin 2 → ℚ)) (B : Fin 2 → ℚ),
      q (cl (A 0)) = 1 ∧ q (cl (A 1)) = 1 ∧ q (cl B) = 0 ∧
        cl B = ∑ i, (![1, -1] : Fin 2 → ℚ) i • cl (A i) := by
  refine ⟨LinearMap.id, (LinearMap.proj 0 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) + LinearMap.proj 1,
    fun i => Pi.single i 1, ![1, -1], ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · rw [Fin.sum_univ_two]
    funext j
    fin_cases j <;> simp

/-- (d) **Contact cocycle identity.** Contacts of component potentials `c i j = pot i − pot j`
obey the triangle relation used at triple points. -/
theorem contact_cocycle_identity {ι : Type*} (pot : ι → ℚ) (i j k : ι) :
    pot i - pot j + (pot j - pot k) = pot i - pot k := by ring

/-- (d) **Telescoping.** Coboundary contacts along `0 → 1 → ⋯ → m` sum to `pot 0 − pot m`. -/
theorem telescopes_to_zero (pot : ℕ → ℚ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (pot k - pot (k + 1)) = pot 0 - pot m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- (d) Hence on a closed path the contacts sum to zero. -/
theorem closed_path_contacts_sum_zero (pot : ℕ → ℚ) (m : ℕ) (h : pot m = pot 0) :
    ∑ k ∈ Finset.range m, (pot k - pot (k + 1)) = 0 := by
  rw [telescopes_to_zero pot m, h, sub_self]

/-- (d) Abstract rooted-tree form: along any root-ward edge path the contacts telescope to
the root-potential difference, independently of the path chosen. -/
theorem path_contacts_telescope {ι : Type*} (pot : ι → ℚ) (m : ℕ) (v : ℕ → ι) :
    ∑ k ∈ Finset.range m, (pot (v k) - pot (v (k + 1))) = pot (v 0) - pot (v m) :=
  telescopes_to_zero (fun k => pot (v k)) m

#print axioms signed_reading
#print axioms read_signed_forces_read_component
#print axioms blind_components_blind_cycle
#print axioms read_expansion_forces_read_component
#print axioms contact_signs_irrelevant_for_visibility
#print axioms contact_signs_irrelevant_for_reading
#print axioms cancellation_witness
#print axioms cancellation_witness_inhabited
#print axioms contact_cocycle_identity
#print axioms telescopes_to_zero
#print axioms closed_path_contacts_sum_zero
#print axioms path_contacts_telescope

end GLMS37W28
