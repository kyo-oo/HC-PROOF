import Mathlib
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricAnalytification

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# WAVE3-G2 — THE PATH-JOINEDNESS OF THE HONEST QUADRIC SPACE (DISCHARGED)

THE TARGET (the G2 gate `QuadricSpacePathJoined m` of
`quadric_world_hodge_closure_of_gates`, `GSTQuadricFinalAssembly.lean:84-89`):
at every `m ≥ 1`, ANY two points of the honest cone-quotient space
`QuadricSpace m` are connected by a path — the hmono₀ input of the scaffold's
`mono₀_of_gates` (the `hpath` binder).

THE ROUTE (the head/tail decomposition — the strike-138 route map, executed):

* **THE POLARIZED IDENTITY**: for `u` head-supported and `w` tail-supported,
  `aeval (t • u + w) (quadricForm m) = t * quadPair m u w`.  Pure heads and
  pure tails are ALWAYS isotropic; a mixed vector's isotropy IS the pairing
  vanishing (`quadPairing_of_isotropic`).
* **THE TAIL-ORTHOGONAL VECTOR** (`quadTailOrthogonal`): for EVERY head
  function `u` there is a nonzero tail-supported `v` with
  `quadPair m u v = 0` — `eLast` when the zeroth head coordinate vanishes,
  the two-term cancellation vector `u(h₁)·e_{last} - u(h₀)·e_{2m}` otherwise.
* **THE HUB**: `[e_{2m+1}]` (the last indicator, pure tail).  Every cone
  point reaches the hub:
  - pure tail `w`: the zero-tail-coordinate segment (or the full-support
    bridge to one), then the connector;
  - mixed `u + w`: the isotropy segment `[u + w] → [w]` (the pairing
    vanishes), then the tail land;
  - pure head `u`: the orthogonal chain `[u] → [u + v] → [v]` (the polarized
    identity at each segment), then the tail land.
* **THE GLUE**: `[x] → hub → [y]` by `Path.trans`/`Path.symm`.

Everything between the cone and the quotient is CONTINUOUS by construction:
the segment families are per-coordinate affine in `t`, and the quotient map
is continuous through the coinduced topology.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld
open GSTQuadricAnalytification
open MvPolynomial
open unitInterval

namespace GSTQuadricPathJoined

/-! ## §0 The head/partner index API -/

/-- **THE HEAD INDEX** — the `i`-th head coordinate (`0 ≤ i ≤ m`). -/
def quadHead (m : ℕ) (i : Fin (m + 1)) : Fin (2 * m + 2) :=
  (i : Fin (m + 1)).castLE (by omega)

/-- **THE PARTNER INDEX** — the partner `2m+1-i` of the `i`-th head
coordinate (a tail coordinate: `m < 2m+1-i ≤ 2m+1`). -/
def quadPartner (m : ℕ) (i : Fin (m + 1)) : Fin (2 * m + 2) :=
  Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)

theorem quadHead_val (m : ℕ) (i : Fin (m + 1)) : (quadHead m i : ℕ) = (i : ℕ) := rfl

theorem quadPartner_val (m : ℕ) (i : Fin (m + 1)) :
    (quadPartner m i : ℕ) = 2 * m + 1 - (i : ℕ) := rfl

theorem quadHead_le (m : ℕ) (i : Fin (m + 1)) : (quadHead m i : ℕ) ≤ m := by
  rw [quadHead_val]; have := i.isLt; omega

theorem quadPartner_gt (m : ℕ) (i : Fin (m + 1)) : m < (quadPartner m i : ℕ) := by
  rw [quadPartner_val]; have := i.isLt; omega

/-- **THE FORM SPELLING** — the split form as the head/partner sum (the
`quadricCone_eval_e_zero` spelling, mirrored). -/
theorem quadricForm_eq (m : ℕ) :
    quadricForm m =
      ∑ i : Fin (m + 1),
        (X (quadHead m i) : quadRing m) * X (quadPartner m i) := rfl

/-! ## §1 The support predicates -/

/-- **HEAD-SUPPORTED** — the function lives on the head coordinates only. -/
def QuadHeadSupported (m : ℕ) (u : Fin (2 * m + 2) → ℂ) : Prop :=
  ∀ j : Fin (2 * m + 2), m < (j : ℕ) → u j = 0

/-- **TAIL-SUPPORTED** — the function lives on the tail coordinates only. -/
def QuadTailSupported (m : ℕ) (w : Fin (2 * m + 2) → ℂ) : Prop :=
  ∀ j : Fin (2 * m + 2), (j : ℕ) ≤ m → w j = 0

/-! ## §2 The pairing and the polarized identity -/

/-- **THE CROSS-PAIRING** — the pairing of a head-supported `u` with a
tail-supported `w` (read through the head/partner indices). -/
def quadPair (m : ℕ) (u w : Fin (2 * m + 2) → ℂ) : ℂ :=
  ∑ i : Fin (m + 1), u (quadHead m i) * w (quadPartner m i)

/-- **THE SCALAR-PULLING LAW** — the pairing pulls scalars out of the second
factor. -/
theorem quadPair_smul (m : ℕ) (u w : Fin (2 * m + 2) → ℂ) (s : ℂ) :
    quadPair m u (s • w) = s * quadPair m u w := by
  unfold quadPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show u (quadHead m i) * (s * w (quadPartner m i))
    = s * (u (quadHead m i) * w (quadPartner m i))
  ring

/-- **THE PAIRING CONGRUENCE** — the pairing respects pointwise equality of
either factor. -/
theorem quadPair_congr (m : ℕ) {u u' w w' : Fin (2 * m + 2) → ℂ}
    (hu : ∀ j, u j = u' j) (hw : ∀ j, w j = w' j) :
    quadPair m u w = quadPair m u' w' := by
  unfold quadPair
  exact Finset.sum_congr rfl fun i _ => by rw [hu _, hw _]

/-- **THE POLARIZED IDENTITY** — for `u` head-supported and `w`
tail-supported, the form reads on `t • u + w` as `t` times the cross-pairing:
pure heads and pure tails are ALWAYS isotropic, and the mixed isotropy IS
the pairing. -/
theorem quadPolarized (m : ℕ) {u w : Fin (2 * m + 2) → ℂ}
    (hu : QuadHeadSupported m u) (hw : QuadTailSupported m w) (t : ℂ) :
    MvPolynomial.aeval (t • u + w) (quadricForm m)
      = t * quadPair m u w := by
  have hterm : ∀ i : Fin (m + 1),
      MvPolynomial.aeval (t • u + w) ((X (quadHead m i) : quadRing m) * X (quadPartner m i))
        = t * (u (quadHead m i) * w (quadPartner m i)) := by
    intro i
    rw [map_mul (MvPolynomial.aeval (t • u + w) : quadRing m →ₐ[ℂ] ℂ),
      MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    have h1 : (t • u + w) (quadHead m i) = t * u (quadHead m i) := by
      show t * u (quadHead m i) + w (quadHead m i) = t * u (quadHead m i)
      rw [hw _ (quadHead_le m i), add_zero]
    have h2 : (t • u + w) (quadPartner m i) = w (quadPartner m i) := by
      show t * u (quadPartner m i) + w (quadPartner m i) = w (quadPartner m i)
      rw [hu _ (quadPartner_gt m i), mul_zero, zero_add]
    rw [h1, h2]
    ring
  calc MvPolynomial.aeval (t • u + w) (quadricForm m)
      = ∑ i : Fin (m + 1), MvPolynomial.aeval (t • u + w)
          ((X (quadHead m i) : quadRing m) * X (quadPartner m i)) := by
        rw [quadricForm_eq m,
          map_sum (MvPolynomial.aeval (t • u + w) : quadRing m →ₐ[ℂ] ℂ)]
    _ = t * quadPair m u w := by
        show ∑ i : Fin (m + 1), MvPolynomial.aeval (t • u + w)
            ((X (quadHead m i) : quadRing m) * X (quadPartner m i))
          = t * ∑ i : Fin (m + 1), u (quadHead m i) * w (quadPartner m i)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => hterm i

/-- **PURE TAILS ARE ALWAYS ISOTROPIC** — the form vanishes on every
tail-supported function (the `t = 0`, `u = 0` instance of the polarized
identity). -/
theorem quadIsTail (m : ℕ) {w : Fin (2 * m + 2) → ℂ}
    (hw : QuadTailSupported m w) :
    MvPolynomial.aeval w (quadricForm m) = 0 := by
  have hkey := quadPolarized m
    (u := (0 : Fin (2 * m + 2) → ℂ)) (w := w) (t := (0 : ℂ))
    (fun j _ => rfl) hw
  have hw' : (0 : ℂ) • (0 : Fin (2 * m + 2) → ℂ) + w = w := by
    funext j; simp
  rw [hw', zero_mul] at hkey
  exact hkey

/-- **THE MIXED ISOTROPY IS THE PAIRING** — for `u` head-supported and `w`
tail-supported with `u + w` isotropic, the cross-pairing vanishes. -/
theorem quadPairing_of_isotropic (m : ℕ) {u w : Fin (2 * m + 2) → ℂ}
    (hu : QuadHeadSupported m u) (hw : QuadTailSupported m w)
    (hiso : MvPolynomial.aeval (u + w) (quadricForm m) = 0) :
    quadPair m u w = 0 := by
  have hkey := quadPolarized m hu hw (1 : ℂ)
  have huw : (1 : ℂ) • u + w = u + w := by funext j; simp
  rw [huw, one_mul, hiso] at hkey
  exact hkey.symm

/-! ## §3 The indicator vectors -/

/-- **THE INDICATOR VECTOR** — the basis indicator at a coordinate. -/
def eAt (m : ℕ) (j₀ : Fin (2 * m + 2)) : Fin (2 * m + 2) → ℂ :=
  fun j => if j = j₀ then (1 : ℂ) else 0

theorem eAt_self (m : ℕ) (j₀ : Fin (2 * m + 2)) : eAt m j₀ j₀ = 1 := if_pos rfl

theorem eAt_ne (m : ℕ) {j₀ j : Fin (2 * m + 2)} (h : j ≠ j₀) : eAt m j₀ j = 0 := if_neg h

theorem eAt_ne_zero (m : ℕ) (j₀ : Fin (2 * m + 2)) : eAt m j₀ ≠ 0 := by
  intro hzero
  have hread : eAt m j₀ j₀ = (0 : ℂ) := by rw [hzero]; rfl
  rw [eAt_self] at hread
  exact zero_ne_one hread.symm

/-- **THE TAIL-SUPPORT RECEIPT** — the indicator at a tail coordinate is
pure tail. -/
theorem eAt_tail (m : ℕ) {j₀ : Fin (2 * m + 2)} (hj₀ : m < (j₀ : ℕ)) :
    QuadTailSupported m (eAt m j₀) := by
  intro j hj
  exact eAt_ne m (fun h => by
    have hv := congrArg Fin.val h
    omega)

/-- **THE LAST COORDINATE** — `2m+1`. -/
def lastC (m : ℕ) : Fin (2 * m + 2) := Fin.mk (2 * m + 1) (by omega)

/-- **THE BRIDGE COORDINATE** — the fixed tail coordinate `2m`. -/
def bridgeC (m : ℕ) : Fin (2 * m + 2) := Fin.mk (2 * m) (by omega)

theorem lastC_val (m : ℕ) : (lastC m : ℕ) = 2 * m + 1 := rfl

theorem bridgeC_val (m : ℕ) : (bridgeC m : ℕ) = 2 * m := rfl

theorem bridgeC_ne_lastC (m : ℕ) : bridgeC m ≠ lastC m := by
  intro h
  have hv := congrArg Fin.val h
  rw [bridgeC_val, lastC_val] at hv
  omega

/-- **THE LAST INDICATOR** — the basis indicator at the last coordinate
`2m+1` (pure tail: the hub of the whole route). -/
def eLast (m : ℕ) : Fin (2 * m + 2) → ℂ := eAt m (lastC m)

theorem eLast_last (m : ℕ) : eLast m (lastC m) = 1 := if_pos rfl

theorem eLast_ne (m : ℕ) {j : Fin (2 * m + 2)} (h : j ≠ lastC m) : eLast m j = 0 := eAt_ne m h

theorem eLast_tail (m : ℕ) : QuadTailSupported m (eLast m) := eAt_tail m (by rw [lastC_val]; omega)

theorem eLast_ne_zero (m : ℕ) : eLast m ≠ 0 := by
  intro hzero
  have hread : eLast m (lastC m) = (0 : ℂ) := by rw [hzero]; rfl
  rw [eLast_last] at hread
  exact zero_ne_one hread.symm

/-! ## §4 The tail-orthogonal vector -/

/-- **THE ZEROTH-HEAD PAIRING WITH THE LAST INDICATOR** — when the zeroth
head coordinate of `u` vanishes, `eLast` pairs to zero with `u`. -/
theorem quadELast_pair (m : ℕ) {u : Fin (2 * m + 2) → ℂ}
    (h0 : u (quadHead m (0 : Fin (m + 1))) = 0) :
    quadPair m u (eLast m) = 0 := by
  have hp0 : quadPartner m (0 : Fin (m + 1)) = lastC m := by
    refine Fin.ext ?_
    have hco : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
    rw [quadPartner_val, lastC_val, hco, Nat.sub_zero]
  unfold quadPair
  have h1 : ∑ i : Fin (m + 1), u (quadHead m i) * eLast m (quadPartner m i)
      = u (quadHead m (0 : Fin (m + 1))) * eLast m (quadPartner m (0 : Fin (m + 1))) :=
    Finset.sum_eq_single (0 : Fin (m + 1))
      (fun b _ hb => by
        have hb0 : (b : ℕ) ≠ 0 := fun hc => hb (Fin.ext hc)
        have hblt := b.isLt
        have hbp : quadPartner m b ≠ lastC m := by
          intro hq
          have hv := congrArg Fin.val hq
          rw [quadPartner_val, lastC_val] at hv
          omega
        rw [eLast_ne m hbp, mul_zero])
      (fun hnotin => absurd (Finset.mem_univ 0) hnotin)
  rw [h1, hp0, eLast_last, mul_one]
  exact h0

/-- **THE TWO-TERM CANCELLATION VECTOR** — for a head function `u` with a
nonzero zeroth head coordinate: the tail-supported vector reading
`u(h₁)` at the last coordinate and `-u(h₀)` at the bridge coordinate
`2m`.  Its pairing with `u` is the two-term cancellation
`u(h₀)·u(h₁) + u(h₁)·(-u(h₀)) = 0`. -/
def quadOrthVec (m : ℕ) [NeZero m] (u : Fin (2 * m + 2) → ℂ) :
    Fin (2 * m + 2) → ℂ :=
  fun j => if j = lastC m then u (quadHead m (Fin.mk 1 (by
      have hm : 0 < m := Nat.pos_of_neZero m; omega)))
    else if j = bridgeC m then -(u (quadHead m (0 : Fin (m + 1)))) else 0

theorem quadOrthVec_last (m : ℕ) [NeZero m] (u : Fin (2 * m + 2) → ℂ) :
    quadOrthVec m u (lastC m)
      = u (quadHead m (Fin.mk 1 (by have hm : 0 < m := Nat.pos_of_neZero m; omega))) := by
  show (if lastC m = lastC m then u (quadHead m (Fin.mk 1 (by
      have hm : 0 < m := Nat.pos_of_neZero m; omega)))
      else if lastC m = bridgeC m then -(u (quadHead m (0 : Fin (m + 1)))) else 0)
      = _
  rw [if_pos rfl]

theorem quadOrthVec_bridge (m : ℕ) [NeZero m] (u : Fin (2 * m + 2) → ℂ) :
    quadOrthVec m u (bridgeC m) = -(u (quadHead m (0 : Fin (m + 1)))) := by
  show (if bridgeC m = lastC m then u (quadHead m (Fin.mk 1 (by
      have hm : 0 < m := Nat.pos_of_neZero m; omega)))
      else if bridgeC m = bridgeC m then -(u (quadHead m (0 : Fin (m + 1)))) else 0)
      = _
  rw [if_neg (bridgeC_ne_lastC m), if_pos rfl]

theorem quadOrthVec_tail (m : ℕ) [NeZero m] (u : Fin (2 * m + 2) → ℂ) :
    QuadTailSupported m (quadOrthVec m u) := by
  have hm : 0 < m := Nat.pos_of_neZero m
  intro j hj
  show (if j = lastC m then u (quadHead m (Fin.mk 1 (by
      have hm : 0 < m := Nat.pos_of_neZero m; omega)))
      else if j = bridgeC m then -(u (quadHead m (0 : Fin (m + 1)))) else 0) = 0
  rw [if_neg (fun h => by
      have hv := congrArg Fin.val h
      rw [lastC_val] at hv
      omega),
    if_neg (fun h => by
      have hv := congrArg Fin.val h
      rw [bridgeC_val] at hv
      omega)]

theorem quadOrthVec_ne_zero (m : ℕ) [NeZero m] (u : Fin (2 * m + 2) → ℂ)
    (h0 : u (quadHead m (0 : Fin (m + 1))) ≠ 0) :
    quadOrthVec m u ≠ 0 := by
  intro hz
  have hread : quadOrthVec m u (bridgeC m) = (0 : ℂ) := by
    rw [show quadOrthVec m u = (0 : Fin (2 * m + 2) → ℂ) from hz]; rfl
  rw [quadOrthVec_bridge m u] at hread
  exact h0 (neg_eq_zero.mp hread)

theorem quadOrthVec_pair (m : ℕ) [NeZero m] (u : Fin (2 * m + 2) → ℂ) :
    quadPair m u (quadOrthVec m u) = 0 := by
  have hm : 0 < m := Nat.pos_of_neZero m
  have hp0 : quadPartner m (0 : Fin (m + 1)) = lastC m := by
    refine Fin.ext ?_
    have hco : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
    rw [quadPartner_val, lastC_val, hco, Nat.sub_zero]
  have hp1 : quadPartner m (Fin.mk 1 (by have hm : 0 < m := Nat.pos_of_neZero m; omega))
      = bridgeC m := by
    refine Fin.ext ?_
    have hco : ((Fin.mk 1 (by have hm : 0 < m := Nat.pos_of_neZero m; omega) :
        Fin (m + 1)) : ℕ) = 1 := rfl
    rw [quadPartner_val, bridgeC_val, hco]
    omega
  unfold quadPair
  have h2 : ∑ i : Fin (m + 1), u (quadHead m i) * quadOrthVec m u (quadPartner m i)
      = u (quadHead m (0 : Fin (m + 1))) * quadOrthVec m u (quadPartner m (0 : Fin (m + 1)))
        + u (quadHead m (Fin.mk 1 (by have hm : 0 < m := Nat.pos_of_neZero m; omega)))
          * quadOrthVec m u (quadPartner m (Fin.mk 1
              (by have hm : 0 < m := Nat.pos_of_neZero m; omega))) := by
    refine Finset.sum_eq_add_of_mem (0 : Fin (m + 1))
      (Fin.mk 1 (by have hm : 0 < m := Nat.pos_of_neZero m; omega))
      (Finset.mem_univ _) (Finset.mem_univ _) ?_ ?_
    · intro h
      have hv := congrArg Fin.val h
      simp at hv
    · intro b _ hb
      obtain ⟨hb0, hb1⟩ := hb
      have hb0v : (b : ℕ) ≠ 0 := fun hc => hb0 (Fin.ext hc)
      have hb1v : (b : ℕ) ≠ 1 := fun hc => hb1 (Fin.ext hc)
      have hblt := b.isLt
      have hpne1 : quadPartner m b ≠ lastC m := by
        intro hq
        have hv := congrArg Fin.val hq
        rw [quadPartner_val, lastC_val] at hv
        omega
      have hpne2 : quadPartner m b ≠ bridgeC m := by
        intro hq
        have hv := congrArg Fin.val hq
        rw [quadPartner_val, bridgeC_val] at hv
        omega
      show u (quadHead m b) * (if quadPartner m b = lastC m then u (quadHead m (Fin.mk 1
            (by have hm : 0 < m := Nat.pos_of_neZero m; omega)))
          else if quadPartner m b = bridgeC m then -(u (quadHead m (0 : Fin (m + 1)))) else 0)
          = 0
      rw [if_neg hpne1, if_neg hpne2, mul_zero]
  rw [h2, hp0, quadOrthVec_last m u, hp1, quadOrthVec_bridge m u]
  ring

/-- **THE TAIL-ORTHOGONAL VECTOR** — for EVERY head function `u` there is a
nonzero tail-supported `v` with vanishing cross-pairing: `eLast` when the
zeroth head coordinate vanishes, the two-term cancellation vector
otherwise. -/
theorem quadTailOrthogonal (m : ℕ) [NeZero m] (u : Fin (2 * m + 2) → ℂ) :
    ∃ v : Fin (2 * m + 2) → ℂ,
      QuadTailSupported m v ∧ v ≠ 0 ∧ quadPair m u v = 0 := by
  by_cases hu0v : u (quadHead m (0 : Fin (m + 1))) = 0
  · exact ⟨eLast m, eLast_tail m, eLast_ne_zero m, quadELast_pair m hu0v⟩
  · exact ⟨quadOrthVec m u, quadOrthVec_tail m u, quadOrthVec_ne_zero m u hu0v,
      quadOrthVec_pair m u⟩

/-! ## §5 The segment families -/

/-- **THE AMBIENT SEGMENT FAMILY** — the affine family from `A` to `B`
(per-coordinate affine in `t`). -/
def quadSeg (m : ℕ) (A B : Fin (2 * m + 2) → ℂ) : I → (Fin (2 * m + 2) → ℂ) :=
  fun t k => Complex.ofReal (1 - (t : ℝ)) * A k + Complex.ofReal (t : ℝ) * B k

theorem quadSeg_apply (m : ℕ) (A B : Fin (2 * m + 2) → ℂ) (t : I) (k : Fin (2 * m + 2)) :
    quadSeg m A B t k = Complex.ofReal (1 - (t : ℝ)) * A k
      + Complex.ofReal (t : ℝ) * B k := rfl

theorem quadSeg_zero (m : ℕ) (A B : Fin (2 * m + 2) → ℂ) : quadSeg m A B 0 = A := by
  funext k
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  show Complex.ofReal (1 - ((0 : I) : ℝ)) * A k + Complex.ofReal ((0 : I) : ℝ) * B k = A k
  rw [h0]
  simp

theorem quadSeg_one (m : ℕ) (A B : Fin (2 * m + 2) → ℂ) : quadSeg m A B 1 = B := by
  funext k
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  show Complex.ofReal (1 - ((1 : I) : ℝ)) * A k + Complex.ofReal ((1 : I) : ℝ) * B k = B k
  rw [h1]
  simp

theorem quadSeg_continuous (m : ℕ) (A B : Fin (2 * m + 2) → ℂ) :
    Continuous (quadSeg m A B) := by
  refine continuous_pi fun k => ?_
  have h1 : Continuous fun t : I => Complex.ofReal (1 - (t : ℝ)) := by
    first
    | exact Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)
    | fun_prop
  have h2 : Continuous fun t : I => Complex.ofReal (t : ℝ) := by
    first
    | exact Complex.continuous_ofReal.comp continuous_subtype_val
    | fun_prop
  exact (h1.mul continuous_const).add (h2.mul continuous_const)

/-- **THE SEGMENT FAMILY OF TWO TAIL FUNCTIONS IS TAIL-SUPPORTED** — hence
always isotropic (`quadIsTail`). -/
theorem quadSeg_tail_supported (m : ℕ) {A B : Fin (2 * m + 2) → ℂ}
    (hA : QuadTailSupported m A) (hB : QuadTailSupported m B) (t : I) :
    QuadTailSupported m (quadSeg m A B t) := by
  intro j hj
  show Complex.ofReal (1 - (t : ℝ)) * A j + Complex.ofReal (t : ℝ) * B j = 0
  rw [hA j hj, hB j hj, mul_zero, mul_zero, add_zero]

/-! ## §6 The cone paths and the quotient paths -/

/-- **THE CONE SEGMENT PATH** — from a per-point isotropic and never-zero
segment family between two cone points, the honest cone path (the endpoint
equations are the segment family's own). -/
noncomputable def quadConeSegPath (m : ℕ) {a b : quadricCone m}
    (hiso : ∀ t : I, MvPolynomial.aeval (quadSeg m a.val b.val t) (quadricForm m) = 0)
    (hne : ∀ t : I, quadSeg m a.val b.val t ≠ 0) : Path a b where
  toFun := fun t => ⟨quadSeg m a.val b.val t, hiso t, hne t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (quadSeg_continuous m a.val b.val)
      (fun t => ⟨hiso t, hne t⟩)
  source' := Subtype.ext (quadSeg_zero m a.val b.val)
  target' := Subtype.ext (quadSeg_one m a.val b.val)

/-- **THE QUOTIENT MAP IS CONTINUOUS** — the cone-quotient's topology is
coinduced along `Quotient.mk`, so the quotient map is continuous. -/
theorem quadMk_continuous (m : ℕ) :
    Continuous (Quotient.mk (quadricConeSetoid m) : quadricCone m → QuadricSpace m) :=
  continuous_quot_mk

/-- **THE QUOTIENT PATH** — the image of a cone path in the honest
cone-quotient space. -/
noncomputable def quadQuotPath (m : ℕ) {a b : quadricCone m} (p : Path a b) :
    Path (Quotient.mk (quadricConeSetoid m) a) (Quotient.mk (quadricConeSetoid m) b) :=
  p.map (quadMk_continuous m)

/-! ## §7 The hub and the tail land -/

/-- **THE HUB CONE POINT** — the last indicator (pure tail, nonzero). -/
def hubCone (m : ℕ) : quadricCone m :=
  ⟨eLast m, quadIsTail m (eLast_tail m), eLast_ne_zero m⟩

/-- **THE HUB POINT** — the last indicator's ℂ*-line. -/
def hubPt (m : ℕ) : QuadricSpace m :=
  Quotient.mk (quadricConeSetoid m) (hubCone m)

/-- **THE ZERO-COORDINATE TAIL LAND (CASE A)** — a nonzero tail-supported `w`
with a zero tail coordinate `j₀` reaches the hub: the `j₀`-indicator segment
(the `j₀`-coordinate reads `t` in the interior), then the connector. -/
noncomputable def tailLand_zero (m : ℕ) [NeZero m] {w : Fin (2 * m + 2) → ℂ}
    (hw : QuadTailSupported m w) (hwne : w ≠ 0)
    {j₀ : Fin (2 * m + 2)} (hj₀ : m < (j₀ : ℕ)) (hwj₀ : w j₀ = 0) :
    Path (Quotient.mk (quadricConeSetoid m) ⟨w, quadIsTail m hw, hwne⟩) (hubPt m) := by
  -- SEGMENT 1: w → eAt j₀
  have hiso₁ : ∀ t : I,
      MvPolynomial.aeval (quadSeg m w (eAt m j₀) t) (quadricForm m) = 0 :=
    fun t => quadIsTail m (quadSeg_tail_supported m hw (eAt_tail m hj₀) t)
  have hne₁ : ∀ t : I, quadSeg m w (eAt m j₀) t ≠ 0 := by
    intro t htzero
    rcases eq_or_ne t 0 with hteq0 | htne0
    · rw [hteq0, quadSeg_zero] at htzero
      exact hwne htzero
    · rcases eq_or_ne t 1 with hteq1 | htne1
      · rw [hteq1, quadSeg_one] at htzero
        exact eAt_ne_zero m j₀ htzero
      · have hread : quadSeg m w (eAt m j₀) t j₀ = Complex.ofReal (t : ℝ) := by
          show Complex.ofReal (1 - (t : ℝ)) * w j₀ + Complex.ofReal (t : ℝ) * eAt m j₀ j₀
            = Complex.ofReal (t : ℝ)
          rw [hwj₀, eAt_self, mul_zero, mul_one, zero_add]
        have hzero' : quadSeg m w (eAt m j₀) t j₀ = (0 : ℂ) := by
          rw [show quadSeg m w (eAt m j₀) t = (0 : Fin (2 * m + 2) → ℂ) from htzero]; rfl
        rw [hzero'] at hread
        have hcoe : (t : ℝ) = 0 := by
          have h1 := congrArg Complex.re hread
          rw [Complex.zero_re, Complex.ofReal_re] at h1
          exact h1.symm
        have hb := Set.mem_Icc.mp t.property
        have ht0 : (t : ℝ) ≠ 0 := by
          intro hc
          exact htne0 (Subtype.ext hc)
        exact ht0 hcoe
  have hpath₁ := quadQuotPath m (quadConeSegPath m
    (a := ⟨w, quadIsTail m hw, hwne⟩)
    (b := ⟨eAt m j₀, quadIsTail m (eAt_tail m hj₀), eAt_ne_zero m j₀⟩)
    hiso₁ hne₁)
  -- SEGMENT 2: the connector eAt j₀ → eLast
  have hiso₂ : ∀ t : I,
      MvPolynomial.aeval (quadSeg m (eAt m j₀) (eLast m) t) (quadricForm m) = 0 :=
    fun t => quadIsTail m (quadSeg_tail_supported m (eAt_tail m hj₀) (eLast_tail m) t)
  have hne₂ : ∀ t : I, quadSeg m (eAt m j₀) (eLast m) t ≠ 0 := by
    intro t htzero
    rcases eq_or_ne t 1 with hteq1 | htne1
    · rw [hteq1, quadSeg_one] at htzero
      exact eLast_ne_zero m htzero
    · by_cases hj : j₀ = lastC m
      · have hconst : quadSeg m (eAt m j₀) (eLast m) t = eLast m := by
          funext j
          rw [hj]
          show Complex.ofReal (1 - (t : ℝ)) * eLast m j + Complex.ofReal (t : ℝ) * eLast m j
            = eLast m j
          rw [← add_mul, ← Complex.ofReal_add]
          have hsum1 : (1 - (t : ℝ)) + (t : ℝ) = 1 := by ring
          rw [hsum1, Complex.ofReal_one, one_mul]
        rw [hconst] at htzero
        exact eLast_ne_zero m htzero
      · have hread : quadSeg m (eAt m j₀) (eLast m) t j₀ = Complex.ofReal (1 - (t : ℝ)) := by
          show Complex.ofReal (1 - (t : ℝ)) * eAt m j₀ j₀
              + Complex.ofReal (t : ℝ) * eLast m j₀
            = Complex.ofReal (1 - (t : ℝ))
          rw [eAt_self, eLast_ne m hj, mul_one, mul_zero, add_zero]
        have hzero' : quadSeg m (eAt m j₀) (eLast m) t j₀ = (0 : ℂ) := by
          rw [show quadSeg m (eAt m j₀) (eLast m) t
              = (0 : Fin (2 * m + 2) → ℂ) from htzero]; rfl
        rw [hzero'] at hread
        have hcoe : 1 - (t : ℝ) = 0 := by
          have h1 := congrArg Complex.re hread
          rw [Complex.zero_re, Complex.ofReal_re] at h1
          exact h1.symm
        have hb := Set.mem_Icc.mp t.property
        have ht1 : (t : ℝ) ≠ 1 := by
          intro hc
          exact htne1 (Subtype.ext hc)
        exact ht1 (sub_eq_zero.mp hcoe).symm
  have hpath₂ := quadQuotPath m (quadConeSegPath m
    (a := ⟨eAt m j₀, quadIsTail m (eAt_tail m hj₀), eAt_ne_zero m j₀⟩)
    (b := hubCone m)
    hiso₂ hne₂)
  exact hpath₁.trans hpath₂

/-- **THE TAIL LAND** — every nonzero tail-supported `w` reaches the hub. -/
noncomputable def tailLand (m : ℕ) [NeZero m] {w : Fin (2 * m + 2) → ℂ}
    (hw : QuadTailSupported m w) (hwne : w ≠ 0) :
    Path (Quotient.mk (quadricConeSetoid m) ⟨w, quadIsTail m hw, hwne⟩) (hubPt m) := by
  by_cases hzero : ∃ j : Fin (2 * m + 2), m < (j : ℕ) ∧ w j = 0
  · choose j₀ hj₀ hwj₀ using hzero
    exact tailLand_zero m hw hwne hj₀ hwj₀
  · -- CASE B: full support — bridge to a zero-coordinate tail at 2m
    have hfull : ∀ j : Fin (2 * m + 2), m < (j : ℕ) → w j ≠ 0 := by
      intro j hj
      by_contra hc
      exact hzero ⟨j, hj, hc⟩
    have hm : 0 < m := Nat.pos_of_neZero m
    let w' : Fin (2 * m + 2) → ℂ := fun j => w j - w (bridgeC m) * eAt m (bridgeC m) j
    have hw'def : w' = fun j => w j - w (bridgeC m) * eAt m (bridgeC m) j := rfl
    have hw'bridge : w' (bridgeC m) = 0 := by
      rw [hw'def]
      show w (bridgeC m) - w (bridgeC m) * eAt m (bridgeC m) (bridgeC m) = 0
      rw [eAt_self, mul_one, sub_self]
    have hw'tail : QuadTailSupported m w' := by
      intro j hj
      rw [hw'def]
      show w j - w (bridgeC m) * eAt m (bridgeC m) j = 0
      rw [hw j hj, eAt_ne m (fun h => by
        have hv := congrArg Fin.val h
        rw [bridgeC_val] at hv
        omega), mul_zero, sub_zero]
    have hw'last : w' (lastC m) = w (lastC m) := by
      rw [hw'def]
      show w (lastC m) - w (bridgeC m) * eAt m (bridgeC m) (lastC m) = w (lastC m)
      rw [eAt_ne m (fun h => by
        have hv := congrArg Fin.val h
        rw [bridgeC_val, lastC_val] at hv
        omega), mul_zero, sub_zero]
    have hw'ne : w' ≠ 0 := by
      intro hz
      have hread : w' (lastC m) = (0 : ℂ) := by
        rw [show w' = (0 : Fin (2 * m + 2) → ℂ) from hz]; rfl
      rw [hw'last] at hread
      exact hfull (lastC m) (by rw [lastC_val]; omega) hread
    have hbridgene : ∀ t : I, quadSeg m w w' t ≠ 0 := by
      intro t hz
      have hread : quadSeg m w w' t (lastC m) = w (lastC m) := by
        show Complex.ofReal (1 - (t : ℝ)) * w (lastC m)
            + Complex.ofReal (t : ℝ) * w' (lastC m)
          = w (lastC m)
        rw [hw'last, ← add_mul, ← Complex.ofReal_add]
        have hsum1 : (1 - (t : ℝ)) + (t : ℝ) = 1 := by ring
        rw [hsum1, Complex.ofReal_one, one_mul]
      have hzero' : quadSeg m w w' t (lastC m) = (0 : ℂ) := by
        rw [show quadSeg m w w' t = (0 : Fin (2 * m + 2) → ℂ) from hz]; rfl
      rw [hzero'] at hread
      exact hfull (lastC m) (by rw [lastC_val]; omega) hread.symm
    have hbridge := quadQuotPath m (quadConeSegPath m
      (a := ⟨w, quadIsTail m hw, hwne⟩)
      (b := ⟨w', quadIsTail m hw'tail, hw'ne⟩)
      (fun t => quadIsTail m (quadSeg_tail_supported m hw hw'tail t)) hbridgene)
    exact hbridge.trans (tailLand_zero m hw'tail hw'ne
      (by rw [bridgeC_val]; omega) hw'bridge)

/-! ## §8 The head/tail split and the cone-to-hub path -/

/-- **THE HEAD PART** — the coordinates `≤ m` of an ambient function. -/
def quadHeadPart (m : ℕ) (x : Fin (2 * m + 2) → ℂ) : Fin (2 * m + 2) → ℂ :=
  fun j => if (j : ℕ) ≤ m then x j else 0

/-- **THE TAIL PART** — the coordinates `> m` of an ambient function. -/
def quadTailPart (m : ℕ) (x : Fin (2 * m + 2) → ℂ) : Fin (2 * m + 2) → ℂ :=
  fun j => if m < (j : ℕ) then x j else 0

theorem quadHeadPart_supported (m : ℕ) (x : Fin (2 * m + 2) → ℂ) :
    QuadHeadSupported m (quadHeadPart m x) := by
  intro j hj
  show (if (j : ℕ) ≤ m then x j else 0) = 0
  rw [if_neg (by omega)]

theorem quadTailPart_supported (m : ℕ) (x : Fin (2 * m + 2) → ℂ) :
    QuadTailSupported m (quadTailPart m x) := by
  intro j hj
  show (if m < (j : ℕ) then x j else 0) = 0
  rw [if_neg (by omega)]

theorem quadHead_add_tail (m : ℕ) (x : Fin (2 * m + 2) → ℂ) :
    quadHeadPart m x + quadTailPart m x = x := by
  funext j
  by_cases hj : (j : ℕ) ≤ m
  · show (if (j : ℕ) ≤ m then x j else 0) + (if m < (j : ℕ) then x j else 0) = x j
    rw [if_pos hj, if_neg (by omega), add_zero]
  · show (if (j : ℕ) ≤ m then x j else 0) + (if m < (j : ℕ) then x j else 0) = x j
    rw [if_neg hj, if_pos (by omega), zero_add]

/-- **THE CONE-TO-HUB PATH** — every cone point reaches the hub: the
head/tail split decides the route (pure head: the orthogonal chain; mixed:
the isotropy segment; pure tail: the tail land). -/
noncomputable def coneToHub (m : ℕ) [NeZero m] (c : quadricCone m) :
    Path (Quotient.mk (quadricConeSetoid m) c) (hubPt m) := by
  have hu : QuadHeadSupported m (quadHeadPart m c.val) := quadHeadPart_supported m c.val
  have hw : QuadTailSupported m (quadTailPart m c.val) := quadTailPart_supported m c.val
  have hsum : quadHeadPart m c.val + quadTailPart m c.val = c.val :=
    quadHead_add_tail m c.val
  by_cases hw0 : quadTailPart m c.val = 0
  · -- PURE HEAD: the orthogonal chain [u] → [u + v] → [v] → hub
    have hu0 : quadHeadPart m c.val ≠ 0 := by
      intro hz
      have hc0 : c.val = (0 : Fin (2 * m + 2) → ℂ) := by
        rw [← hsum, hz, hw0, add_zero]
      exact c.property.2 hc0
    choose v hv hvne hvpair using
      quadTailOrthogonal m (quadHeadPart m c.val)
    have habof : ∀ t : I,
        Complex.ofReal (1 - (t : ℝ)) + Complex.ofReal (t : ℝ) = 1 := by
      intro t
      rw [← Complex.ofReal_add]
      have hsum1 : (1 - (t : ℝ)) + (t : ℝ) = 1 := by ring
      rw [hsum1, Complex.ofReal_one]
    have htpj : ∀ j : Fin (2 * m + 2), quadTailPart m c.val j = 0 := by
      intro j
      have : quadTailPart m c.val j = (0 : Fin (2 * m + 2) → ℂ) j := by rw [hw0]
      simpa using this
    have hchead : QuadHeadSupported m c.val := by
      intro j hj
      have h3 : c.val j = quadHeadPart m c.val j + quadTailPart m c.val j :=
        (congrFun hsum j).symm
      rw [htpj j, add_zero] at h3
      rw [h3]
      exact hu j hj
    have hptw : ∀ j : Fin (2 * m + 2), c.val j = quadHeadPart m c.val j := by
      intro j
      have h3 : c.val j = quadHeadPart m c.val j + quadTailPart m c.val j :=
        (congrFun hsum j).symm
      rw [htpj j, add_zero] at h3
      exact h3
    have hcp : quadPair m c.val v = quadPair m (quadHeadPart m c.val) v :=
      quadPair_congr m hptw (fun _ => rfl)
    have hcvpair : quadPair m c.val v = 0 := by rw [hcp]; exact hvpair
    -- the head witness (a nonzero head coordinate of the cone point)
    choose j hj using Function.ne_iff.mp hu0
    simp only [Pi.zero_apply] at hj
    have hjhead : (j : ℕ) ≤ m := by
      by_contra hcon
      exact hj (hu j (by omega))
    have hcvj : c.val j ≠ 0 := by
      have h3 : c.val j = quadHeadPart m c.val j + quadTailPart m c.val j :=
        (congrFun hsum j).symm
      rw [htpj j, add_zero] at h3
      rw [h3]
      exact hj
    have hvj : v j = 0 := hv j hjhead
    -- SEGMENT 1: c.val → c.val + v (the polarized identity)
    have hseg1iso : ∀ t : I,
        MvPolynomial.aeval (quadSeg m c.val (c.val + v) t) (quadricForm m) = 0 := by
      intro t
      have hrew : quadSeg m c.val (c.val + v) t
          = (1 : ℂ) • c.val + Complex.ofReal (t : ℝ) • v := by
        funext k
        show Complex.ofReal (1 - (t : ℝ)) * c.val k
            + Complex.ofReal (t : ℝ) * (c.val k + v k)
          = 1 * c.val k + Complex.ofReal (t : ℝ) * v k
        linear_combination (c.val k) * habof t
      rw [hrew]
      have hvv : QuadTailSupported m (Complex.ofReal (t : ℝ) • v) := by
        intro j hj
        show Complex.ofReal (t : ℝ) * v j = 0
        rw [hv j hj, mul_zero]
      have hp := quadPolarized m (w := Complex.ofReal (t : ℝ) • v) hchead hvv (1 : ℂ)
      rw [one_mul, quadPair_smul, hcvpair, mul_zero] at hp
      exact hp
    have hseg1ne : ∀ t : I, quadSeg m c.val (c.val + v) t ≠ 0 := by
      intro t hz
      have hread : quadSeg m c.val (c.val + v) t j = c.val j := by
        show Complex.ofReal (1 - (t : ℝ)) * c.val j
            + Complex.ofReal (t : ℝ) * (c.val j + v j)
          = c.val j
        rw [hvj, add_zero]
        linear_combination (c.val j) * habof t
      have hzero' : quadSeg m c.val (c.val + v) t j = (0 : ℂ) := by
        rw [show quadSeg m c.val (c.val + v) t = (0 : Fin (2 * m + 2) → ℂ) from hz]; rfl
      rw [hzero'] at hread
      exact hcvj hread.symm
    have hb1iso : MvPolynomial.aeval (c.val + v) (quadricForm m) = 0 := by
      have hone : (1 : ℂ) • c.val + v = c.val + v := by funext k; simp
      have hp := quadPolarized m hchead hv (1 : ℂ)
      rw [hone, one_mul, hcvpair] at hp
      exact hp
    have hb1ne : c.val + v ≠ 0 := by
      intro hz
      have hread : c.val j + v j = (0 : ℂ) := by
        have h0 : (c.val + v) j = (0 : ℂ) := by
          rw [show c.val + v = (0 : Fin (2 * m + 2) → ℂ) from hz]; rfl
        exact h0
      rw [hvj, add_zero] at hread
      exact hcvj hread
    -- SEGMENT 2: c.val + v → v (the polarized identity)
    have hseg2iso : ∀ t : I,
        MvPolynomial.aeval (quadSeg m (c.val + v) v t) (quadricForm m) = 0 := by
      intro t
      have hrew : quadSeg m (c.val + v) v t
          = Complex.ofReal (1 - (t : ℝ)) • c.val + v := by
        funext k
        show Complex.ofReal (1 - (t : ℝ)) * (c.val k + v k)
            + Complex.ofReal (t : ℝ) * v k
          = Complex.ofReal (1 - (t : ℝ)) * c.val k + v k
        linear_combination (v k) * habof t
      rw [hrew]
      have hp := quadPolarized m hchead hv (Complex.ofReal (1 - (t : ℝ)))
      rw [hcvpair, mul_zero] at hp
      exact hp
    have hseg2ne : ∀ t : I, quadSeg m (c.val + v) v t ≠ 0 := by
      intro t hz
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hvne
      simp only [Pi.zero_apply] at hk
      have hkhead : m < (k : ℕ) := by
        by_contra hcon
        exact hk (hv k (by omega))
      have hck : c.val k = 0 := hchead k hkhead
      have hread : quadSeg m (c.val + v) v t k = v k := by
        show Complex.ofReal (1 - (t : ℝ)) * (c.val k + v k)
            + Complex.ofReal (t : ℝ) * v k
          = v k
        rw [hck, zero_add]
        linear_combination (v k) * habof t
      have hzero' : quadSeg m (c.val + v) v t k = (0 : ℂ) := by
        rw [show quadSeg m (c.val + v) v t = (0 : Fin (2 * m + 2) → ℂ) from hz]; rfl
      rw [hzero'] at hread
      exact hk hread.symm
    -- the chain
    have hp1 := quadQuotPath m (quadConeSegPath m (a := c)
      (b := ⟨c.val + v, hb1iso, hb1ne⟩) hseg1iso hseg1ne)
    have hp2 := quadQuotPath m (quadConeSegPath m
      (a := ⟨c.val + v, hb1iso, hb1ne⟩)
      (b := ⟨v, quadIsTail m hv, hvne⟩) hseg2iso hseg2ne)
    have hp3 := tailLand m hv hvne
    exact (hp1.trans hp2).trans hp3
  · by_cases hhp0 : quadHeadPart m c.val = 0
    · -- PURE TAIL: the tail land directly
      have hctail : QuadTailSupported m c.val := by
        intro j hj
        have h := congrFun hsum j
        rw [hhp0, Pi.add_apply, Pi.zero_apply, zero_add] at h
        exact h.symm.trans (hw j hj)
      exact tailLand m hctail c.property.2
    · -- MIXED: the isotropy segment [u + w] → [w], then the tail land
      have habof : ∀ t : I,
          Complex.ofReal (1 - (t : ℝ)) + Complex.ofReal (t : ℝ) = 1 := by
        intro t
        rw [← Complex.ofReal_add]
        have hsum1 : (1 - (t : ℝ)) + (t : ℝ) = 1 := by ring
        rw [hsum1, Complex.ofReal_one]
      have hpair : quadPair m (quadHeadPart m c.val) (quadTailPart m c.val) = 0 := by
        have hiso : MvPolynomial.aeval
            (quadHeadPart m c.val + quadTailPart m c.val) (quadricForm m) = 0 := by
          rw [hsum]
          exact c.property.1
        exact quadPairing_of_isotropic m hu hw hiso
      have hsegiso : ∀ t : I,
          MvPolynomial.aeval (quadSeg m c.val (quadTailPart m c.val) t)
            (quadricForm m) = 0 := by
        intro t
        have hrew : quadSeg m c.val (quadTailPart m c.val) t
            = Complex.ofReal (1 - (t : ℝ)) • quadHeadPart m c.val
              + quadTailPart m c.val := by
          funext k
          have hjsum : quadHeadPart m c.val k + quadTailPart m c.val k = c.val k :=
            congrFun hsum k
          show Complex.ofReal (1 - (t : ℝ)) * c.val k
              + Complex.ofReal (t : ℝ) * quadTailPart m c.val k
            = Complex.ofReal (1 - (t : ℝ)) * quadHeadPart m c.val k
              + quadTailPart m c.val k
          linear_combination (quadTailPart m c.val k) * habof t
            - Complex.ofReal (1 - (t : ℝ)) * hjsum
        rw [hrew]
        have hp := quadPolarized m hu hw (Complex.ofReal (1 - (t : ℝ)))
        rw [hpair, mul_zero] at hp
        exact hp
      have hsegne : ∀ t : I, quadSeg m c.val (quadTailPart m c.val) t ≠ 0 := by
        intro t hz
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hw0
        simp only [Pi.zero_apply] at hk
        have hktail : m < (k : ℕ) := by
          by_contra hcon
          exact hk (hw k (by omega))
        have hhk : quadHeadPart m c.val k = 0 := hu k hktail
        have hck : c.val k = quadTailPart m c.val k := by
          have h := congrFun hsum k
          rw [Pi.add_apply, hhk, zero_add] at h
          exact h.symm
        have hread : quadSeg m c.val (quadTailPart m c.val) t k
            = quadTailPart m c.val k := by
          show Complex.ofReal (1 - (t : ℝ)) * c.val k
              + Complex.ofReal (t : ℝ) * quadTailPart m c.val k
            = quadTailPart m c.val k
          rw [hck]
          linear_combination (quadTailPart m c.val k) * habof t
        have hzero' : quadSeg m c.val (quadTailPart m c.val) t k = (0 : ℂ) := by
          rw [show quadSeg m c.val (quadTailPart m c.val) t
              = (0 : Fin (2 * m + 2) → ℂ) from hz]; rfl
        rw [hzero'] at hread
        exact hk hread.symm
      have hp1 := quadQuotPath m (quadConeSegPath m (a := c)
        (b := ⟨quadTailPart m c.val, quadIsTail m hw, hw0⟩) hsegiso hsegne)
      have hp2 := tailLand m hw hw0
      exact hp1.trans hp2

/-! ## §9 THE DISCHARGE -/

/-- **G2 DISCHARGED** — the honest cone-quotient space of the quadric world
is path-joined at every `m ≥ 1`: any two ℂ*-lines of the isotropic cone are
connected through the hub `[e_{2m+1}]`.  (The G2 gate
`GSTQuadricFinalAssembly.QuadricSpacePathJoined m` is definitionally this
statement.) -/
noncomputable def quadricSpacePathJoined (m : ℕ) [NeZero m] :
    ∀ x y : QuadricSpace m, Path x y := by
  intro x y
  choose a ha using Quotient.exists_rep x
  choose b hb using Quotient.exists_rep y
  rw [← ha, ← hb]
  exact (coneToHub m a).trans (coneToHub m b).symm

/-! ## Receipts -/

#check quadPolarized
#check quadIsTail
#check quadPairing_of_isotropic
#check quadTailOrthogonal
#check tailLand
#check coneToHub
#check quadricSpacePathJoined
#check quadricSpacePathJoined (m := 3)

#print axioms quadPolarized
#print axioms quadIsTail
#print axioms quadPairing_of_isotropic
#print axioms quadELast_pair
#print axioms quadOrthVec_pair
#print axioms quadTailOrthogonal
#print axioms tailLand_zero
#print axioms tailLand
#print axioms coneToHub
#print axioms quadricSpacePathJoined

end GSTQuadricPathJoined

end -- noncomputable section
