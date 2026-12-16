import GSTOwnerBottSupportLanding
import GSTOwnerPrimeNativeBatch
import GSTOwnerPrimeJetCollision
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The I-MODTATE moderate lattice gate

The mod-`ell` lattice surjectivity `L̃ = Λ_U + ℓL̃` in its consumed form,
on the integral source lattice. The coefficient layers of the doctrine
stay distinct end to end: the source lattice `Λ` is an `AddCommGroup`
only (no `Module ℚ` structure, no rationalization of the source), and
the finite-coefficient read lives over `ZMod ell`.

## Item 1 — the lattice read datum

* `Λ` — an integral source lattice (`AddCommGroup` only);
* `clℤ : Λ →+ (Fin c → ℤ)` — an integral coordinate read (additive);
* `U : Fin (n+1) → Λ` — a unit-letter family with `c ≤ n`;
* `hmod` — the integral coordinate table of `U` reduces modulo `ell` to
  the corpus's unit-triangular terminal pattern
  `GSTOwnerPrimeJetCollision.highJets` of
  `GSTOwnerPrimeNativeBatch.unitPacket` (unit diagonal
  `GSTOwnerPrimeNativeBatch.batch_diagonal`, vanishing strictly-lower
  triangle `GSTOwnerPrimeNativeBatch.batch_zero_below`).

The certificate shape mirrors `GSTCampaignStallHandoff.HandoffCertificate`
(StallHandoff:174-176) with the actual read table `D t i := clℤ (U t) i`
in place of the abstract table `D`; the address usage mirrors
`GSTOwnerPrimeNativeBatch` NB:117-126: at the receipt addresses
`receiptAddress hcn j`, the coordinate matrix
`readMatrix hcn clℤ U i j = clℤ (U (receiptAddress hcn j)) i` satisfies
`(readMatrix hcn clℤ U i j : ZMod ell) = highJets ... (receiptAddress hcn j) i`
(`read_matrix_reduce`).

## Items 2 and 3 — the gate

* `moderate_read_surjective` — LAYER 2 (finite-coefficient read over
  `ZMod ell`): every mod-`ell` read tuple `y : Fin c → ZMod ell` is the
  mod-`ell` read of ONE integral lattice element `a : Λ`.
* `moderate_lattice_law` — LAYERS 1 + 2 (the consumed lattice law): every
  integral read tuple `y : Fin c → ℤ` is the read of an integral lattice
  element plus an `ell`-multiple of an integral vector:
  `clℤ a + (ell : ℤ) • e = y`. This is the I-MODTATE lattice law
  `L̃ = Λ_U + ℓL̃` in its consumed form: every vector of the read lattice
  `L̃` is a unit-letter read (an integral combination of the `U` letters,
  read by `clℤ`) plus an `ell`-multiple.

The pattern-side realization of the datum — the ED/ML classical leaf,
namely that arbitrary integral read tuples are realizable by deposit
cycles on the pattern side — remains the corpus's named classical leaf
and is NOT claimed here: `hmod` is carried as a hypothesis (the consumed
form), and this module supplies the lattice surjectivity that the
discharge consumes from it. -/

noncomputable section
namespace GSTModerateLatticeGate

open scoped BigOperators Matrix

/-! ### Entrywise reduction modulo `ell` -/

/-- Entrywise reduction of integral coordinate vectors modulo `ell`. An
additive map by construction; it is the only bridge between the integral
coordinate read and the finite-coefficient read (mirrors
`GSTIntegralHandoffBridge.castCoordHom`). LAYER 2 bridge. -/
def castCoordHom (ell c : ℕ) : (Fin c → ℤ) →+ (Fin c → ZMod ell) where
  toFun := fun f i => (f i : ZMod ell)
  map_zero' := by
    funext i
    simp
  map_add' := by
    intro f g
    funext i
    simp

/-- `castCoordHom` is entrywise reduction modulo `ell`. -/
theorem castCoordHom_apply (ell c : ℕ) (f : Fin c → ℤ) (i : Fin c) :
    castCoordHom ell c f i = (f i : ZMod ell) := rfl

/-! ### Item 1: the lattice read datum in matrix form -/

/-- The integral coordinate table of the unit-letter family at the
receipt addresses of `GSTOwnerPrimeNativeBatch.receiptAddress`. LAYER 1
(integral lattice data). -/
def readMatrix {n c : ℕ} (hcn : c ≤ n+1) {Λ : Type*} [AddCommGroup Λ]
    (clℤ : Λ →+ (Fin c → ℤ)) (U : Fin (n+1) → Λ) : Matrix (Fin c) (Fin c) ℤ :=
  fun i j => clℤ (U (GSTOwnerPrimeNativeBatch.receiptAddress hcn j)) i

/-- The datum in matrix form: at the receipt addresses, the integral
coordinate table of the unit letters reduces modulo `ell` to the
corpus's unit-triangular terminal jet pattern. This is the address-side
reading of the hypothesis `hmod` (the certificate shape of
`GSTCampaignStallHandoff.HandoffCertificate`, StallHandoff:174-176, with
the read table `D t i := clℤ (U t) i`). LAYERS 1 → 2 (the reduction). -/
theorem read_matrix_reduce {Λ : Type*} [AddCommGroup Λ] (ell n c : ℕ)
    (hcn : c ≤ n+1) (clℤ : Λ →+ (Fin c → ℤ)) (U : Fin (n+1) → Λ)
    (hmod : ∀ (t : Fin (n+1)) (i : Fin c),
      ((clℤ (U t) i : ZMod ell)) =
        GSTOwnerPrimeJetCollision.highJets (R := ZMod ell) n c
          (GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c) t i)
    (i j : Fin c) :
    ((readMatrix hcn clℤ U i j : ℤ) : ZMod ell) =
      GSTOwnerPrimeJetCollision.highJets (R := ZMod ell) n c
        (GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c)
        (GSTOwnerPrimeNativeBatch.receiptAddress hcn j) i :=
  hmod (GSTOwnerPrimeNativeBatch.receiptAddress hcn j) i

/-! ### Item 2: the mod-`ell` read surjectivity -/

/-- **THE MOD-`ell` LATTICE SURJECTIVITY (`Λ_U + ℓL̃`, read form).**
LAYER 2 (finite-coefficient read over `ZMod ell`).

Over an integral source lattice `Λ` (an `AddCommGroup` only), with an
integral coordinate read `clℤ : Λ →+ (Fin c → ℤ)` and a unit-letter
family `U : Fin (n+1) → Λ` whose integral coordinate table reduces
modulo `ell` to the unit-triangular terminal pattern (`hmod`), every
mod-`ell` read tuple `y : Fin c → ZMod ell` is the mod-`ell` read of ONE
integral lattice element `a : Λ`: `clℤ a i ≡ y i (mod ell)`.

The proof mirrors `GSTOwnerPrimeNativeBatch.source_of_modular_triangular_reads`
and `GSTIntegralHandoffBridge.integral_modular_read_surjective` with the
field `ZMod ell` in place of `ℚ`:

* the table restricted to the receipt addresses is unit-upper-triangular
  mod `ell` (`batch_diagonal`, `batch_zero_below`), hence of determinant
  `1` and invertible over `ZMod ell`;
* the triangular system is solved over `ZMod ell` with the inverse
  matrix (`Matrix.mul_nonsing_inv`);
* the solution vector is lifted to integers (`ZMod.cast`,
  `ZMod.intCast_zmod_cast`) and combined on the lattice with integer
  coefficients; `clℤ` is additive, so the read of the combination is the
  combination of the reads. No `Module ℚ` structure anywhere. -/
theorem moderate_read_surjective
    {Λ : Type*} [AddCommGroup Λ] (ell n c : ℕ) [Fact ell.Prime] (hc : c ≤ n)
    (clℤ : Λ →+ (Fin c → ℤ)) (U : Fin (n+1) → Λ)
    (hmod : ∀ (t : Fin (n+1)) (i : Fin c),
      ((clℤ (U t) i : ZMod ell)) =
        GSTOwnerPrimeJetCollision.highJets (R := ZMod ell) n c
          (GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c) t i) :
    ∀ y : Fin c → ZMod ell, ∃ a : Λ, ∀ i, ((clℤ a i : ZMod ell)) = y i := by
  intro y
  have hcn : c ≤ n + 1 := by omega
  -- The coordinate matrix of the unit letters at the receipt addresses.
  let M : Matrix (Fin c) (Fin c) ℤ :=
    fun i j => clℤ (U (GSTOwnerPrimeNativeBatch.receiptAddress hcn j)) i
  have hdiag : ∀ i, (M i i : ZMod ell) = 1 := by
    intro i
    exact (hmod (GSTOwnerPrimeNativeBatch.receiptAddress hcn i) i).trans
      (GSTOwnerPrimeNativeBatch.batch_diagonal n c hcn i)
  have htri : ∀ i j, j < i → (M i j : ZMod ell) = 0 := by
    intro i j hij
    exact (hmod (GSTOwnerPrimeNativeBatch.receiptAddress hcn j) i).trans
      (GSTOwnerPrimeNativeBatch.batch_zero_below n c hcn i j hij)
  -- The same matrix over the coefficient field.
  let Mp : Matrix (Fin c) (Fin c) (ZMod ell) := fun i j => (M i j : ZMod ell)
  have hMp : ∀ i j, Mp i j =
      ((clℤ (U (GSTOwnerPrimeNativeBatch.receiptAddress hcn j)) i : ℤ) : ZMod ell) :=
    fun i j => rfl
  have hupper : Mp.IsUpperTriangular := by
    intro i j hij
    exact htri i j hij
  have hdet : Mp.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    show (∏ i, (M i i : ZMod ell)) = 1
    exact Finset.prod_eq_one (fun i _ => hdiag i)
  have hdetne : Mp.det ≠ 0 := by
    rw [hdet]
    exact one_ne_zero
  -- Solve the triangular system over the coefficient field.
  let v : Fin c → ZMod ell := Mp⁻¹ *ᵥ y
  have hv : Mp *ᵥ v = y := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetne),
      Matrix.one_mulVec]
  have hvv : ∀ i, ∑ j, Mp i j * v j = y i := by
    intro i
    have hh := congrFun hv i
    rw [Matrix.mulVec_apply_eq_sum] at hh
    exact hh
  -- Lift the coefficient solution to integers.
  have hlift : ∀ j : Fin c, ∃ w : ℤ, (w : ZMod ell) = v j :=
    fun j => ⟨ZMod.cast (v j), ZMod.intCast_zmod_cast (v j)⟩
  choose x hx using hlift
  refine ⟨∑ j, x j • U (GSTOwnerPrimeNativeBatch.receiptAddress hcn j), ?_⟩
  intro i
  -- The integral coordinate read of the lifted combination.
  have hcl : clℤ (∑ j, x j • U (GSTOwnerPrimeNativeBatch.receiptAddress hcn j))
      = ∑ j, x j • clℤ (U (GSTOwnerPrimeNativeBatch.receiptAddress hcn j)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul]
  -- Reduce the integral read modulo `ell` and identify it with the solution.
  calc ((clℤ (∑ j, x j • U (GSTOwnerPrimeNativeBatch.receiptAddress hcn j)) i : ℤ) : ZMod ell)
      = (castCoordHom ell c)
          (clℤ (∑ j, x j • U (GSTOwnerPrimeNativeBatch.receiptAddress hcn j))) i :=
        (castCoordHom_apply ell c _ i).symm
    _ = (castCoordHom ell c)
          (∑ j, x j • clℤ (U (GSTOwnerPrimeNativeBatch.receiptAddress hcn j))) i := by
        rw [hcl]
    _ = ∑ j, (x j : ZMod ell) * Mp i j := by
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [castCoordHom_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, hMp i j]
    _ = y i := by
        simp only [hx]
        rw [← hvv i]
        exact Finset.sum_congr rfl fun j _ => mul_comm (v j) (Mp i j)

/-! ### Item 3: the lattice form `L̃ = Λ_U + ℓL̃` -/

/-- **THE I-MODTATE LATTICE LAW (`L̃ = Λ_U + ℓL̃`, consumed form).**
LAYERS 1 + 2.

Every integral read tuple `y : Fin c → ℤ` is the read of an integral
lattice element plus an `ell`-multiple of an integral vector:
`clℤ a + (ell : ℤ) • e = y`. Read as the lattice law: every vector of
the read lattice `L̃` is a unit-letter read (an integral combination of
the unit letters `U`, read by the additive `clℤ` — the sublattice
`Λ_U`) plus an `ell`-multiple — the integral form consumed from the
mod-`ell` surjectivity of `moderate_read_surjective`.

The mod-`ell` discrepancy `y i - clℤ a i` is `ell`-torsion in `ZMod ell`
and is divided out with `ZMod.intCast_zmod_eq_zero_iff_dvd`; the
witness vector `e` is integral. Nothing in the source lattice is
rationalized. The pattern-side realization of `hmod` (the ED/ML
classical leaf: arbitrary integral read tuples realized by deposit
cycles) is NOT claimed here — it remains the corpus's named classical
leaf. -/
theorem moderate_lattice_law
    {Λ : Type*} [AddCommGroup Λ] (ell n c : ℕ) [Fact ell.Prime] (hc : c ≤ n)
    (clℤ : Λ →+ (Fin c → ℤ)) (U : Fin (n+1) → Λ)
    (hmod : ∀ (t : Fin (n+1)) (i : Fin c),
      ((clℤ (U t) i : ZMod ell)) =
        GSTOwnerPrimeJetCollision.highJets (R := ZMod ell) n c
          (GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c) t i) :
    ∀ y : Fin c → ℤ, ∃ (a : Λ) (e : Fin c → ℤ), clℤ a + (ell : ℤ) • e = y := by
  intro y
  -- Read the target modulo `ell` by an integral lattice element.
  obtain ⟨a, ha⟩ := moderate_read_surjective ell n c hc clℤ U hmod
    (fun i => (y i : ZMod ell))
  have ha' : ∀ i, ((clℤ a i : ℤ) : ZMod ell) = ((y i : ℤ) : ZMod ell) :=
    fun i => ha i
  -- The mod-`ell` discrepancy is `ell`-divisible: divide it out.
  have hdiv : ∀ i, ∃ e : ℤ, y i - clℤ a i = (ell : ℤ) * e := by
    intro i
    have hz : ((y i - clℤ a i : ℤ) : ZMod ell) = 0 := by
      push_cast
      rw [ha' i]
      simp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ell).mp hz
  choose e he using hdiv
  refine ⟨a, e, ?_⟩
  funext i
  have hcalc : clℤ a i + (ell : ℤ) * e i = y i := by
    linarith [he i]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact hcalc

/-! ### Receipts -/

#check @castCoordHom
#check @castCoordHom_apply
#check @readMatrix
#check @read_matrix_reduce
#check @moderate_read_surjective
#check @moderate_lattice_law
#print axioms castCoordHom_apply
#print axioms read_matrix_reduce
#print axioms moderate_read_surjective
#print axioms moderate_lattice_law

end GSTModerateLatticeGate
