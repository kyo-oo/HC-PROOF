import GSTOwnerBottSupportLanding
import GSTOwnerPrimeNativeBatch
import GSTOwnerPrimeJetCollision
import Mathlib.Algebra.Ring.Rat

/-! # The coefficient-compatible integral handoff bridge (Task 1-d)

This module repairs the rational instantiation of `GSTCampaignStallHandoff.lean`
(audit DEFECTS 1 and 2).  The defective certificate family lived over a
ℚ-module that also carried a nonzero element killed by a prime.  Inside a
rational vector space `ℓ • b = 0` forces `b = 0`, so the torsion Bockstein
charge could never be genuine and the "charge" was silently trivial.

Here the coefficient layers stay distinct end to end:

* the source lattice `Λ` is an additive group of actual cycles (no ℚ structure);
* the read space `B` and the charge group `T` are `ell`-torsion groups;
* charge recycling is additive, in characteristic `ell` (§2);
* the certificate table is integral and read off actual cycles (§3);
* integral lifting combines actual cycles with integer coefficients, and the
  finite-coefficient read `ZMod ell` is solved over the field `ZMod ell` (§4a);
* rational coefficients appear only on the output, after lifting, through a
  common denominator (§4b). -/

noncomputable section
namespace GSTIntegralHandoffBridge

open scoped BigOperators Matrix
open GSTOwnerPrimeJetCollision GSTOwnerPrimeNativeBatch

/-! ## §1 The integral charge chart -/

/-- **THE INTEGRAL CHARGE CHART.**  The coefficient-layer data of one chart,
with every layer kept at its own coefficient ring:

* `Λ` — the integral source lattice of actual cycles (additive group only);
* `B` — the finite-coefficient read space, e.g. `H^k(X, F_ell)`;
* `T` — the group of genuine torsion Bockstein charges;
* `F` — the residual target of the read `r`;
* `red` — an actual cycle is read as a finite-coefficient class;
* `delta` — the torsion Bockstein charge of a read class;
* `r` — the residual read of a read class;
* `clℤ` — the integral coordinate read of an actual cycle.

The laws `hB` / `hT` record that reading and charging happen in
characteristic `ell`; `hzero` / `hexact` record that the actual cycles are
exactly the uncharged read classes.  No field of ℚ anywhere. -/
structure IntegralChargeChart (ell c : ℕ) where
  /-- The integral source lattice: actual cycles, an additive group only. -/
  Λ : Type*
  /-- `Λ` carries its additive group structure. -/
  [instΛ : AddCommGroup Λ]
  /-- The finite-coefficient read space (e.g. `H^k(X, F_ell)`). -/
  B : Type*
  /-- `B` carries its additive group structure. -/
  [instB : AddCommGroup B]
  /-- The torsion Bockstein charge group. -/
  T : Type*
  /-- `T` carries its additive group structure. -/
  [instT : AddCommGroup T]
  /-- The residual target of the read. -/
  F : Type*
  /-- `F` carries its additive group structure. -/
  [instF : AddCommGroup F]
  /-- An actual cycle is read as a finite-coefficient class. -/
  red : Λ →+ B
  /-- The residual read of a finite-coefficient class. -/
  r : B →+ F
  /-- The torsion Bockstein charge of a finite-coefficient class. -/
  delta : B →+ T
  /-- The integral coordinate read of an actual cycle. -/
  clℤ : Λ →+ (Fin c → ℤ)
  /-- Reading happens in characteristic `ell`: every read class is `ell`-torsion. -/
  hB : ∀ b : B, (ell : ℤ) • b = 0
  /-- Charging happens in characteristic `ell`: every charge is `ell`-torsion. -/
  hT : ∀ t : T, (ell : ℤ) • t = 0
  /-- Actual cycles carry no charge. -/
  hzero : ∀ a : Λ, delta (red a) = 0
  /-- Every uncharged read class is the read of an actual cycle. -/
  hexact : ∀ b : B, delta b = 0 → ∃ a : Λ, red a = b

/-- The instance fields of `IntegralChargeChart` only scope the structure's own
field types (`red`, `hB`, `hT`): their projections take the chart as an
*explicit* argument, so typeclass synthesis cannot see them at use sites
(`chart.F →+ chart.B`, `0 : chart.T`, `x j • cert.R j`).  We therefore
re-export each layer's additive group structure as a standalone instance
indexed by the chart itself; synthesis at `chart.Λ` / `chart.B` / `chart.T` /
`chart.F` then succeeds everywhere. -/
instance {ell c : ℕ} (chart : IntegralChargeChart ell c) : AddCommGroup chart.Λ :=
  chart.instΛ

instance {ell c : ℕ} (chart : IntegralChargeChart ell c) : AddCommGroup chart.B :=
  chart.instB

instance {ell c : ℕ} (chart : IntegralChargeChart ell c) : AddCommGroup chart.T :=
  chart.instT

instance {ell c : ℕ} (chart : IntegralChargeChart ell c) : AddCommGroup chart.F :=
  chart.instF

/-! ## §2 The chart weld and the recyclable sector -/

/-- **THE CHART WELD.**  A residual target whose chosen carrier section `s x`
is uncharged is the read of an actual cycle.  This is the additive recycling
law `GSTOwnerBottSupportLanding.charge_kernel_has_integral_reads`
(Landing:465-472), ported to the integral chart verbatim: only `hexact`
and the section law are used, never a ℚ structure. -/
theorem chart_weld {ell c : ℕ} (chart : IntegralChargeChart ell c)
    (s : chart.F →+ chart.B) (hsection : ∀ x, chart.r (s x) = x) :
    ∀ x : chart.F, chart.delta (s x) = 0 → ∃ a : chart.Λ, chart.r (chart.red a) = x := by
  intro x hx
  obtain ⟨a, ha⟩ := chart.hexact (s x) hx
  exact ⟨a, by rw [ha, hsection]⟩

/-- The recyclable sector: the residual targets that are reads of
actual cycles. -/
def recyclableSector {ell c : ℕ} (chart : IntegralChargeChart ell c) :
    Set chart.F := {x | ∃ a : chart.Λ, chart.r (chart.red a) = x}

/-- Membership in the recyclable sector is exactly being the read of an
actual cycle. -/
theorem mem_recyclableSector {ell c : ℕ} (chart : IntegralChargeChart ell c)
    (x : chart.F) :
    x ∈ recyclableSector chart ↔ ∃ a : chart.Λ, chart.r (chart.red a) = x :=
  Iff.rfl

/-! ## §3 The integral handoff certificate -/

/-- **THE INTEGRAL HANDOFF CERTIFICATE.**  One family `R` of actual cycles
whose integral read table `D` reduces modulo `ell` to the one-cycle unit
jet batch of `GSTOwnerPrimeNativeBatch`.  The certificate lives on the
integral lattice: the entries of `D` are integers read off actual cycles by
`clℤ`; nothing is rationalized. -/
structure IntegralHandoffCertificate {ell c : ℕ}
    (chart : IntegralChargeChart ell c) (n : ℕ) where
  /-- The certified family of actual cycles. -/
  R : Fin (n + 1) → chart.Λ
  /-- The integral read table of the certified family. -/
  D : Fin (n + 1) → Fin c → ℤ
  /-- The table records the integral coordinates of the certified cycles. -/
  hclD : ∀ i, chart.clℤ (R i) = D i
  /-- The table reduces modulo `ell` to the unit jet batch. -/
  hmod : ∀ i j, (D i j : ZMod ell) =
    GSTOwnerPrimeJetCollision.highJets (R := ZMod ell) n c
      (GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c) i j

/-! ## §4 The integral reads -/

/-- Entrywise reduction of integral coordinate vectors modulo `ell`.  An
additive map by construction; it is the only bridge between the integral
coordinate read and the finite-coefficient read. -/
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

/-- **INTEGRAL MODULAR READ SURJECTIVITY.**  From the integral handoff
certificate, every finite-coefficient target vector `y : Fin c → ZMod ell`
is the read mod `ell` of ONE actual cycle `a : Λ`:
`clℤ a i ≡ y i (mod ell)` for every coordinate `i`.

The proof mirrors `GSTOwnerPrimeNativeBatch.universal_source_of_one_modular_jet_batch`
(NB:107-126) with the field `ZMod ell` in place of `ℚ`:

* the table restricted to the receipt addresses is unit-upper-triangular
  mod `ell` (`batch_diagonal`, `batch_zero_below`), hence invertible;
* the triangular system is solved over `ZMod ell` with the inverse matrix;
* the solution vector is lifted to integers (`ZMod.cast`,
  `ZMod.intCast_zmod_cast`) and combined on the lattice with integer
  coefficients; `clℤ` is additive, so the read of the combination is the
  combination of the reads. -/
theorem integral_modular_read_surjective
    {ell n c : ℕ} [Fact ell.Prime] (chart : IntegralChargeChart ell c)
    (cert : IntegralHandoffCertificate chart n) (hc : c ≤ n)
    (y : Fin c → ZMod ell) :
    ∃ a : chart.Λ, ∀ i, ((chart.clℤ a i : ℤ) : ZMod ell) = y i := by
  have hcn : c ≤ n + 1 := by omega
  -- The coordinate matrix of the certified batch, integer entries.
  let M : Matrix (Fin c) (Fin c) ℤ :=
    fun i j => cert.D (receiptAddress hcn j) i
  have hdiag : ∀ i, (M i i : ZMod ell) = 1 := by
    intro i
    change (cert.D (receiptAddress hcn i) i : ZMod ell) = 1
    rw [cert.hmod, batch_diagonal]
  have htri : ∀ i j, j < i → (M i j : ZMod ell) = 0 := by
    intro i j hij
    change (cert.D (receiptAddress hcn j) i : ZMod ell) = 0
    rw [cert.hmod, batch_zero_below n c hcn i j hij]
  -- The same matrix over the coefficient field.
  let Mp : Matrix (Fin c) (Fin c) (ZMod ell) :=
    fun i j => (M i j : ZMod ell)
  have hMp : ∀ i j, Mp i j = (cert.D (receiptAddress hcn j) i : ZMod ell) :=
    fun i j => rfl
  have hupper : Mp.IsUpperTriangular := by
    intro i j hij
    exact htri i j hij
  have hdet : Mp.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    simp [Mp, hdiag]
  have hdetne : Mp.det ≠ 0 := by
    rw [hdet]
    exact one_ne_zero
  -- Solve the triangular system over the coefficient field.
  let v : Fin c → ZMod ell := Mp⁻¹ *ᵥ y
  have hv : Mp *ᵥ v = y := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (by rw [hdet]; exact isUnit_one),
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
  refine ⟨∑ j, x j • cert.R (receiptAddress hcn j), ?_⟩
  intro i
  -- The integral coordinate read of the lifted combination.
  have hcl : chart.clℤ (∑ j, x j • cert.R (receiptAddress hcn j))
      = ∑ j, x j • cert.D (receiptAddress hcn j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, cert.hclD]
  -- Reduce the integral read modulo `ell` and identify it with the solution.
  calc ((chart.clℤ (∑ j, x j • cert.R (receiptAddress hcn j)) i : ℤ) : ZMod ell)
      = (castCoordHom ell c) (chart.clℤ (∑ j, x j • cert.R (receiptAddress hcn j))) i :=
        (castCoordHom_apply ell c _ i).symm
    _ = (castCoordHom ell c) (∑ j, x j • cert.D (receiptAddress hcn j)) i := by
        rw [hcl]
    _ = ∑ j, (x j : ZMod ell) * Mp i j := by
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [castCoordHom_apply, Pi.smul_apply, smul_eq_mul, hMp, Int.cast_mul]
    _ = y i := by
        simp only [hx]
        rw [← hvv i]
        exact Finset.sum_congr rfl fun j _ => mul_comm (v j) (Mp i j)

/-- **RATIONAL READ UP TO A DENOMINATOR.**  For every rational target vector
`q : Fin c → ℚ` there exist an actual cycle `a : Λ`, a nonzero integer `k`
and an integer vector `e` such that for every coordinate `i`
`k * q i = clℤ a i + ell * e i` as rational numbers.

The rational coefficients enter only here, on the OUTPUT side:

* `k` is the product of the denominators (`Rat.den_pos`, `Rat.den_mul_eq_num`),
  so `k * q` is an integral vector;
* that integral vector is read mod `ell` by an actual cycle (§4a);
* the `ell`-torsion discrepancy is divided out with
  `ZMod.intCast_zmod_eq_zero_iff_dvd` and absorbed by `e`.

Nothing in the source lattice is rationalized. -/
theorem rational_read_up_to_denominator
    {ell n c : ℕ} [Fact ell.Prime] (chart : IntegralChargeChart ell c)
    (cert : IntegralHandoffCertificate chart n) (hc : c ≤ n)
    (q : Fin c → ℚ) :
    ∃ (a : chart.Λ) (k : ℤ) (e : Fin c → ℤ), k ≠ 0 ∧
      ∀ i, (k : ℚ) * q i = ((chart.clℤ a i + (ell : ℤ) * e i : ℤ) : ℚ) := by
  -- The product of the denominators is a nonzero common denominator.
  have hden : ∀ i, ((q i).den : ℤ) ≠ 0 := by
    intro i
    have h := Rat.den_pos (q i)
    omega
  have hkne : (∏ i, ((q i).den : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hden i
  have hdvd : ∀ i, ∃ t : ℤ, (∏ j, ((q j).den : ℤ)) = ((q i).den : ℤ) * t :=
    fun i => Finset.dvd_prod_of_mem (fun j => ((q j).den : ℤ)) (Finset.mem_univ i)
  choose t ht using hdvd
  -- The scaled targets are integral.  Note the inner `: ℤ` ascription: it
  -- forces the product to elaborate over `ℤ` before the cast to `ℚ` is
  -- inserted, so `rw [ht i]` can find the integer product.
  have hscale : ∀ i, (((∏ j, ((q j).den : ℤ)) : ℤ) : ℚ) * q i
      = ((t i * (q i).num : ℤ) : ℚ) := by
    intro i
    have hd := Rat.den_mul_eq_num (q i)
    rw [ht i]
    push_cast
    calc (q i).den * (t i : ℚ) * q i = (t i : ℚ) * (((q i).den : ℚ) * q i) := by ring
      _ = (t i : ℚ) * ((q i).num : ℚ) := by rw [hd]
  -- Read the scaled target modulo `ell` by an actual cycle.
  obtain ⟨a, ha⟩ :=
    integral_modular_read_surjective chart cert hc
      (fun i => ((t i * (q i).num : ℤ) : ZMod ell))
  have ha' : ∀ i, ((chart.clℤ a i : ℤ) : ZMod ell) =
      ((t i * (q i).num : ℤ) : ZMod ell) := fun i => ha i
  -- The mod-`ell` discrepancy is `ell`-torsion: divide it out.
  have hdiv : ∀ i, ∃ e : ℤ, t i * (q i).num - chart.clℤ a i = (ell : ℤ) * e := by
    intro i
    have hz : ((t i * (q i).num - chart.clℤ a i : ℤ) : ZMod ell) = 0 := by
      push_cast
      rw [ha' i]
      simp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ell).mp hz
  choose e he using hdiv
  refine ⟨a, ∏ i, ((q i).den : ℤ), e, hkne, ?_⟩
  intro i
  have hcalc : chart.clℤ a i + (ell : ℤ) * e i = t i * (q i).num := by
    linarith [he i]
  rw [hscale i, hcalc]

/-- **STAGE ONE IS RECYCLING.**  Every element of the recyclable sector is
the read of an actual cycle — by the defining unfolding of the sector. -/
theorem stage_one_of_recycling {ell c : ℕ} (chart : IntegralChargeChart ell c)
    {x : chart.F} (hx : x ∈ recyclableSector chart) :
    ∃ a : chart.Λ, chart.r (chart.red a) = x :=
  (mem_recyclableSector chart x).mp hx

/-! ## §5 The layer ledger

Why no step rationalizes the charge space:

1. **Integral lattice** — `Λ` is an `AddCommGroup` only; actual cycles are
   combined with integer coefficients (`x j • R (addr j)`).
2. **Finite-coefficient read** — the read mod `ell` is computed over the
   field `ZMod ell` (`Mp`, `Mp⁻¹`); `B` and `T` are `ell`-torsion (`hB`,
   `hT`) and never carry a ℚ module structure, so a nonzero charge killed
   by `ell` remains nonzero.
3. **Torsion charge** — `delta : B →+ T` is additive; `hzero` says actual
   cycles are uncharged, `hexact` says uncharged classes are actual cycles.
4. **Recycling in characteristic `ell`** — `chart_weld` uses only
   `hexact` and the section law (Landing:465-472, additive form).
5. **Integral lifting** — `integral_modular_read_surjective` solves the
   unit-triangular system over `ZMod ell`, lifts the solution to `ℤ`
   (`ZMod.cast`) and combines actual cycles on `Λ`.
6. **Rational extraction AFTER lifting** — `rational_read_up_to_denominator`
   clears denominators on the OUTPUT, reads the integral vector mod `ell`
   by an actual cycle, and absorbs the `ell`-torsion remainder into `e`.

The repaired instantiation of `GSTCampaignStallHandoff.HandoffCertificate`
is `IntegralHandoffCertificate` on an `IntegralChargeChart`; its conclusion
is the integral read statement of §4a/§4b, not a ℚ-linear surjectivity. -/

#check @IntegralChargeChart
#check @IntegralHandoffCertificate
#check @chart_weld
#check @recyclableSector
#check @mem_recyclableSector
#check @integral_modular_read_surjective
#check @rational_read_up_to_denominator
#check @stage_one_of_recycling
#print axioms chart_weld
#print axioms mem_recyclableSector
#print axioms integral_modular_read_surjective
#print axioms rational_read_up_to_denominator
#print axioms stage_one_of_recycling

end GSTIntegralHandoffBridge
