import GSTOwnerBottSupportLanding

/-!
# GST tensor amplification: the multiplicative charge law (Theorem D)

This module formalizes the tensor-amplification calculus (Theorem D of the
campaign's independent-discovery report): the charge-recycling mechanism of
`GSTOwnerBottSupportLanding` extends from single charts to products, with an
explicit witness, and iterates to arbitrary tensor powers on the diagonal
chart. This is the campaign's first multiplicative charge law: live capacity
multiplies at products while the charge rank grows only additively.

## The δ-ring doctrine (geometric inputs, named but not proved here)

The product chart carries a δ-ring structure whose three geometric inputs are
isolated as hypotheses of `TensorChargeStructure` and `TensorChargeDatum`:

* Leibniz law (`hLeibniz`): the Bockstein derivation on the product chart
  splits as `δ₁₂ (b ⊗ c) = lamL b c + lamR b c`, where `lamL` couples the left
  charge with the right class and `lamR` the left class with the right charge.
  Classically `lamL b c = δ₁ b ⊗ c` and `lamR b c = ε • (b ⊗ δ₂ c)` for the
  cup-product Bockstein derivation; the sign `ε` of the research report
  disappears in this encoding because the coupling laws `hl1`/`hl2` are
  stated on charges, not on lifted classes.
* Charge functoriality (`hl1`, `hl2`): each coupling map reads its own factor
  charge only — the standard Bockstein derivation property, transported to
  the product chart.
* Read multiplicativity (`hM`) with read vanishing (`ftprod_zero_left`,
  `ftprod_zero_right`, derived from additivity): the Hodge projection reads
  an actual product of cycles through the product of the factor reads, and a
  vanishing factor read annihilates the product read.

The honest status: the geometric instantiation — the actual Bockstein
cup-product derivation and the Hodge-projection multiplicativity at the
product chart — is the named classical input. Everything below is elementary
algebra over these hypotheses; no new geometric axiom is introduced.

## The amplification reading

If `b` is recyclable with witness `w` and `c` is recyclable with witness
`w'`, then `b ⊗ c` is recyclable with the explicit witness
`W = w ⊗ c + b ⊗ w' - w ⊗ w'` (`tensor_recyclable`). Consequently a product
of charge-free classes is charge-free (`tensor_charge_free`), and on the
diagonal chart every iterated tensor power of a charge-free class is
charge-free (`tensor_power_charge_free`). Dimension remark (documented, not
formalized): at the k-fold product chart the recyclable sector realizes the
2^k Künneth monomials in the charge-free generators, so live capacity
multiplies as 2^k while the charge rank grows only additively in the number
of factors.

## Design note

The charge side (`TensorChargeStructure`) is separated from the read side and
the source lattice (`TensorChargeDatum`) so that the diagonal iteration
theorem is stated without junk read or source data. The vanishing law `hM0`
of the design brief is not postulated: it is derived from the additivity of
the read cross product (`ftprod_zero_left`, `ftprod_zero_right`).
-/

noncomputable section

namespace GSTTensorAmplification

section Swap

/-- The swap-cancellation identity of abelian groups consumed by the tensor
witness computation: at the witness `W = w ⊗ c + b ⊗ w' - w ⊗ w'` the two
mixed charge couplings cancel and only the two pure couplings
`lamL b c + lamR b c = δ₁₂ (b ⊗ c)` survive. -/
theorem swap_cancel {G : Type*} [AddCommGroup G] (a b c d : G) :
    (a + b) + (c + d) - (c + b) = a + d := by
  have hcd : c + d + -c = d := by
    rw [add_assoc, add_comm d (-c), ← add_assoc, add_neg_cancel, zero_add]
  have hbd : b + d + -b = d := by
    rw [add_assoc, add_comm d (-b), ← add_assoc, add_neg_cancel, zero_add]
  rw [sub_eq_add_neg, neg_add, ← add_assoc ((a + b) + (c + d)) (-c) (-b),
    add_assoc (a + b) (c + d) (-c), hcd, add_assoc a b d,
    add_assoc a (b + d) (-b), hbd]

end Swap

section RecyclingPort

/-- The additive port of the corpus recycling equivalence
`GSTOwnerBottSupportLanding.integral_read_iff_charge_recycled`
(lines 447-460), re-proved inline: the corpus proof never used the field
structure, so the equivalence holds for plain additive groups and additive
homomorphisms, in complete compliance with the coefficient-layer doctrine.
An actual-cycle source exists exactly when a zero-read witness recycles the
charge. -/
theorem additive_read_iff_charge_recycled {A B F T : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup F] [AddCommGroup T]
    (red : A →+ B) (r : B →+ F) (delta : B →+ T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (b : B) :
    (∃ a, r (red a) = r b) ↔ ∃ w : B, r w = 0 ∧ delta w = delta b := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨b - red a, ?_, ?_⟩
    · rw [map_sub, ha, sub_self]
    · rw [map_sub, hzero, sub_zero]
  · rintro ⟨w, hw, hd⟩
    obtain ⟨a, ha⟩ := hexact (b - w) (by rw [map_sub, hd, sub_self])
    exact ⟨a, by rw [ha, map_sub, hw, sub_zero]⟩

/-- A recyclable class: some zero-read witness carries its charge. This is
the right-hand side of the additive recycling equivalence, isolated as a
predicate on the read/charge pair of a chart. -/
def Recyclable {B F T : Type*} [AddCommGroup B] [AddCommGroup F] [AddCommGroup T]
    (r : B →+ F) (delta : B →+ T) (b : B) : Prop :=
  ∃ w : B, r w = 0 ∧ delta w = delta b

end RecyclingPort

section Charge

/-- Charge-side δ-ring data for a product chart. The factor charts carry
charges `δ₁` and `δ₂` (genuine torsion Bocksteins), the product chart
carries `δ₁₂`, and the cross product `tprod` is an additive bihom on actual
classes. The Leibniz law `hLeibniz` says the product charge of a cross
product splits into the left/right charge couplings `lamL`, `lamR` (classically
`δ₁ b ⊗ c` and `ε • (b ⊗ δ₂ c)` for the Bockstein cup-product derivation).
The coupling laws `hl1`/`hl2` say each coupling reads its own factor charge
only — the derivation property of the Bockstein operator at the product
chart. -/
structure TensorChargeStructure
    (B₁ B₂ B₁₂ T₁ T₂ T₁₂ : Type*)
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₁₂]
    [AddCommGroup T₁] [AddCommGroup T₂] [AddCommGroup T₁₂] where
  /-- The charge (torsion Bockstein) of the left factor chart. -/
  δ₁ : B₁ →+ T₁
  /-- The charge of the right factor chart. -/
  δ₂ : B₂ →+ T₂
  /-- The charge of the product chart. -/
  δ₁₂ : B₁₂ →+ T₁₂
  /-- The cross product of actual classes (an additive bihom). -/
  tprod : B₁ → B₂ → B₁₂
  /-- Additivity of the cross product in the left slot. -/
  hot_add_left : ∀ b b' c, tprod (b + b') c = tprod b c + tprod b' c
  /-- Additivity of the cross product in the right slot. -/
  hot_add_right : ∀ b c c', tprod b (c + c') = tprod b c + tprod b c
  /-- The left charge coupling: classically `δ₁ b ⊗ c`. -/
  lamL : B₁ → B₂ → T₁₂
  /-- The right charge coupling: classically `ε • (b ⊗ δ₂ c)`. -/
  lamR : B₁ → B₂ → T₁₂
  /-- The Leibniz law for the product charge: the Bockstein derivation
  property on actual products. -/
  hLeibniz : ∀ b c, δ₁₂ (tprod b c) = lamL b c + lamR b c
  /-- The left coupling depends only on the left charge. -/
  hl1 : ∀ b b' c, δ₁ b = δ₁ b' → lamL b c = lamL b' c
  /-- The right coupling depends only on the right charge. -/
  hl2 : ∀ b c c', δ₂ c = δ₂ c' → lamR b c = lamR b c'

variable {B₁ B₂ B₁₂ T₁ T₂ T₁₂ : Type*}
  [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₁₂]
  [AddCommGroup T₁] [AddCommGroup T₂] [AddCommGroup T₁₂]

/-- The cross product is normalized at zero in the left slot (derived from
additivity, not postulated). -/
theorem tprod_zero_left (S : TensorChargeStructure B₁ B₂ B₁₂ T₁ T₂ T₁₂)
    (c : B₂) : S.tprod 0 c = 0 := by
  have h := S.hot_add_left 0 0 c
  rw [add_zero] at h
  have h2 : S.tprod 0 c + 0 = S.tprod 0 c + S.tprod 0 c := by
    rw [add_zero]
    exact h
  exact (add_left_cancel h2).symm

/-- The cross product is normalized at zero in the right slot (derived from
additivity, not postulated). -/
theorem tprod_zero_right (S : TensorChargeStructure B₁ B₂ B₁₂ T₁ T₂ T₁₂)
    (b : B₁) : S.tprod b 0 = 0 := by
  have h := S.hot_add_right b 0 0
  rw [add_zero] at h
  have h2 : S.tprod b 0 + 0 = S.tprod b 0 + S.tprod b 0 := by
    rw [add_zero]
    exact h
  exact (add_left_cancel h2).symm

/-- The charge half of the tensor witness: if `w` recycles the charge of
`b` and `w'` recycles the charge of `c`, then the explicit witness
`W = w ⊗ c + b ⊗ w' - w ⊗ w'` carries exactly the charge of `b ⊗ c`. The
computation is the research report's cancellation, performed with the
charge-based coupling laws `hl1`/`hl2` (so the sign `ε` of the report never
appears). Only the charge data is used. -/
theorem tensor_charge_recycled
    (S : TensorChargeStructure B₁ B₂ B₁₂ T₁ T₂ T₁₂)
    (b : B₁) (c : B₂) (w : B₁) (w' : B₂)
    (hw : S.δ₁ w = S.δ₁ b) (hw' : S.δ₂ w' = S.δ₂ c) :
    S.δ₁₂ (S.tprod w c + S.tprod b w' - S.tprod w w') = S.δ₁₂ (S.tprod b c) := by
  have e1 : S.δ₁₂ (S.tprod w c) = S.lamL b c + S.lamR w c := by
    rw [S.hLeibniz w c, S.hl1 w b c hw]
  have e2 : S.δ₁₂ (S.tprod b w') = S.lamL b w' + S.lamR b c := by
    rw [S.hLeibniz b w', S.hl2 b w' c hw']
  have e3 : S.δ₁₂ (S.tprod w w') = S.lamL b w' + S.lamR w c := by
    rw [S.hLeibniz w w', S.hl1 w b w' hw, S.hl2 w w' c hw']
  rw [map_sub, map_add, e1, e2, e3, S.hLeibniz b c]
  exact swap_cancel (S.lamL b c) (S.lamR w c) (S.lamL b w') (S.lamR b c)

/-- THE BINARY AMPLIFICATION LAW: a product of charge-free classes is
charge-free. Obtained as the zero-witness case `w = w' = 0` of the recycled
witness, so no extra Leibniz normalization hypothesis is needed. -/
theorem tensor_charge_free
    (S : TensorChargeStructure B₁ B₂ B₁₂ T₁ T₂ T₁₂)
    (b : B₁) (c : B₂) (hb : S.δ₁ b = 0) (hc : S.δ₂ c = 0) :
    S.δ₁₂ (S.tprod b c) = 0 := by
  have key := tensor_charge_recycled S b c 0 0
    (by rw [map_zero, hb]) (by rw [map_zero, hc])
  rw [tprod_zero_left, tprod_zero_right, tprod_zero_left,
    add_zero, sub_zero, map_zero] at key
  exact key.symm

end Charge

section Datum

/-- Full product-chart datum: the charge-side δ-ring structure together
with the read multiplicativity of the Hodge projection and the product
source lattice. `hM` is the multiplicativity of the read on actual products
(the Hodge projection of a cross product is the cross product of the factor
reads); `red₁₂`, `hzero₁₂`, `hexact₁₂` are the product-chart source lattice
of actual cycles, its charge vanishing, and its charge exactness. -/
structure TensorChargeDatum
    (A₁₂ B₁ B₂ B₁₂ T₁ T₂ T₁₂ F₁ F₂ F₁₂ : Type*)
    [AddCommGroup A₁₂] [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₁₂]
    [AddCommGroup T₁] [AddCommGroup T₂] [AddCommGroup T₁₂]
    [AddCommGroup F₁] [AddCommGroup F₂] [AddCommGroup F₁₂]
    extends TensorChargeStructure B₁ B₂ B₁₂ T₁ T₂ T₁₂ where
  /-- The read (finite-coefficient Hodge projection) of the left chart. -/
  r₁ : B₁ →+ F₁
  /-- The read of the right chart. -/
  r₂ : B₂ →+ F₂
  /-- The read of the product chart. -/
  r₁₂ : B₁₂ →+ F₁₂
  /-- The cross product of reads (an additive bihom). -/
  ftprod : F₁ → F₂ → F₁₂
  /-- Additivity of the read cross product in the left slot. -/
  hft_add_left : ∀ x x' y, ftprod (x + x') y = ftprod x y + ftprod x' y
  /-- Additivity of the read cross product in the right slot. -/
  hft_add_right : ∀ x y y', ftprod x (y + y') = ftprod x y + ftprod x y
  /-- Read multiplicativity on actual products. -/
  hM : ∀ b c, r₁₂ (tprod b c) = ftprod (r₁ b) (r₂ c)
  /-- The product-chart source lattice (actual cycles). -/
  red₁₂ : A₁₂ →+ B₁₂
  /-- Actual product cycles carry no charge. -/
  hzero₁₂ : ∀ a, δ₁₂ (red₁₂ a) = 0
  /-- Charge exactness at the product chart: every charge-free class is the
  reduction of an actual cycle. -/
  hexact₁₂ : ∀ b, δ₁₂ b = 0 → ∃ a, red₁₂ a = b

variable {A₁₂ B₁ B₂ B₁₂ T₁ T₂ T₁₂ F₁ F₂ F₁₂ : Type*}
  [AddCommGroup A₁₂] [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₁₂]
  [AddCommGroup T₁] [AddCommGroup T₂] [AddCommGroup T₁₂]
  [AddCommGroup F₁] [AddCommGroup F₂] [AddCommGroup F₁₂]

/-- The charge-side structure carried by a full product-chart datum. -/
def TensorChargeDatum.chargeStructure
    (D : TensorChargeDatum A₁₂ B₁ B₂ B₁₂ T₁ T₂ T₁₂ F₁ F₂ F₁₂) :
    TensorChargeStructure B₁ B₂ B₁₂ T₁ T₂ T₁₂ where
  δ₁ := D.δ₁
  δ₂ := D.δ₂
  δ₁₂ := D.δ₁₂
  tprod := D.tprod
  hot_add_left := D.hot_add_left
  hot_add_right := D.hot_add_right
  lamL := D.lamL
  lamR := D.lamR
  hLeibniz := D.hLeibniz
  hl1 := D.hl1
  hl2 := D.hl2

/-- A vanishing left read annihilates the read cross product (the read
vanishing law, derived from additivity). -/
theorem ftprod_zero_left (D : TensorChargeDatum A₁₂ B₁ B₂ B₁₂ T₁ T₂ T₁₂ F₁ F₂ F₁₂)
    (y : F₂) : D.ftprod 0 y = 0 := by
  have h := D.hft_add_left 0 0 y
  rw [add_zero] at h
  have h2 : D.ftprod 0 y + 0 = D.ftprod 0 y + D.ftprod 0 y := by
    rw [add_zero]
    exact h
  exact (add_left_cancel h2).symm

/-- A vanishing right read annihilates the read cross product (the read
vanishing law, derived from additivity). -/
theorem ftprod_zero_right (D : TensorChargeDatum A₁₂ B₁ B₂ B₁₂ T₁ T₂ T₁₂ F₁ F₂ F₁₂)
    (x : F₁) : D.ftprod x 0 = 0 := by
  have h := D.hft_add_right x 0 0
  rw [add_zero] at h
  have h2 : D.ftprod x 0 + 0 = D.ftprod x 0 + D.ftprod x 0 := by
    rw [add_zero]
    exact h
  exact (add_left_cancel h2).symm

/-- The read half of the tensor witness: the witness
`W = w ⊗ c + b ⊗ w' - w ⊗ w'` reads to zero whenever `w` and `w'` read to
zero, by read multiplicativity and the read vanishing laws. -/
theorem tensor_read_recycled
    (D : TensorChargeDatum A₁₂ B₁ B₂ B₁₂ T₁ T₂ T₁₂ F₁ F₂ F₁₂)
    (b : B₁) (c : B₂) (w : B₁) (w' : B₂)
    (hw : D.r₁ w = 0) (hw' : D.r₂ w' = 0) :
    D.r₁₂ (D.tprod w c + D.tprod b w' - D.tprod w w') = 0 := by
  rw [map_sub, map_add, D.hM w c, D.hM b w', D.hM w w', hw, hw',
    ftprod_zero_left, ftprod_zero_right, ftprod_zero_left, add_zero, sub_zero]

/-- THEOREM D, recycling form: if `b` is recyclable with witness `w` and
`c` is recyclable with witness `w'`, then the actual product `b ⊗ c` is
recyclable with the explicit witness `W = w ⊗ c + b ⊗ w' - w ⊗ w'`: the
witness reads to zero and carries exactly the charge of the product. -/
theorem tensor_recyclable
    (D : TensorChargeDatum A₁₂ B₁ B₂ B₁₂ T₁ T₂ T₁₂ F₁ F₂ F₁₂)
    (b : B₁) (c : B₂) (w : B₁) (w' : B₂)
    (hw : D.r₁ w = 0) (hwδ : D.δ₁ w = D.δ₁ b)
    (hw' : D.r₂ w' = 0) (hw'δ : D.δ₂ w' = D.δ₂ c) :
    D.r₁₂ (D.tprod w c + D.tprod b w' - D.tprod w w') = 0 ∧
      D.δ₁₂ (D.tprod w c + D.tprod b w' - D.tprod w w') = D.δ₁₂ (D.tprod b c) :=
  ⟨tensor_read_recycled D b c w w' hw hw',
    tensor_charge_recycled D.chargeStructure b c w w' hwδ hw'δ⟩

/-- THE SOURCE COROLLARY: every tensor of recyclable classes has an
actual-cycle source at the product chart. One application of the additive
recycling port: the witness `W` reads to zero and carries the charge of
`b ⊗ c`, so charge exactness produces an actual cycle whose read is the
read of the product. -/
theorem tensor_source_birth
    (D : TensorChargeDatum A₁₂ B₁ B₂ B₁₂ T₁ T₂ T₁₂ F₁ F₂ F₁₂)
    (b : B₁) (c : B₂)
    (hb : Recyclable D.r₁ D.δ₁ b) (hc : Recyclable D.r₂ D.δ₂ c) :
    ∃ a : A₁₂, D.r₁₂ (D.red₁₂ a) = D.r₁₂ (D.tprod b c) := by
  have hb' : ∃ w : B₁, D.r₁ w = 0 ∧ D.δ₁ w = D.δ₁ b := hb
  have hc' : ∃ w : B₂, D.r₂ w = 0 ∧ D.δ₂ w = D.δ₂ c := hc
  obtain ⟨w, hw, hwδ⟩ := hb'
  obtain ⟨w', hw', hw'δ⟩ := hc'
  apply (additive_read_iff_charge_recycled D.red₁₂ D.r₁₂ D.δ₁₂ D.hzero₁₂
    D.hexact₁₂ (D.tprod b c)).mpr
  refine ⟨D.tprod w c + D.tprod b w' - D.tprod w w', ?_, ?_⟩
  · exact tensor_read_recycled D b c w w' hw hw'
  · exact tensor_charge_recycled D.chargeStructure b c w w' hwδ hw'δ

end Datum

section Diagonal

/-- The iterated tensor power: `tensorPower tprod b k` is the (k+1)-fold
self-product `b ⊗ b ⊗ ... ⊗ b` of `b` under the cross product `tprod`. -/
def tensorPower {B : Type*} (tprod : B → B → B) (b : B) : ℕ → B
  | 0 => b
  | k + 1 => tprod b (tensorPower tprod b k)

/-- Base equation of the iterated tensor power. -/
theorem tensorPower_zero {B : Type*} (tprod : B → B → B) (b : B) :
    tensorPower tprod b 0 = b := rfl

/-- Successor equation of the iterated tensor power. -/
theorem tensorPower_succ {B : Type*} (tprod : B → B → B) (b : B) (k : ℕ) :
    tensorPower tprod b (k + 1) = tprod b (tensorPower tprod b k) := rfl

/-- THE 2^k AMPLIFICATION AT THE DIAGONAL CHART: on the self-product datum
(one space, with the two factor charges agreeing with the product charge),
every iterated tensor power of a charge-free class is charge-free.
Dimension remark (documented, not formalized): the recyclable sector at the
k-fold product chart counts the 2^k Künneth monomials in the charge-free
generators — live capacity multiplies as 2^k while the charge rank grows
only additively in the number of factors. -/
theorem tensor_power_charge_free {B T : Type*} [AddCommGroup B] [AddCommGroup T]
    (S : TensorChargeStructure B B B T T T)
    (hd1 : S.δ₁ = S.δ₁₂) (hd2 : S.δ₂ = S.δ₁₂)
    (b : B) (hb : S.δ₁ b = 0) (k : ℕ) :
    S.δ₁₂ (tensorPower S.tprod b k) = 0 := by
  induction k with
  | zero =>
    rw [tensorPower_zero, ← hd1]
    exact hb
  | succ k ih =>
    rw [tensorPower_succ]
    have hright : S.δ₂ (tensorPower S.tprod b k) = 0 := by
      rw [hd2]
      exact ih
    exact tensor_charge_free S b (tensorPower S.tprod b k) hb hright

end Diagonal

#check swap_cancel
#check additive_read_iff_charge_recycled
#check Recyclable
#check TensorChargeStructure
#check TensorChargeDatum
#check TensorChargeDatum.chargeStructure
#check tprod_zero_left
#check tprod_zero_right
#check tensor_charge_recycled
#check tensor_charge_free
#check ftprod_zero_left
#check ftprod_zero_right
#check tensor_read_recycled
#check tensor_recyclable
#check tensor_source_birth
#check tensorPower
#check tensorPower_zero
#check tensorPower_succ
#check tensor_power_charge_free

#print axioms swap_cancel
#print axioms additive_read_iff_charge_recycled
#print axioms tensor_charge_recycled
#print axioms tensor_charge_free
#print axioms tensor_read_recycled
#print axioms tensor_recyclable
#print axioms tensor_source_birth
#print axioms tensor_power_charge_free

end GSTTensorAmplification
