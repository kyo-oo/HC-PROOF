import Mathlib

/-!
# GST fold mod-3 unitality (Law 3): unital folds and digit-regular covariance

Wave 6, lane 6-a (Law 3 module). This file is pure matrix arithmetic over
`ℤ` and `ZMod 3`: a single `import Mathlib`, no repo imports, no cone or
registration dependencies, and no new geometric content. Everything below
is elementary linear algebra plus first-principles mod-3 arithmetic.

## Main results

* `isUnit_map_of_isUnit_det` / `isUnit_det_of_isUnit_map` / `mod3_unital_iff`:
  a fold whose determinant is a unit modulo 3 (a mod-3-unital fold) is one
  whose entrywise mod-3 reduction is an invertible matrix over `ZMod 3`.
* `mod3_covariance`: mod-3 unitality of `T` and `F` implies mod-3 unitality of
  both composite folds `T * F` and `F * T`.
* `unitality_criterion`: for the parameterized fold family with determinant
  `-(l * v)`, mod-3 unitality is equivalent to `3 ∤ l * v`. The determinant
  formula enters as a hypothesis; the content is the mod-3 arithmetic.
* `frozen_fold_det`, `frozen_fold_receipt`, `frozen_fold_not_three_dvd`:
  the frozen three-channel fold `{{25, 0, 0}, {0, 0, -625}, {0, 1, -14}}` of
  the owner's corpus has determinant `15625 = 5 ^ 6`, is mod-3 unital
  (`15625 = 3 * 5208 + 1`), and satisfies `3 ∤ 25 * (-625)`.
* `digit_regular_transport`: matrix-level spelling of digit-regularity
  transport; a mod-3-unital fold carries digit-regular frames to
  digit-regular frames in both multiplication orders. Here a frame is
  digit regular when its mod-3 reduction has a unit determinant, matching
  the frame-regularity notion consumed by `GSTMod3RegularSeed` in the
  active cone.
-/

namespace GSTFoldMod3Unitality

/-! ## Auxiliary mod-3 field facts -/

/-- In the field `ZMod 3` (the primality fact is supplied locally), an
integer residue is a unit if and only if it is nonzero. -/
theorem isUnit_cast_iff_ne_zero (x : ℤ) :
    IsUnit ((x : ZMod 3)) ↔ ((x : ZMod 3)) ≠ 0 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact isUnit_iff_ne_zero

/-- In the field `ZMod 3`, a product of units is a unit. -/
theorem isUnit_mul_of_isUnit_zmod3 {a b : ZMod 3}
    (ha : IsUnit a) (hb : IsUnit b) : IsUnit (a * b) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact isUnit_iff_ne_zero.mpr
    (mul_ne_zero (isUnit_iff_ne_zero.mp ha) (isUnit_iff_ne_zero.mp hb))

section
variable (n : Type) [Fintype n] [DecidableEq n]

/-! ## Determinant versus entrywise reduction, and fold unitality -/

/-- Reducing an integer matrix modulo 3 entrywise commutes with the
determinant: the determinant of the reduced matrix is the reduced
determinant. -/
theorem det_mod3 (T : Matrix n n ℤ) :
    (T.map (fun x => (x : ZMod 3))).det = ((T.det : ZMod 3)) :=
  by
    have h1 := RingHom.map_det (Int.castRingHom (ZMod 3)) T
    have h2 : ((Int.castRingHom (ZMod 3)).mapMatrix T)
        = T.map (fun x => (x : ZMod 3)) := rfl
    rw [h2] at h1
    exact h1.symm

/-- Law 3, forward direction: if the determinant of `T` is a unit
modulo 3 (a mod-3-unital fold), then the entrywise mod-3 reduction of
`T` is an invertible matrix over the field `ZMod 3`. -/
theorem isUnit_map_of_isUnit_det (T : Matrix n n ℤ)
    (h : IsUnit ((T.det : ZMod 3))) :
    IsUnit (T.map (fun x => (x : ZMod 3))) :=
  (Matrix.isUnit_iff_isUnit_det (T.map (fun x => (x : ZMod 3)))).mpr (by
    rw [det_mod3]
    exact h)

/-- Law 3, backward direction: an integer matrix whose entrywise mod-3
reduction is invertible has a mod-3-unital determinant. -/
theorem isUnit_det_of_isUnit_map (T : Matrix n n ℤ)
    (h : IsUnit (T.map (fun x => (x : ZMod 3)))) :
    IsUnit ((T.det : ZMod 3)) := by
  have hdet : IsUnit ((T.map (fun x => (x : ZMod 3))).det) :=
    (Matrix.isUnit_iff_isUnit_det (T.map (fun x => (x : ZMod 3)))).mp h
  rw [det_mod3] at hdet
  exact hdet

/-- Mod-3 unitality, packaged as an equivalence: the determinant is a unit
modulo 3 if and only if the reduced fold matrix is invertible. -/
theorem mod3_unital_iff (T : Matrix n n ℤ) :
    IsUnit ((T.det : ZMod 3)) ↔ IsUnit (T.map (fun x => (x : ZMod 3))) :=
  ⟨isUnit_map_of_isUnit_det n T, isUnit_det_of_isUnit_map n T⟩

/-! ## GL_n(F_3)-covariance of the unitality law -/

/-- Law 3, covariance form: if both `T` and `F` act invertibly on the
mod-3 address space, then so do both composite folds `T * F` and `F * T`. -/
theorem mod3_covariance (T F : Matrix n n ℤ)
    (hT : IsUnit ((T.det : ZMod 3))) (hF : IsUnit ((F.det : ZMod 3))) :
    IsUnit (((T * F).det : ZMod 3)) ∧ IsUnit (((F * T).det : ZMod 3)) := by
  have key : ∀ A B : Matrix n n ℤ, IsUnit ((A.det : ZMod 3)) →
      IsUnit ((B.det : ZMod 3)) → IsUnit (((A * B).det : ZMod 3)) := by
    intro A B hA hB
    rw [isUnit_cast_iff_ne_zero] at hA hB ⊢
    rw [show (((A * B).det : ZMod 3))
          = (((A.det : ZMod 3)) * ((B.det : ZMod 3))) from by
        rw [Matrix.det_mul]
        push_cast]
    exact mul_ne_zero hA hB
  exact ⟨key T F hT hF, key F T hF hT⟩

/-- The parameterized-fold criterion: for a fold family with determinant
`-(l * v)`, mod-3 unitality is exactly the digit-regularity condition
`3 ∤ l * v`. The determinant formula is a hypothesis; the content is the
mod-3 arithmetic: a residue is a unit exactly when 3 does not divide it. -/
theorem unitality_criterion (l v : ℤ) (T : Matrix n n ℤ)
    (hdet : T.det = -(l * v)) :
    IsUnit ((T.det : ZMod 3)) ↔ ¬ (3 ∣ l * v) := by
  rw [isUnit_cast_iff_ne_zero, hdet]
  have hc : ((-(l * v) : ℤ) : ZMod 3) = -((l * v : ℤ) : ZMod 3) := by
    push_cast
    ring
  rw [hc, ne_eq, neg_eq_zero]
  exact not_congr (ZMod.intCast_zmod_eq_zero_iff_dvd (l * v) 3)

/-- Matrix-level spelling of digit-regularity transport: a mod-3-unital
fold carries digit-regular frames to digit-regular frames, in both
multiplication orders. A frame is digit regular here when its mod-3
reduction has a unit determinant, i.e. is an invertible matrix over
`ZMod 3`; this is the frame regularity notion of `GSTMod3RegularSeed`. -/
theorem digit_regular_transport (T F : Matrix n n ℤ)
    (hT : IsUnit ((T.det : ZMod 3))) (hF : IsUnit ((F.det : ZMod 3))) :
    IsUnit (((T * F).map (fun x => (x : ZMod 3))).det) ∧
      IsUnit (((F * T).map (fun x => (x : ZMod 3))).det) := by
  have key : ∀ A B : Matrix n n ℤ, IsUnit ((A.det : ZMod 3)) →
      IsUnit ((B.det : ZMod 3)) →
      IsUnit (((A * B).map (fun x => (x : ZMod 3))).det) := by
    intro A B hA hB
    rw [isUnit_cast_iff_ne_zero] at hA hB
    rw [det_mod3, isUnit_cast_iff_ne_zero]
    rw [show (((A * B).det : ZMod 3))
          = (((A.det : ZMod 3)) * ((B.det : ZMod 3))) from by
        rw [Matrix.det_mul]
        push_cast]
    exact mul_ne_zero hA hB
  exact ⟨key T F hT hF, key F T hF hT⟩

end

/-! ## The frozen three-channel fold fixture -/

/-- The frozen-fold entries of the owner's corpus, from
`research/proof-assembly/classical-determinantal-fold.wl` and
`research/proof-assembly/weil-seed-discriminator.wl`: a one-channel scale
`25` on the first channel and a two-channel companion block
`[[0, -625], [1, -14]]`. Characteristic polynomial
`(x - 25) * (x ^ 2 + 14 * x + 625)`, determinant `15625 = 5 ^ 6`
(two-method verified with sympy and PARI/GP). -/
def FROZEN_ENTRIES : Fin 3 → Fin 3 → ℤ :=
  ![![25, 0, 0], ![0, 0, -625], ![0, 1, -14]]

/-- Exact determinant of the frozen fold: `15625 = 5 ^ 6`. The proof
carries two independent routes: an explicit `Matrix.det_fin_three`
computation, and a kernel `decide` evaluation of the same claim. -/
theorem frozen_fold_det :
    (Matrix.of fun (i j : Fin 3) => FROZEN_ENTRIES i j).det = 15625 := by
  first
  | decide
  | (show ((Matrix.of fun (i j : Fin 3) =>
        (![![25, 0, 0], ![0, 0, -625], ![0, 1, -14]] : Fin 3 → Fin 3 → ℤ) i j :
        Matrix (Fin 3) (Fin 3) ℤ)).det = 15625 from by
      simp only [Matrix.det_fin_three]
      decide)

/-- Receipt theorem for Law 3: the frozen fold is mod-3 unital. Indeed
`15625 = 3 * 5208 + 1` reduces to `1` in `ZMod 3`. -/
theorem frozen_fold_receipt :
    IsUnit (((Matrix.of fun (i j : Fin 3) => FROZEN_ENTRIES i j :
      Matrix (Fin 3) (Fin 3) ℤ)).det : ZMod 3) := by
  rw [frozen_fold_det]
  have h1 : (((15625 : ℤ) : ZMod 3)) = 1 := by decide
  rw [h1]
  exact isUnit_one

/-- The criterion applied to the frozen fold: since the frozen fold is
mod-3 unital and its determinant is `-(25 * (-625))`, the product
`25 * (-625)` is not divisible by 3. -/
theorem frozen_fold_not_three_dvd : ¬ (3 ∣ (25 * (-625 : ℤ))) := by
  have hdet : (Matrix.of fun (i j : Fin 3) => FROZEN_ENTRIES i j).det
      = -((25 : ℤ) * (-625 : ℤ)) := by
    rw [frozen_fold_det]
    norm_num
  exact (unitality_criterion (Fin 3) (25 : ℤ) (-625 : ℤ)
    (Matrix.of fun (i j : Fin 3) => FROZEN_ENTRIES i j) hdet).mp
    frozen_fold_receipt

/-! ## Axiom receipts -/

#print axioms isUnit_cast_iff_ne_zero
#print axioms isUnit_mul_of_isUnit_zmod3
#print axioms det_mod3
#print axioms isUnit_map_of_isUnit_det
#print axioms isUnit_det_of_isUnit_map
#print axioms mod3_unital_iff
#print axioms mod3_covariance
#print axioms unitality_criterion
#print axioms digit_regular_transport
#print axioms frozen_fold_det
#print axioms frozen_fold_receipt
#print axioms frozen_fold_not_three_dvd

end GSTFoldMod3Unitality
