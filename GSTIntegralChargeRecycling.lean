import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# GST integral charge recycling over the correct coefficient layers (DEFECT 1 repair)

## The defect being repaired

The corpus's charge-recycling laws (`GSTOwnerBottSupportLanding.lean`, section
`ChargeRecycling`, lines 438-544) are typed over a field `K` with
`[Module K B] [Module K F] [Module K T]`; in the application these are rational
vector spaces. That typing destroys the obstruction it is meant to carry. The
geometric read space is `B = H_Z^k(X, F_ell)`, annihilated by `ell`, and the
Bockstein charge lands in the `ell`-torsion group `T = H_Z^{k+1}(X, Z)[ell]`
(`research/proof-assembly/owner-bott-support/charge-recycling.md`, lines 15-27).
A nonzero element killed by `ell` cannot exist in a `ℚ`-vector space: under the
rational typing every charge is zero and the recycling theory is vacuous
(this is `rational_typing_trivializes` below). The corpus proofs never used the
`ℚ`-structure, so every law is restated here over the layers where the
obstruction actually lives.

## Layer doctrine (which theorem lives in which layer)

1. **Integral layer** (`AddCommGroup` only, additive homomorphisms, no scalar
   ring at all): `ker_delta_eq_range_red`, `integral_read_iff_charge_recycled`,
   `charge_kernel_has_integral_reads`, `full_integral_read_iff_recycling`,
   `canonical_obstruction_kernel_additive`. These are the exact additive ports
   of `GSTOwnerBottSupportLanding.lean:447-460, 465-472, 488-501, 506-530`.
2. **Finite-coefficient layer** (`ZMod ell`, `ell` prime): the canonical
   `F_ell`-vector-space structure on an `ell`-torsion additive group is
   Mathlib's `AddCommGroup.zmodModule` (`Mathlib/Algebra/Module/ZMod.lean`).
   `zmod_smul_eq_intCast` shows that every `Module (ZMod ell) B` structure on an
   additive group acts through `ℤ` (`x • b = (ZMod.cast x : ℤ) • b`), so the
   structure is canonical; `zmod_smul_eq_val_smul` identifies it with
   multiplication by the representative `x.val`. Additive maps between
   `ell`-torsion groups are automatically `F_ell`-linear
   (`additive_map_zmod_linear`, `exists_zmod_linear_map_coe`) and kernels
   inherit the `F_ell`-structure (`ker_has_zmod_structure`).
3. **Torsion-charge layer**: `zmod_module_is_torsion` records that any
   `ZMod ell`-module is `ell`-torsion: the charge group `T` carries its
   obstruction in torsion, never rationally. `integral_layer_nonvacuous`
   exhibits a nonzero `ell`-torsion group (`ZMod ell`), which is exactly what
   the rational typing forbids.
4. **Recycling in characteristic `ell`**: `canonical_charge_kernel` is proved
   over an arbitrary commutative ring (the corpus proof is ring-agnostic), so it
   instantiates at `K = ℤ` (`canonical_charge_kernel_integral`, the integral
   layer with the canonical `Module ℤ` structure `AddCommGroup.toIntModule`)
   and at `K = ZMod ell` (the finite-coefficient layer). The exact loss formula
   `canonical_charge_rank` and the rank bound `charge_kernel_finrank` live over
   the `F_ell`-vector spaces `F` and `T`.

No theorem in this module places a `Module ℚ` structure on the charge-carrying
space. The only `Module ℚ` hypothesis in the file occurs in
`rational_typing_trivializes`, the documented DEFECT-1 remark, which proves that
the rational typing is degenerate: a `ℚ`-vector space annihilated by a nonzero
integer is trivial.

## Mathlib (v4.33.0-rc2) facts used, all verified in source

- `AddCommGroup.toIntModule : Module ℤ M` (`Mathlib/Algebra/Module/NatInt.lean`),
  the canonical integral structure synthesized for every `AddCommGroup`.
- `Int.cast_smul_eq_zsmul`, `Nat.cast_smul_eq_nsmul` (`Mathlib/Algebra/Module/NatInt.lean`).
- `AddCommGroup.zmodModule` (the canonical `Module (ZMod n)` on an `n`-torsion group),
  `ZMod.map_smul`, `AddMonoidHom.toZModLinearMap` (`Mathlib/Algebra/Module/ZMod.lean`).
- `ZMod.intCast_zmod_cast`, `ZMod.cast_eq_val`, `ZModModule.char_nsmul_eq_zero`,
  `ZMod.one_eq_zero_iff`, `ZMod.nontrivial` (`Mathlib/Data/ZMod/Basic.lean`).
- `Field (ZMod p)` under `[Fact p.Prime]` (`Mathlib/Algebra/Field/ZMod.lean`).
- `Nat.Prime.one_lt'` (`Mathlib/Data/Nat/Prime/Defs.lean`) supplies `Nontrivial (ZMod ell)`
  and hence `StrongRankCondition (ZMod ell)` for `Module.finrank`.
- `Nat.cast_ne_zero` (`Mathlib/Algebra/CharZero/Defs.lean`),
  `inv_mul_cancel₀` (`Mathlib/Algebra/GroupWithZero/NeZero.lean`).
- `MonoidHom.ker`/`mem_ker` and their additive mirrors, `AddMonoidHom.range`
  (`Mathlib/Algebra/Group/Subgroup/Ker.lean`), `Subgroup.map`/`mem_map`
  (`Mathlib/Algebra/Group/Subgroup/Map.lean`).
- `LinearMap.finrank_range_add_finrank_ker`
  (`Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean`),
  `Submodule.finrank_le` (`Mathlib/LinearAlgebra/Dimension/Constructions.lean`).
-/

noncomputable section
namespace GSTIntegralChargeRecycling

/-! ## 1. The integral layer: additive charge recycling -/

section IntegralLayer

variable {A B F T : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup F] [AddCommGroup T]

/-- Coefficient exactness in the integral layer: the image of the integral
support read `red : A →+ B` is exactly the kernel of the torsion Bockstein
`delta : B →+ T`, expressed through the two hypotheses the corpus uses
(`hzero`, `hexact`). Purely additive group algebra. -/
theorem ker_delta_eq_range_red (red : A →+ B) (delta : B →+ T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b) :
    delta.ker = AddMonoidHom.range red := by
  ext b
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · exact hexact b
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact hzero a

/-- Additive port of `GSTOwnerBottSupportLanding.integral_read_iff_charge_recycled`
(lines 447-460), over integral groups only. A modular read `r b` is realized by
an integral support witness `a` iff some read-invisible class `w` carries the
same Bockstein charge as `b`. The corpus proof is reproduced verbatim; it only
uses `map_sub`, `sub_self`, `sub_zero`. -/
theorem integral_read_iff_charge_recycled
    (red : A →+ B) (r : B →+ F) (delta : B →+ T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (b : B) :
    (∃ a, r (red a) = r b) ↔ ∃ w : B, r w = 0 ∧ delta w = delta b := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨b-red a,?_,?_⟩
    · rw [map_sub,ha,sub_self]
    · rw [map_sub,hzero,sub_zero]
  · rintro ⟨w,hw,hd⟩
    obtain ⟨a,ha⟩ := hexact (b-w) (by rw [map_sub,hd,sub_self])
    exact ⟨a,by rw [ha,map_sub,hw,sub_zero]⟩

/-- Additive port of `GSTOwnerBottSupportLanding.charge_kernel_has_integral_reads`
(lines 465-472). A common support with a modular section `s : F →+ B` has an
integral read for every read letter in the kernel of the composed charge map
`delta.comp s`. -/
theorem charge_kernel_has_integral_reads
    (red : A →+ B) (r : B →+ F) (delta : B →+ T) (s : F →+ B)
    (hsection : ∀ x, r (s x) = x)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b) :
    ∀ x ∈ (delta.comp s).ker, ∃ a, r (red a) = x := by
  intro x hx
  obtain ⟨a,ha⟩ := hexact (s x) (AddMonoidHom.mem_ker.mp hx)
  exact ⟨a,by rw [ha,hsection]⟩

/-- Additive port of `GSTOwnerBottSupportLanding.full_integral_read_iff_recycling`
(lines 488-501). Full integral read surjectivity is equivalent to charge
recycling for every support class when the modular reading `r` is surjective. -/
theorem full_integral_read_iff_recycling
    (red : A →+ B) (r : B →+ F) (delta : B →+ T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (hr : Function.Surjective r) :
    Function.Surjective (fun a => r (red a)) ↔
      ∀ b : B, ∃ w : B, r w = 0 ∧ delta w = delta b := by
  constructor
  · intro h b
    exact (integral_read_iff_charge_recycled red r delta hzero hexact b).mp (h (r b))
  · intro h x
    obtain ⟨b,hb⟩ := hr x
    obtain ⟨a,ha⟩ := (integral_read_iff_charge_recycled red r delta hzero hexact b).mpr (h b)
    exact ⟨a,ha.trans hb⟩

/-- Additive port of `GSTOwnerBottSupportLanding.canonical_charge_kernel`
(lines 506-530), unfolded so that no quotient language is needed. The canonical
obstruction map is `x ↦ [delta (s x)]` in `T / (delta (ker r))`; its kernel is
the complete uncharged read space `r (ker delta)`. Membership in the kernel
means precisely that the charge of the section lift is a recyclable charge
(`delta (s x) ∈ AddSubgroup.map delta r.ker`), and this holds iff `x` has an
uncharged lift `w` (`r w = x` and `delta w = 0`). -/
theorem canonical_obstruction_kernel_additive
    (r : B →+ F) (delta : B →+ T) (s : F →+ B) (hs : ∀ x, r (s x) = x) (x : F) :
    delta (s x) ∈ AddSubgroup.map delta r.ker ↔ ∃ w : B, r w = x ∧ delta w = 0 := by
  constructor
  · intro hx
    obtain ⟨w,hw,he⟩ := AddSubgroup.mem_map.mp hx
    refine ⟨s x - w,?_,?_⟩
    · rw [map_sub,hs,AddMonoidHom.mem_ker.mp hw,sub_zero]
    · rw [map_sub,he,sub_self]
  · rintro ⟨w,hw,hd⟩
    refine AddSubgroup.mem_map.mpr ⟨s x - w,?_,?_⟩
    · rw [AddMonoidHom.mem_ker,map_sub,hs,hw,sub_self]
    · rw [map_sub,hd,sub_zero]

end IntegralLayer

/-! ## 2. The finite-coefficient layer: `F_ell`-structures on `ell`-torsion groups -/

section FiniteCoefficientLayer

variable {ell : ℕ} [Fact ell.Prime]

/-- The canonical scalar action. On ANY `Module (ZMod ell)` structure over an
additive group the scalar `x : ZMod ell` acts as integer multiplication by its
integer representative: `x • b = (ZMod.cast x : ℤ) • b`. Hence all such
structures coincide and equal the canonical one; no rational (or any
characteristic zero) scalar action can be present. Proof: `ZMod.intCast_zmod_cast`
and `Int.cast_smul_eq_zsmul`. -/
theorem zmod_smul_eq_intCast {B : Type*} [AddCommGroup B] [Module (ZMod ell) B]
    (x : ZMod ell) (b : B) : x • b = (ZMod.cast x : ℤ) • b := by
  calc x • b = ((ZMod.cast x : ℤ) : ZMod ell) • b := by rw [ZMod.intCast_zmod_cast x]
    _ = (ZMod.cast x : ℤ) • b := Int.cast_smul_eq_zsmul ..

/-- The canonical scalar action in terms of the representative: for the
prime `ell`, `x • b = (x.val : ℤ) • b`, so scalar multiplication is integer
multiplication by the residue representative (`ZMod.cast_eq_val`). -/
theorem zmod_smul_eq_val_smul {B : Type*} [AddCommGroup B] [Module (ZMod ell) B]
    (x : ZMod ell) (b : B) : x • b = (x.val : ℤ) • b := by
  have hp : ell.Prime := Fact.out
  have : NeZero ell := ⟨hp.ne_zero⟩
  rw [zmod_smul_eq_intCast, ZMod.cast_eq_val]

/-- Existence of the canonical `F_ell`-vector-space structure on an additive
group annihilated by `ell` (Mathlib `AddCommGroup.zmodModule`). At an
application site write `haveI : Module (ZMod ell) B := AddCommGroup.zmodModule hB`
and every theorem of this section applies. -/
theorem canonical_zmodModule_exists {B : Type*} [AddCommGroup B]
    (hB : ∀ b : B, ell • b = 0) : Nonempty (Module (ZMod ell) B) :=
  ⟨AddCommGroup.zmodModule hB⟩

/-- Torsion-charge layer: every `ZMod ell`-module is annihilated by `ell`
(Mathlib `ZModModule.char_nsmul_eq_zero`). In particular the charge group `T`
carries its obstruction as genuine `ell`-torsion. -/
theorem zmod_module_is_torsion {B : Type*} [AddCommGroup B] [Module (ZMod ell) B]
    (b : B) : ell • b = 0 :=
  ZModModule.char_nsmul_eq_zero ell b

/-- Additive maps between `ell`-torsion groups are `F_ell`-linear for the
canonical structures (Mathlib `ZMod.map_smul`): for `f : B →+ F` and any
`x : ZMod ell`, `f (x • b) = x • f b`. -/
theorem additive_map_zmod_linear {B F : Type*} [AddCommGroup B] [AddCommGroup F]
    [Module (ZMod ell) B] [Module (ZMod ell) F] (f : B →+ F) (x : ZMod ell) (b : B) :
    f (x • b) = x • f b :=
  ZMod.map_smul f x b

/-- Every additive map between `ell`-torsion groups IS an `F_ell`-linear map
with the same underlying function (Mathlib `AddMonoidHom.toZModLinearMap`). -/
theorem exists_zmod_linear_map_coe {B F : Type*} [AddCommGroup B] [AddCommGroup F]
    [Module (ZMod ell) B] [Module (ZMod ell) F] (f : B →+ F) :
    ∃ g : B →ₗ[ZMod ell] F, ∀ b, g b = f b :=
  ⟨AddMonoidHom.toZModLinearMap ell f, fun _ => rfl⟩

/-- Kernels of additive maps between `F_ell`-vector spaces carry the induced
`F_ell`-vector-space structure (Mathlib `AddSubgroupClass.instZModModule`), so
`r.ker` and `AddSubgroup.map delta r.ker` of the integral layer are
`F_ell`-subspaces in this layer. -/
theorem ker_has_zmod_structure {B F : Type*} [AddCommGroup B] [AddCommGroup F]
    [Module (ZMod ell) B] [Module (ZMod ell) F] (r : B →+ F) :
    Nonempty (Module (ZMod ell) r.ker) :=
  ⟨inferInstance⟩

/-- The integral/finite-coefficient layer is NOT vacuous: `ZMod ell` is a
nonzero additive group annihilated by `ell`. This is exactly the kind of
obstruction-carrying space that the rational typing forbids
(see `rational_typing_trivializes`). -/
theorem integral_layer_nonvacuous (x : ZMod ell) :
    ell • x = 0 ∧ ¬ Subsingleton (ZMod ell) := by
  refine ⟨ZModModule.char_nsmul_eq_zero ell x, ?_⟩
  have hp : ell.Prime := Fact.out
  have h10 : (1 : ZMod ell) ≠ 0 := by
    intro h
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp h)
  intro hsub
  exact h10 (Subsingleton.elim (1 : ZMod ell) 0)

end FiniteCoefficientLayer

/-! ## 3. Charge recycling over a commutative ring of coefficients -/

section RingRecycling

variable {K B F T : Type*} [CommRing K] [AddCommGroup B] [Module K B]
  [AddCommGroup F] [Module K F] [AddCommGroup T] [Module K T]

/-- Ring-agnostic port of `GSTOwnerBottSupportLanding.canonical_charge_kernel`
(lines 506-530); the corpus proof only uses `LinearMap.mem_ker`, `map_sub`,
`Submodule.mem_map` and `Submodule.Quotient.mk_eq_zero`, none of which needs a
field. The canonical obstruction `omega = (map delta r.ker).mkQ ∘ (delta ∘ s)`
has kernel exactly the complete uncharged read subspace `r (ker delta)`, for any
section `s`. Instantiate at `K = ℤ` (integral layer, next theorem) or at
`K = ZMod ell` (finite-coefficient layer, `canonical_charge_rank`). -/
theorem canonical_charge_kernel
    (r : B →ₗ[K] F) (delta : B →ₗ[K] T) (s : F →ₗ[K] B)
    (hs : ∀ x, r (s x) = x) :
    let D := Submodule.map delta r.ker
    let omega := D.mkQ.comp (delta.comp s)
    omega.ker = Submodule.map r delta.ker := by
  dsimp only
  ext x
  constructor
  · intro hx
    have hzero := LinearMap.mem_ker.mp hx
    change (Submodule.map delta r.ker).mkQ (delta (s x)) = 0 at hzero
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp
      ((Submodule.Quotient.mk_eq_zero _).mp hzero)
    refine Submodule.mem_map.mpr ⟨s x - w,?_,?_⟩
    · rw [LinearMap.mem_ker,map_sub,he,sub_self]
    · rw [map_sub,hs,LinearMap.mem_ker.mp hw,sub_zero]
  · intro hx
    obtain ⟨z,hz,he⟩ := Submodule.mem_map.mp hx
    apply LinearMap.mem_ker.mpr
    change (Submodule.map delta r.ker).mkQ (delta (s x)) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine Submodule.mem_map.mpr ⟨s x-z,?_,?_⟩
    · rw [LinearMap.mem_ker,map_sub,hs,he,sub_self]
    · rw [map_sub,LinearMap.mem_ker.mp hz,sub_zero]

/-- Integral-layer instantiation (`K = ℤ`): the maps are `ℤ`-linear between
integral groups, with the canonical `Module ℤ` structures `AddCommGroup.toIntModule`
synthesized automatically from `AddCommGroup`. Every additive map is such a map
via `AddMonoidHom.toIntLinearMap`, so this covers all additive data. -/
theorem canonical_charge_kernel_integral {B F T : Type*} [AddCommGroup B] [AddCommGroup F]
    [AddCommGroup T] (r : B →ₗ[ℤ] F) (delta : B →ₗ[ℤ] T) (s : F →ₗ[ℤ] B)
    (hs : ∀ x, r (s x) = x) :
    let D := Submodule.map delta r.ker
    let omega := D.mkQ.comp (delta.comp s)
    omega.ker = Submodule.map r delta.ker :=
  canonical_charge_kernel r delta s hs

end RingRecycling

/-! ## 4. Recycling and rank in characteristic `ell` -/

section CharacteristicEllRecycling

variable {ell : ℕ} [Fact ell.Prime] {B F T : Type*} [AddCommGroup B] [Module (ZMod ell) B]
  [AddCommGroup F] [Module (ZMod ell) F] [AddCommGroup T] [Module (ZMod ell) T]

/-- `F_ell`-analog of `GSTOwnerBottSupportLanding.canonical_charge_rank`
(lines 533-542): the exact loss formula over the finite-coefficient vector
spaces. `ZMod ell` is a field for prime `ell` (`Mathlib/Algebra/Field/ZMod.lean`),
and the proof is the corpus proof: rank-nullity
(`LinearMap.finrank_range_add_finrank_ker`) for the canonical obstruction
followed by `canonical_charge_kernel`. Only irrecyclable charges are counted. -/
theorem canonical_charge_rank [FiniteDimensional (ZMod ell) F]
    (r : B →ₗ[ZMod ell] F) (delta : B →ₗ[ZMod ell] T) (s : F →ₗ[ZMod ell] B)
    (hs : ∀ x, r (s x) = x) :
    Module.finrank (ZMod ell) (Submodule.map r delta.ker) +
      Module.finrank (ZMod ell)
        (LinearMap.range ((Submodule.map delta r.ker).mkQ.comp (delta.comp s))) =
      Module.finrank (ZMod ell) F := by
  have hh := ((Submodule.map delta r.ker).mkQ.comp (delta.comp s)).finrank_range_add_finrank_ker
  rw [canonical_charge_kernel r delta s hs] at hh
  omega

/-- `F_ell`-analog of `GSTOwnerBottSupportLanding.charge_kernel_rank`
(lines 477-483): the rank of the uncharged read kernel is at least the
dimension of the read space minus the dimension of the torsion charge space. -/
theorem charge_kernel_finrank [FiniteDimensional (ZMod ell) F] [FiniteDimensional (ZMod ell) T]
    (delta : F →ₗ[ZMod ell] T) :
    Module.finrank (ZMod ell) F - Module.finrank (ZMod ell) T ≤
      Module.finrank (ZMod ell) delta.ker := by
  have h := delta.finrank_range_add_finrank_ker
  have h' := Submodule.finrank_le delta.range
  omega

end CharacteristicEllRecycling

/-! ## 5. DEFECT 1 remark: the rational typing is degenerate -/

/-- DEFECT 1. If the read space `B` were a `ℚ`-vector space, the
finite-coefficient annihilation `ell • b = 0` (which holds for
`B = H_Z^k(X, F_ell)`) with `ell ≠ 0` would force every `b` to vanish. Hence
a `Module ℚ` typing of the charge-carrying space makes the recycling theory
trivial, which is why this module never rationalizes that space. -/
theorem rational_typing_trivializes {B : Type*} [AddCommGroup B] [Module ℚ B]
    {ell : ℕ} (hell : ell ≠ 0) (hB : ∀ b : B, ell • b = 0) : Subsingleton B := by
  refine ⟨fun b₁ b₂ => ?_⟩
  have key : ∀ b : B, b = 0 := by
    intro b
    have hq : (ell : ℚ) • b = 0 := by
      rw [Nat.cast_smul_eq_nsmul]
      exact hB b
    have hellq : (ell : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hell
    calc b = (1 : ℚ) • b := (one_smul ℚ b).symm
      _ = ((ell : ℚ)⁻¹ * (ell : ℚ)) • b := by rw [inv_mul_cancel₀ hellq]
      _ = (ell : ℚ)⁻¹ • ((ell : ℚ) • b) := by rw [← smul_smul]
      _ = (ell : ℚ)⁻¹ • (0 : B) := by rw [hq]
      _ = 0 := smul_zero _
  rw [key b₁, key b₂]

#check @ker_delta_eq_range_red
#check @integral_read_iff_charge_recycled
#check @charge_kernel_has_integral_reads
#check @full_integral_read_iff_recycling
#check @canonical_obstruction_kernel_additive
#check @zmod_smul_eq_intCast
#check @zmod_smul_eq_val_smul
#check @canonical_zmodModule_exists
#check @zmod_module_is_torsion
#check @additive_map_zmod_linear
#check @exists_zmod_linear_map_coe
#check @ker_has_zmod_structure
#check @integral_layer_nonvacuous
#check @canonical_charge_kernel
#check @canonical_charge_kernel_integral
#check @canonical_charge_rank
#check @charge_kernel_finrank
#check @rational_typing_trivializes

#print axioms ker_delta_eq_range_red
#print axioms integral_read_iff_charge_recycled
#print axioms charge_kernel_has_integral_reads
#print axioms full_integral_read_iff_recycling
#print axioms canonical_obstruction_kernel_additive
#print axioms zmod_smul_eq_intCast
#print axioms zmod_smul_eq_val_smul
#print axioms canonical_zmodModule_exists
#print axioms zmod_module_is_torsion
#print axioms additive_map_zmod_linear
#print axioms exists_zmod_linear_map_coe
#print axioms ker_has_zmod_structure
#print axioms integral_layer_nonvacuous
#print axioms canonical_charge_kernel
#print axioms canonical_charge_kernel_integral
#print axioms canonical_charge_rank
#print axioms charge_kernel_finrank
#print axioms rational_typing_trivializes

end GSTIntegralChargeRecycling
