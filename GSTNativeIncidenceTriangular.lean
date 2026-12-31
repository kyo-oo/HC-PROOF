import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators


/-!
# Native incidence triangular support compiler
Descending coefficient decomposition for (h+l) times a support polynomial
plus the center constant. Actual normal-unit relation and geometric source
admission are separately required.
Research draft; not yet locally compiled.
-/
namespace GSTNativeIncidenceTriangular
variable {M : Type*} [AddCommGroup M]

def pack (L : M → M) (prev : M) (xs : List M) (z : M) : List M :=
  match xs with
  | [] => [z + L prev]
  | a :: rest => (a + L prev) :: pack L a rest z

def unpack (L : M → M) : ℕ → M → List M → List M × M
  | 0, prev, ys => ([], ys.headD 0 - L prev)
  | n + 1, prev, ys =>
    let a := ys.headD 0 - L prev
    let w := unpack L n a ys.tail
    (a :: w.1, w.2)

theorem pack_length (L : M → M) (prev : M) (xs : List M) (z : M) :
    (pack L prev xs z).length = xs.length + 1 := by
  induction xs generalizing prev with
  | nil => simp [pack]
  | cons a rest ih => simp [pack, ih, Nat.add_assoc]

theorem unpack_length (L : M → M) (n : ℕ) (prev : M) (ys : List M) :
    (unpack L n prev ys).1.length = n := by
  induction n generalizing prev ys with
  | zero => rfl
  | succ n ih => simp [unpack, ih]

theorem unpack_pack (L : M → M) (prev : M) (xs : List M) (z : M) :
    unpack L xs.length prev (pack L prev xs z) = (xs, z) := by
  induction xs generalizing prev with
  | nil => simp [pack, unpack]
  | cons a rest ih => simp [pack, unpack, ih]

theorem pack_unpack (L : M → M) (n : ℕ) (prev : M) (ys : List M)
    (hy : ys.length = n + 1) :
    pack L prev (unpack L n prev ys).1 (unpack L n prev ys).2 = ys := by
  induction n generalizing prev ys with
  | zero =>
    cases ys with
    | nil => simp at hy
    | cons b bs =>
      have hbs : bs = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hy
        omega
      subst bs
      simp [unpack, pack]
  | succ n ih =>
    cases ys with
    | nil => simp at hy
    | cons b bs =>
      have hbs : bs.length = n + 1 := by
        simp only [List.length_cons] at hy
        omega
      simpa [unpack, pack] using
        congrArg (List.cons b) (ih (b - L prev) bs hbs)

theorem unique_coefficients (L : M → M) (prev : M)
    (xs ys : List M) (z w : M) (hlen : xs.length = ys.length)
    (heq : pack L prev xs z = pack L prev ys w) : (xs,z) = (ys,w) := by
  calc
    _ = unpack L xs.length prev (pack L prev xs z) := (unpack_pack L prev xs z).symm
    _ = unpack L ys.length prev (pack L prev ys w) := by rw [hlen, heq]
    _ = _ := unpack_pack L prev ys w

theorem exact_constant_complement (L : M → M) (n : ℕ) (ys : List M)
    (hy : ys.length = n + 1) :
    ∃ xs : List M, ∃ z : M, xs.length = n ∧ pack L 0 xs z = ys ∧
      ∀ rest : List M, ∀ b : M, rest.length = n → pack L 0 rest b = ys →
        (rest,b) = (xs,z) := by
  let out := unpack L n 0 ys
  have hl : out.1.length = n := unpack_length L n 0 ys
  have hp : pack L 0 out.1 out.2 = ys := pack_unpack L n 0 ys hy
  refine ⟨out.1,out.2,hl,hp,?_⟩
  intro rest b ha hb
  exact unique_coefficients L 0 rest out.1 b out.2 (ha.trans hl.symm) (hb.trans hp.symm)

end GSTNativeIncidenceTriangular
