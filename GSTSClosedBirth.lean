module
public import GSTSConstructionField
public import GSTSWave
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Tactic.Abel

/-!
Incidence-balanced packets on the graph of isolated crossings.
Here boundary denotes the reference execution. A separate physical
boundary and incidence check is implemented in GSTSPhysicalRepair. Rows are transport
routes, columns are reserve channels. The incoming states are retained
in the full read and removed only by taking the four signed events.
-/
public section
namespace GSTSConstructionField.ClosedBirth
variable {I J A B H G : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup H] [AddCommGroup G]

def square (i k : I) (j l : J) (w : I → J → B) :=
  w i j - w i l - w k j + w k l

theorem separated (i k : I) (j l : J) (a : I → B) (b : J → B) :
    square i k j l (fun r s => a r + b s) = 0 := by
  simp only [square, sub_eq_add_neg, neg_add_rev]
  abel

/-- For a graph edge from the column vertex to the row vertex.
Taking free vertex labels gives literal graph incidence. -/
theorem closed (i k : I) (j l : J) (a : I → B) (b : J → B) :
    square i k j l (fun r s => a r - b s) = 0 := by
  simp only [square, sub_eq_add_neg, neg_add_rev]
  abel

variable (cl : A →+ H) (out : B →+ G)
  (F : I → A →+ B) (R : I → H →+ G)
  (z : J → A) (x : A) (y : J → B)

/-- Last memory of the crossed run. F can include the following fold.
The reference run sees the same old memory and column deposit. -/
def live (i : I) (j : J) := F i (x + z j) + y j
def reference (i : I) (j : J) := F i x + y j
def returned (i : I) (j : J) := live F z x y i j - reference F x y i j

/-- Target and boundary are computed by the target program. -/
def target (i : I) (j : J) := R i (cl x + cl (z j)) + out (y j)
def boundary (i : I) (j : J) := R i (cl x) + out (y j)

theorem authenticated (hn : ∀ i a, out (F i a) = R i (cl a)) (i : I) (j : J) :
    out (returned F z x y i j) =
    target cl out R z x y i j - boundary cl out R x y i j := by
  simp only [returned,live,reference,target,boundary,map_sub,map_add,hn]

theorem boundary_zero (i k : I) (j l : J) :
    square i k j l (boundary cl out R x y) = 0 :=
  separated i k j l (fun r => R r (cl x)) (fun s => out (y s))

theorem isolate (i : I) (j : J) :
    returned F z x y i j = F i (z j) := by
  simp only [returned, live, reference, map_add]
  abel

theorem mixed (i k : I) (j l : J) :
    square i k j l (returned F z x y) =
      F i (z j - z l) - F k (z j - z l) := by
  simp only [square, isolate, map_sub]
  abel

theorem exact_return (hn : ∀ i a, out (F i a) = R i (cl a))
    (i k : I) (j l : J) :
    out (square i k j l (returned F z x y)) =
      square i k j l (target cl out R z x y) := by
  rw [mixed, map_sub, hn, hn]
  simp only [square, target, map_add, map_neg, sub_eq_add_neg, neg_add_rev]
  abel

/-- Every actual word acting on a raw source admits an incidence-balanced packet.
Use two genuinely shifted rows and columns. No inverse class map.
The offsets L and a are arbitrary. -/
def rows (L D : A →+ B) : Bool → A →+ B
  | true => L + D
  | false => L

def cols (a b : A) : Bool → A
  | true => a + b
  | false => a

theorem no_loss (L D : A →+ B) (a b : A) (u : Bool → B) :
    square true false true false
      (returned (rows L D) (cols a b) x u) = D b := by
  rw [mixed]
  simp only [rows,cols,AddMonoidHom.add_apply,map_add,map_sub]
  abel

/-- Four physical S pulses in the order (i,j), (i,l), (k,j), (k,l). -/
theorem physical_signs :
    row 15 0 = .plus ∧ row 15 1 = .minus ∧
      row 15 2 = .minus ∧ row 15 3 = .plus := by decide +kernel

def fire (s : Pulse) (v : B) : B :=
  match s with
  | .plus => v
  | .minus => -v
  | .idle => 0

def packet (K : ℕ) (w : Bool → Bool → B) : B :=
  fire (row K 0) (w true true) + fire (row K 1) (w true false) +
    fire (row K 2) (w false true) + fire (row K 3) (w false false)

theorem packet_15 (w : Bool → Bool → B) :
    packet 15 w = square true false true false w := by
  obtain ⟨a,b,c,d⟩ := physical_signs
  simp only [packet, a, b, c, d, fire, square, sub_eq_add_neg]

theorem physical_closed_return (L D : A →+ B) (a b : A) (u : Bool → B)
    (Q : Bool → H →+ G) (hn : ∀ i r, out (rows L D i r) = Q i (cl r))
    (tail head : Bool → H) :
    packet 15 (fun i j => head i - tail j) = 0 ∧
    packet 15 (boundary cl out Q x u) = 0 ∧
    packet 15 (returned (rows L D) (cols a b) x u) = D b ∧
    out (D b) = packet 15 (target cl out Q (cols a b) x u) := by
  simp only [packet_15]
  have h := exact_return cl out (rows L D) Q (cols a b) x u hn true false true false
  rw [no_loss] at h
  exact ⟨closed _ _ _ _ _ _, boundary_zero _ _ _ _ _ _ _ _ _, no_loss _ _ _ _ _ _, h⟩
def generated (t : Wave.Term I J) (k : ℕ) (seed : I → A) (ops : J → A →+ A) :=
  (Wave.drive seed ops ((Wave.code t false true).map Prod.fst)
    (fun i => row k (i+4)) (0,0)).2

/-- One exponent supplies both the raw word and the four S signs.
There is no desired output or matching cycle in the hypotheses. -/
theorem one_graph (t : Wave.Term I J) (seed : I → A) (ops : J → A →+ A)
    (L D : A →+ B) (a : A) (u : Bool → B)
    (Q : Bool → H →+ G) (hn : ∀ i r, out (rows L D i r) = Q i (cl r))
    (tail head : Bool → H) :
    ∃ K < 3^((Wave.code t false true).length+4),
      packet K (fun i j => head i - tail j) = 0 ∧
      packet K (boundary cl out Q x u) = 0 ∧
      packet K (returned (rows L D) (cols a (generated t K seed ops)) x u) =
        D (Wave.value seed ops t) ∧
      out (D (Wave.value seed ops t)) =
        packet K (target cl out Q (cols a (generated t K seed ops)) x u) := by
  obtain ⟨K,hK,p,h⟩ := Wave.with_front t 15
  have hg : generated t K seed ops = Wave.value seed ops t :=
    congrArg Prod.snd (h A seed ops)
  refine ⟨K,hK,?_⟩
  rw [hg]
  simp only [packet, p 0 (by decide), p 1 (by decide), p 2 (by decide), p 3 (by decide)]
  exact physical_closed_return cl out x L D a (Wave.value seed ops t) u Q hn tail head

end GSTSConstructionField.ClosedBirth
#print axioms GSTSConstructionField.ClosedBirth.authenticated
#print axioms GSTSConstructionField.ClosedBirth.closed
#print axioms GSTSConstructionField.ClosedBirth.boundary_zero
#print axioms GSTSConstructionField.ClosedBirth.exact_return
#print axioms GSTSConstructionField.ClosedBirth.no_loss
#print axioms GSTSConstructionField.ClosedBirth.physical_signs
#print axioms GSTSConstructionField.ClosedBirth.physical_closed_return
#print axioms GSTSConstructionField.ClosedBirth.one_graph
