import GSTNativeSymmetricConic
import GSTNativeContactExchangePotential
open scoped BigOperators
noncomputable section
namespace GSTNativeConicExchange
open GSTNativeSymmetricConic GSTNativeContactExchangePotential
abbrev Edge := Pattern×Pattern
def weight (e:Edge):ℚ :=
  if parity e.1=1 ∧ distance e.1 e.2=1 then 2 else 0

/-- These are the two actual reduced transverse point contacts on each
adjacent conic pair. Direction follows the signed physical packet. -/
theorem weight_nonnegative (e:Edge) : 0≤weight e := by
  unfold weight
  split <;> norm_num

theorem positive_orient (e:Edge) (h:0 < weight e) : parity e.1=1 ∧ parity e.2= -1 := by
  rcases e with ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> norm_num [weight,parity,distance] at *

theorem edge_exists : ∃ e:Edge,0 < weight e := by
  exact ⟨((false,false,false),(true,false,false)),by norm_num [weight,parity,distance]⟩

/-- Exact independent contact calibration; q is the read of the actual
parity-cycle against each conic once the geometric atom comparison is paid. -/
theorem conic_divergence (a:Pattern) :
  divg (Prod.fst:Edge→Pattern) Prod.snd weight a =
    (3/4:ℚ) * (∑ b:Pattern,contact a b*parity b) := by
  rw [conic_signed_row]
  rcases a with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    norm_num [divg,Fintype.sum_prod_type,Fintype.univ_bool,weight,parity,distance]

def reaches (a b:Pattern) :=
  Relation.ReflTransGen (fun a b=>0 < weight (a,b)) a b

theorem no_return_from_odd (a b:Pattern) (ha:parity a= -1) (h:reaches a b) : b=a := by
  induction h with
  | refl => rfl
  | tail h he ih =>
    have hp:parity _=1 := (positive_orient _ he).1
    rw [ih,ha] at hp
    norm_num at hp

theorem positive_no_return (e:Edge) (h:0 < weight e) : ¬ reaches e.2 e.1 := by
  intro hr
  have hp:=positive_orient e h
  have he:=no_return_from_odd e.2 e.1 hp.2 hr
  rw [he,hp.2] at hp
  norm_num at hp

#print axioms conic_divergence
#print axioms positive_no_return
end GSTNativeConicExchange
