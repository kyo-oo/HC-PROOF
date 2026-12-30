module
public import GSTSPhysicalRepair
import all GSTSPhysicalRepair
import all GSTPermanentDivision

/-! Reverse a permanent run. One new request adds exactly one link,
from the fresh pulse to the old seed. Earlier links remain unchanged.
No independent target columns or chosen basis of native classes. -/

public noncomputable section
namespace GSTPermanentDivision.S

variable {D H I : Type*} [AddCommGroup H] [Module ℚ H]
variable (C : Packet D →ₗ[ℚ] H) (L M : H →ₗ[ℚ] Packet D) (z : Packet D)

def train (i : ℕ) := (M.comp C)^[i] z

theorem train_succ (i : ℕ) : train C M z (i+1) = M (C (train C M z i)) := by
  unfold train
  rw [Function.iterate_succ_apply']
  rfl

structure Reverse (n : ℕ) : Prop where
  replay : ∀ y, L (C (L y)) = L y
  mute : ∀ y, M (C (L y)) = M y
  fixed : ∀ i, L (C (train C M z i)) = train C M z i
  stop : train C M z n = 0
  live : ∀ i < n, C (train C M z i) ≠ 0
  generate : ∀ W : Submodule ℚ (Packet D),
    (∀ i < n, train C M z i ∈ W) → ∀ y, L y ∈ W

variable {C L M z} {n : ℕ} {q : I → H →ₗ[ℚ] ℚ}

theorem Reverse.link (h : Reverse C L M z n) {i : I} {d : D}
    (live : q i (C (pulse C L d)) ≠ 0) :
    ∃ N, Reverse C (extend C q L i d) N (pulse C L d) (n+1) := by
  let v := pulse C L d
  let r := ((q i (C v))⁻¹) • ((q i).comp (defect C L))
  let A := extend C q L i d
  let N := M + r.smulRight z
  have ea (y : H) : A y = L y + r y • v := by
    simp only [A,extend_apply,r,v,LinearMap.smul_apply,LinearMap.comp_apply,
      smul_eq_mul,div_eq_mul_inv,mul_comm]
  have en (y : H) : N y = M y + r y • z := rfl
  have lr : L (C v) = 0 := by
    unfold v pulse
    rw [map_sub,map_sub,h.replay,sub_self]
  have mr : M (C v) = 0 := by
    unfold v pulse
    rw [map_sub,map_sub,h.mute,sub_self]
  have one : r (C v) = 1 := by
    change (q i (C v))⁻¹ * q i (C v - C (L (C v))) = 1
    rw [lr,map_zero,sub_zero,inv_mul_cancel₀ live]
  have zero (a : Packet D) (ha : L (C a) = a) : r (C a) = 0 := by
    change (q i (C v))⁻¹ * q i (C a - C (L (C a))) = 0
    rw [ha,sub_self,map_zero,mul_zero]
  have av : A (C v) = v := by rw [ea,lr,one,one_smul,zero_add]
  have nv : N (C v) = z := by rw [en,mr,one,one_smul,zero_add]
  have back (j : ℕ) : train C N v (j+1) = train C M z j := by
    induction j with
    | zero => exact nv
    | succ j ih =>
      rw [train_succ C N,train_succ C M,ih,en,zero _ (h.fixed j),zero_smul,add_zero]
  change ∃ N', Reverse C A N' v (n+1)
  refine ⟨N,?_,?_,?_,?_,?_,?_⟩
  · intro y
    rw [ea y,map_add,map_smul,map_add,map_smul,av,ea (C (L y)),h.replay,
      zero _ (h.replay y),zero_smul,add_zero]
  · intro y
    rw [ea y,map_add,map_smul,map_add,map_smul,nv,en (C (L y)),h.mute,
      zero _ (h.replay y),zero_smul,add_zero,en]
  · intro j
    cases j with
    | zero => exact av
    | succ j => rw [back,ea,zero _ (h.fixed j),zero_smul,add_zero,h.fixed]
  · rw [back,h.stop]
  · intro j hj
    cases j with
    | zero =>
      change C v ≠ 0
      intro he
      rw [he,map_zero] at one
      exact zero_ne_one one
    | succ j => rw [back]; exact h.live j (Nat.lt_of_succ_lt_succ hj)
  · intro W hw y
    have hv : v ∈ W := hw 0 (Nat.zero_lt_succ n)
    have old := h.generate W (fun j hj => (back j) ▸ hw (j+1) (Nat.succ_lt_succ hj)) y
    rw [ea]
    exact W.add_mem old (W.smul_mem _ hv)

theorem reverse_run {s : Finset I} {x : H} (run : Run C q s x n L) :
    ∃ M z, Reverse C L M z n := by
  induction run with
  | start =>
    refine ⟨0,0,fun _ => rfl,fun _ => rfl,?_,rfl,
      fun i hi => False.elim (Nat.not_lt_zero i hi),fun W _ _ => W.zero_mem⟩
    intro j
    induction j with
    | zero => rfl
    | succ j => rw [train_succ]; rfl
  | step prev ask ih =>
    obtain ⟨M,z,h⟩ := ih
    obtain ⟨N,hN⟩ := h.link ask.2.2
    exact ⟨N,_,hN⟩

#print axioms reverse_run

/-- Run the frozen return on an arbitrary packet for a fixed time. -/
def sweep (C : Packet D →ₗ[ℚ] H) (M : H →ₗ[ℚ] Packet D) :
    ℕ → Packet D →ₗ[ℚ] Packet D
  | 0 => LinearMap.id
  | i+1 => (M.comp C).comp (sweep C M i)

theorem sweep_apply (a : Packet D) (i : ℕ) : sweep C M i a = train C M a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [sweep,LinearMap.comp_apply,ih,train_succ]
    rfl

/-- The seed stopping time kills every prefix. The mute law then
transfers it to all inputs, including classes outside the closed span. -/
theorem Reverse.global_stop (h : Reverse C L M z n) (k : ℕ) (hk : n ≤ k+1)
    (y : H) : train C M (M y) k = 0 := by
  have done : train C M z (k+1) = 0 := by
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le hk
    rw [e]
    clear e
    induction d with
    | zero => exact h.stop
    | succ d ih => rw [← Nat.add_assoc,train_succ,ih,map_zero,map_zero]
  have van (i : ℕ) : train C M (train C M z i) (k+1) = 0 := by
    change (M.comp C)^[k+1] ((M.comp C)^[i] z) = 0
    rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]
    change (M.comp C)^[i] (train C M z (k+1)) = 0
    rw [done]
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,map_zero]
  have e : sweep C M (k+1) (L y) = 0 :=
    h.generate (LinearMap.ker (sweep C M (k+1))) (fun i _ => by
      change sweep C M (k+1) (train C M z i) = 0
      rw [sweep_apply,van]) y
  rw [sweep_apply] at e
  unfold train at e
  rw [Function.iterate_succ_apply,LinearMap.comp_apply,h.mute] at e
  exact e

#print axioms Reverse.global_stop

/-- Detectors need only distinguish actual boundary values. -/
theorem pay_image {K : Type*} [AddCommGroup K] [Module ℚ K]
    (B : Packet D →ₗ[ℚ] K)
    (q : I → K →ₗ[ℚ] ℚ) (s : Finset I)
    (sep : ∀ a, (∀ i ∈ s, q i (B a) = 0) → B a = 0) :
    ∃ U : K →ₗ[ℚ] Packet D, ∀ a, B (U (B a)) = B a := by
  obtain ⟨_,_,U,h⟩ := navigate B q s 0
  refine ⟨U,?_⟩
  intro a
  have e := sep (a - U (B a)) (fun _ hi => by
    rw [map_sub]
    exact h.invariant hi a)
  rw [map_sub,sub_eq_zero] at e
  exact e.symm


/-- Spend the first permanent run only on the boundary. Then reverse
the second run on its closed pulses. The submodule test means that
the finite orbit generates all and only physically available reads. -/
theorem closed_orbit {K J : Type*} [AddCommGroup K] [Module ℚ K]
    (B : Packet D →ₗ[ℚ] K) (F : Packet D →ₗ[ℚ] H)
    (q : I → K →ₗ[ℚ] ℚ) (s : Finset I)
    (sep : ∀ a, (∀ i ∈ s, q i (B a) = 0) → B a = 0)
    (p : J → H →ₗ[ℚ] ℚ) (t : Finset J)
    (det : ∀ a, B a = 0 → (∀ i ∈ t, p i (F a) = 0) → F a = 0) :
    ∃ (n : ℕ) (W : H →ₗ[ℚ] Packet D) (a : Packet D),
      n ≤ t.card ∧ B a = 0 ∧ (∀ y, B (W y) = 0) ∧
      train F W a n = 0 ∧
      (∀ i < n, (F.comp W)^[i] (F a) ≠ 0) ∧
      (∀ k : ℕ, n ≤ k+1 → ∀ y, train F W (W y) k = 0) ∧
      ∀ P : Submodule ℚ H,
        (∀ i < n, (F.comp W)^[i] (F a) ∈ P) ↔
        ∀ b, B b = 0 → F b ∈ P := by
  obtain ⟨U,pay⟩ := pay_image B q s sep
  let R := LinearMap.id - U.comp B
  have close (b : Packet D) : B (R b) = 0 := by
    change B (b - U (B b)) = 0
    rw [map_sub,pay,sub_self]
  let G := F.comp R
  obtain ⟨T,A,L,h⟩ := navigate G p t 0
  obtain ⟨M,z,rev⟩ := reverse_run h.trace
  let W := R.comp M
  have link (b : Packet D) (i : ℕ) : train F W (R b) i = R (train G M b i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [train_succ,train_succ G,ih]; rfl
  have orbit (i : ℕ) : (F.comp W)^[i] (F (R z)) = G (train G M z i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,train_succ]; rfl
  refine ⟨T.card,W,R z,Finset.card_le_card h.inside,close _,fun y => close (M y),
    by rw [link,rev.stop,map_zero],?_,?_,?_⟩
  · intro i hi
    rw [orbit]
    exact rev.live i hi
  · intro k hk y
    change train F W (R (M y)) k = 0
    rw [link,rev.global_stop k hk y,map_zero]
  intro P
  constructor
  · intro hp b hb
    have e : R b = b := by
      change b - U (B b) = b
      rw [hb,map_zero,sub_zero]
    have read : G b = G (L (G b)) := by
      have eq : F (R (b - L (G b))) = G b - G (L (G b)) := map_sub G b _
      have cert := det _ (close (b - L (G b))) (fun _ hi => by
        rw [eq]
        exact h.invariant hi b)
      rwa [eq,sub_eq_zero] at cert
    have hv : G (L (G b)) ∈ P := rev.generate (P.comap G)
      (fun i hi => show G (train G M z i) ∈ P from (orbit i) ▸ hp i hi) _
    rw [← read] at hv
    change F (R b) ∈ P at hv
    rwa [e] at hv
  · intro hp i _
    rw [orbit]
    exact hp _ (close _)

#print axioms closed_orbit

/-- The same fixed action on native objects. Only source presentation
is needed here. The proof never inverts the class map. -/
theorem native_orbit {K J A : Type*} [AddCommGroup K] [Module ℚ K]
    [AddCommGroup A] [Module ℚ A]
    (G : Packet D →ₗ[ℚ] A) (present : Function.Surjective G)
    (B : A →ₗ[ℚ] K) (cl : A →ₗ[ℚ] H)
    (q : I → K →ₗ[ℚ] ℚ) (s : Finset I)
    (sep : ∀ a, (∀ i ∈ s, q i (B a) = 0) → B a = 0)
    (p : J → H →ₗ[ℚ] ℚ) (t : Finset J)
    (det : ∀ a, B a = 0 → (∀ i ∈ t, p i (cl a) = 0) → cl a = 0) :
    ∃ (n : ℕ) (N : A →ₗ[ℚ] A) (T : H →ₗ[ℚ] H) (a : A),
      n ≤ t.card ∧ B a = 0 ∧ (∀ y, B (N y) = 0) ∧
      (∀ y, cl (N y) = T (cl y)) ∧ N^[n] a = 0 ∧
      (∀ i < n, T^[i] (cl a) ≠ 0) ∧
      (∀ k : ℕ, n ≤ k+1 → (∀ y, N^[k+1] y = 0) ∧ (∀ x, T^[k+1] x = 0)) ∧
      ∀ P : Submodule ℚ H,
        (∀ i < n, T^[i] (cl a) ∈ P) ↔ ∀ b, B b = 0 → cl b ∈ P := by
  obtain ⟨n,W,a,hc,hb,hw,hz,hl,hd,hp⟩ := closed_orbit (B.comp G) (cl.comp G)
    q s (fun a => sep (G a)) p t (fun a => det (G a))
  let N := G.comp (W.comp cl)
  let T := (cl.comp G).comp W
  have lift (b : Packet D) (i : ℕ) : N^[i] (G b) = G (train (cl.comp G) W b i) := by
    induction i with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,train_succ]; rfl
  have act (b : Packet D) (i : ℕ) : T^[i] (cl (G b)) =
      cl (G (train (cl.comp G) W b i)) := by
    induction i with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,train_succ]; rfl
  refine ⟨n,N,T,G a,hc,hb,fun y => hw (cl y),fun _ => rfl,
    by rw [lift,hz,map_zero],hl,?_,?_⟩
  · intro k hk
    constructor
    · intro y
      rw [Function.iterate_succ_apply]
      change N^[k] (G (W (cl y))) = 0
      rw [lift,hd k hk,map_zero]
    · intro x
      rw [Function.iterate_succ_apply]
      change T^[k] (cl (G (W x))) = 0
      rw [act,hd k hk,map_zero,map_zero]
  intro P
  refine (hp P).trans ?_
  constructor
  · intro h b
    obtain ⟨v,rfl⟩ := present b
    exact h v
  · exact fun h b => h (G b)

#print axioms native_orbit
end GSTPermanentDivision.S
