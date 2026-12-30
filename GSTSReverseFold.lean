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
  refine ⟨N,?_,?_,?_,?_,?_⟩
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
  · intro W hw y
    have hv : v ∈ W := hw 0 (Nat.zero_lt_succ n)
    have old := h.generate W (fun j hj => (back j) ▸ hw (j+1) (Nat.succ_lt_succ hj)) y
    rw [ea]
    exact W.add_mem old (W.smul_mem _ hv)

theorem reverse_run {s : Finset I} {x : H} (run : Run C q s x n L) :
    ∃ M z, Reverse C L M z n := by
  induction run with
  | start =>
    refine ⟨0,0,fun _ => rfl,fun _ => rfl,?_,rfl,fun W _ _ => W.zero_mem⟩
    intro j
    induction j with
    | zero => rfl
    | succ j => rw [train_succ]; rfl
  | step prev ask ih =>
    obtain ⟨M,z,h⟩ := ih
    obtain ⟨N,hN⟩ := h.link ask.2.2
    exact ⟨N,_,hN⟩

#print axioms reverse_run

/-- Spend the first permanent run only on the boundary. Then reverse
the second run on its closed pulses. The submodule test means that
the finite orbit generates all and only physically available reads. -/
theorem closed_orbit {K J : Type*} [AddCommGroup K] [Module ℚ K]
    (B : Packet D →ₗ[ℚ] K) (F : Packet D →ₗ[ℚ] H)
    (q : I → K →ₗ[ℚ] ℚ) (s : Finset I) (sep : Separates q s)
    (p : J → H →ₗ[ℚ] ℚ) (t : Finset J) (det : Separates p t) :
    ∃ (n : ℕ) (W : H →ₗ[ℚ] Packet D) (a : Packet D),
      n ≤ t.card ∧ B a = 0 ∧ (∀ y, B (W y) = 0) ∧
      train F W a n = 0 ∧
      ∀ P : Submodule ℚ H,
        (∀ i < n, (F.comp W)^[i] (F a) ∈ P) ↔
        ∀ b, B b = 0 → F b ∈ P := by
  obtain ⟨U,_,pay⟩ := replay_all B q s sep 0
  let R := LinearMap.id - U.comp B
  have close (b : Packet D) : B (R b) = 0 := by
    change B (b - U (B b)) = 0
    rw [map_sub,pay,sub_self]
  let G := F.comp R
  obtain ⟨T,A,L,h⟩ := navigate G p t 0
  obtain ⟨M,z,rev⟩ := reverse_run h.trace
  let W := R.comp M
  have link (i : ℕ) : train F W (R z) i = R (train G M z i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [train_succ,train_succ G,ih]; rfl
  have orbit (i : ℕ) : (F.comp W)^[i] (F (R z)) = G (train G M z i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,train_succ]; rfl
  refine ⟨T.card,W,R z,Finset.card_le_card h.inside,close _,fun y => close (M y),
    by rw [link,rev.stop,map_zero],?_⟩
  intro P
  constructor
  · intro hp b hb
    have e : R b = b := by
      change b - U (B b) = b
      rw [hb,map_zero,sub_zero]
    have read := det (defect G L (G b)) (fun _ hi => h.invariant hi b)
    rw [defect_apply,sub_eq_zero] at read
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
    (q : I → K →ₗ[ℚ] ℚ) (s : Finset I) (sep : Separates q s)
    (p : J → H →ₗ[ℚ] ℚ) (t : Finset J) (det : Separates p t) :
    ∃ (n : ℕ) (N : A →ₗ[ℚ] A) (T : H →ₗ[ℚ] H) (a : A),
      n ≤ t.card ∧ B a = 0 ∧ (∀ y, B (N y) = 0) ∧
      (∀ y, cl (N y) = T (cl y)) ∧ N^[n] a = 0 ∧
      ∀ P : Submodule ℚ H,
        (∀ i < n, T^[i] (cl a) ∈ P) ↔ ∀ b, B b = 0 → cl b ∈ P := by
  obtain ⟨n,W,a,hc,hb,hw,hz,hp⟩ := closed_orbit (B.comp G) (cl.comp G) q s sep p t det
  let N := G.comp (W.comp cl)
  have lift (i : ℕ) : N^[i] (G a) = G (train (cl.comp G) W a i) := by
    induction i with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,train_succ]; rfl
  refine ⟨n,N,(cl.comp G).comp W,G a,hc,hb,fun y => hw (cl y),fun _ => rfl,
    by rw [lift,hz,map_zero],?_⟩
  intro P
  refine (hp P).trans ?_
  constructor
  · intro h b
    obtain ⟨v,rfl⟩ := present b
    exact h v
  · exact fun h b => h (G b)

#print axioms native_orbit
end GSTPermanentDivision.S
