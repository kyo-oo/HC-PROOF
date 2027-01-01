import GSTNativeFilteredConeComparison
import GSTNativeDualBlockComponentQuotient

/-! Two-grade elimination for the native relative dual flags of an actual
closed carrier. The base of U is the least dual codimension; V starts at
one degree above it. The local steps are real block fillings from the
upper-link contraction, not global source surjectivity. This establishes
both the generators and *all* relations of the true relative quotient.
The geometric tissue, block exactness and orientation receipts remain explicit. -/
namespace GSTNativeUnionFundamentalRead
noncomputable section
variable {A B C D T S : Type*}
 [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
 [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
 [AddCommGroup T] [Module ℚ T] [AddCommGroup S] [Module ℚ S]

/-- Higher dual blocks contribute no cycles in the first possible degree.
An actual local block fill removes each highest grade, preserving closedness. -/
theorem cycle_normal_form
    (b:B→ₗ[ℚ]C) (d:C→ₗ[ℚ]D) (f:T→ₗ[ℚ]C)
    (U:ℕ→Submodule ℚ C)
    (hbase:∀ x∈U 0,d x=0→∃ t:T,f t=x) (hdb:d.comp b=0)
    (hstep:∀ r x, x∈U (r+1) → d x=0 → ∃ y:B,x-b y∈U r) :
    ∀ r x, x∈U r → d x=0 → ∃ t:T,∃ y:B,x=f t+b y := by
  intro r
  induction r with
  | zero =>
    intro x hx hdx
    obtain ⟨t,ht⟩:=hbase x hx hdx
    exact ⟨t,0,by rw [ht,map_zero,add_zero]⟩
  | succ r ih =>
    intro x hx hdx
    obtain ⟨y,hy⟩:=hstep r x hx hdx
    have hz:d (x-b y)=0:=by
      rw [map_sub,hdx,show d (b y)=0 from LinearMap.congr_fun hdb y,sub_zero]
    obtain ⟨t,w,hw⟩:=ih (x-b y) hy hz
    refine ⟨t,w+y,?_⟩
    rw [map_add]
    calc
      x=(x-b y)+b y:=by abel
      _=f t+b w+b y:=by rw [hw]
      _=f t+(b w+b y):=by abel

/-- The same downward removal on incoming fillers, keeping their exact
boundary, proves that only the next-grade incidence generates relations. -/
theorem filling_normal_form
    (e:A→ₗ[ℚ]B) (b:B→ₗ[ℚ]C) (g:S→ₗ[ℚ]B)
    (V:ℕ→Submodule ℚ B) (U0:Submodule ℚ C)
    (hbe:b.comp e=0)
    (hbase:∀ y∈V 0,b y∈U0→∃ s:S,b y=b (g s))
    (hstep:∀ r y,y∈V (r+1)→b y∈U0→∃ a:A,y-e a∈V r) :
    ∀ r y,y∈V r→b y∈U0→∃ s:S,b y=b (g s) := by
  intro r
  induction r with
  | zero => exact hbase
  | succ r ih =>
    intro y hy hby
    obtain ⟨a,ha⟩:=hstep r y hy hby
    have hsame:b (y-e a)=b y:=by
      rw [map_sub,show b (e a)=0 from LinearMap.congr_fun hbe a,sub_zero]
    obtain ⟨s,hs⟩:=ih (y-e a) ha (hsame.symm ▸ hby)
    exact ⟨s,hsame.symm.trans hs⟩

/-- Top generator relations are precisely the signed next-grade incidence;
this is both directions with explicit genuine boundary witnesses. -/
theorem incidence_relation_iff
    (e:A→ₗ[ℚ]B) (b:B→ₗ[ℚ]C) (f:T→ₗ[ℚ]C) (g:S→ₗ[ℚ]B)
    (m:S→ₗ[ℚ]T) (V:ℕ→Submodule ℚ B) (N:ℕ)
    (hVtop:V N=⊤) (hbe:b.comp e=0) (hf:Function.Injective f)
    (hcomm:b.comp g=f.comp m)
    (hbase:∀ y∈V 0,b y∈LinearMap.range f→∃ s:S,b y=b (g s))
    (hstep:∀ r y,y∈V (r+1)→b y∈LinearMap.range f→∃ a:A,y-e a∈V r)
    (t:T) : f t∈LinearMap.range b ↔ t∈LinearMap.range m := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨s,hs⟩:=filling_normal_form e b g V (LinearMap.range f)
      hbe hbase hstep N y (by rw [hVtop]; trivial) (by rw [hy]; exact LinearMap.mem_range_self f t)
    refine ⟨s,hf ?_⟩
    calc
      f (m s)=b (g s):=(LinearMap.congr_fun hcomm s).symm
      _=b y:=hs.symm
      _=f t:=hy
  · rintro ⟨s,hs⟩
    exact ⟨g s,by rw [←hs]; exact LinearMap.congr_fun hcomm s⟩

/-- The explicit finite-dual generator map is an isomorphism on cycle
quotients once the two local-grade elimination receipts are paid. It is
not an arbitrary dimension equality: the actual f realizes the map. -/
def top_grade_equiv
    (e:A→ₗ[ℚ]B) (b:B→ₗ[ℚ]C) (d:C→ₗ[ℚ]D)
    (f:T→ₗ[ℚ]C) (g:S→ₗ[ℚ]B) (m:S→ₗ[ℚ]T)
    (U:ℕ→Submodule ℚ C) (V:ℕ→Submodule ℚ B) (N M:ℕ)
    (hUbase:∀ x∈U 0,d x=0→∃ t:T,f t=x) (hUtop:U N=⊤) (hVtop:V M=⊤)
    (hbe:b.comp e=0) (hdb:d.comp b=0) (hdf:d.comp f=0)
    (hf:Function.Injective f) (hcomm:b.comp g=f.comp m)
    (hcycle:∀ r x,x∈U (r+1)→d x=0→∃ y:B,x-b y∈U r)
    (hbase:∀ y∈V 0,b y∈LinearMap.range f→∃ s:S,b y=b (g s))
    (hfill:∀ r y,y∈V (r+1)→b y∈LinearMap.range f→∃ a:A,y-e a∈V r) :
    (LinearMap.ker (0:T→ₗ[ℚ]D) ⧸
      GSTNativeFilteredConeComparison.boundaries m (0:T→ₗ[ℚ]D) (by simp)) ≃ₗ[ℚ]
    (LinearMap.ker d ⧸ GSTNativeFilteredConeComparison.boundaries b d hdb) := by
  apply GSTNativeFilteredConeComparison.classEquiv m (0:T→ₗ[ℚ]D) b d
    (by simp) hdb f (0:D→ₗ[ℚ]D) g
  · simpa only [LinearMap.zero_comp] using hdf
  · exact hcomm.symm
  · intro x hx
    obtain ⟨t,y,he⟩:=cycle_normal_form b d f U hUbase hdb hcycle N x
      (by rw [hUtop]; trivial) hx
    refine ⟨t,rfl,y,?_⟩
    rw [he]
    abel
  · intro x _ hx
    exact (incidence_relation_iff e b f g m V M hVtop hbe hf hcomm hbase hfill x).mp hx

#print axioms cycle_normal_form
#print axioms filling_normal_form
#print axioms incidence_relation_iff
#print axioms top_grade_equiv
end
end GSTNativeUnionFundamentalRead
