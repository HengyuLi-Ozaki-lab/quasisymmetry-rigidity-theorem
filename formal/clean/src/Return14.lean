import SpeedField14
import Period14Physical
import AnalyticGenerated

/-! The whole intrinsic differential field has a real return. The period
passes to fractions by clearing, with no assertion of pointwise invertibility.
In particular an everywhere finite real parameter cannot generate this field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Set Filter
open scoped Topology
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

def Returns (d : ℝ) (x : K) : Prop :=
  ∃ a b : R, b ≠ 0 ∧ Function.Periodic a.val d ∧ Function.Periodic b.val d ∧
    inc a / inc b = x

variable {d : ℝ} {x y : K}

theorem returns_regular (a : R) (per : Function.Periodic a.val d) : Returns d (inc a) :=
  ⟨a,1,one_ne_zero,per,fun _ => rfl,by rw [map_one,div_one]⟩

theorem Returns.add (h : Returns d x) (k : Returns d y) : Returns d (x+y) := by
  obtain ⟨a,b,n,p,q,rfl⟩ := h
  obtain ⟨c,e,m,r,s,rfl⟩ := k
  refine ⟨a*e + c*b,b*e,mul_ne_zero n m,(p.mul s).add (r.mul q),q.mul s,?_⟩
  simp only [map_add,map_mul]
  rw [div_add_div _ _ (inc_ne n) (inc_ne m),mul_comm (inc c) (inc b)]

theorem Returns.mul (h : Returns d x) (k : Returns d y) : Returns d (x*y) := by
  obtain ⟨a,b,n,p,q,rfl⟩ := h
  obtain ⟨c,e,m,r,s,rfl⟩ := k
  exact ⟨a*c,b*e,mul_ne_zero n m,p.mul r,q.mul s,by rw [map_mul,map_mul,div_mul_div_comm]⟩

theorem Returns.inv (h : Returns d x) : Returns d x⁻¹ := by
  obtain ⟨a,b,n,p,q,rfl⟩ := h
  by_cases e : a = 0
  · rw [e,map_zero,zero_div,inv_zero,← map_zero inc]
    exact returns_regular _ (fun _ => rfl)
  exact ⟨b,a,e,q,p,by rw [inv_div]⟩

theorem Returns.periodic {f : R} (h : Returns d (inc f)) : Function.Periodic f.val d := by
  obtain ⟨a,b,n,p,q,eq⟩ := h
  have e : a = f * b := inc_injective (by rw [map_mul]; exact (div_eq_iff (inc_ne n)).mp eq)
  let g : R := ⟨fun s => f.val (s+d),
    fun s => (analytic f (s+d)).comp (f:=fun x => x+d) (x:=s) (analyticAt_id.add analyticAt_const)⟩
  have hit : g * b = f * b := by
    rw [← e]
    apply Subtype.ext
    funext s
    change f.val (s+d) * b.val s = a.val s
    rw [← q s,← p s,e]
    rfl
  exact fun s => congrFun (congrArg Subtype.val (mul_right_cancel₀ n hit)) s

theorem returns_jet (a : R) (per : Function.Periodic a.val d) (n : ℕ) :
    Returns d (δ^[n] (inc a)) := by
  rw [iterate_inc]
  apply returns_regular
  induction n with
  | zero => exact per
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro s
    rw [deriv_at,deriv_at,← deriv_comp_add_const _ d s,
      show (fun t => (D^[n] a).val (t+d)) = (D^[n] a).val from funext ih]

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {A : Data}

theorem intrinsic_returns (h : Ready u m) (per : Function.Periodic (J m) d)
    {z : K} (hz : z ∈ intrinsic h) : Returns d z := by
  refine IntermediateField.adjoin_induction ℂ (p:=fun x _ => Returns d x)
    ?_ ?_ ?_ ?_ ?_ hz
  · rintro x ⟨n,rfl|rfl⟩
    · exact returns_jet (curvature h) (fun s => congrArg Complex.ofReal
        ((periodic_J_iff.mp per).1 s)) n
    · exact returns_jet (shear h) (fun s => congrArg Complex.ofReal
        ((periodic_J_iff.mp per).2 s)) n
  · intro x
    rw [← inc.commutes]
    exact returns_regular _ (fun _ => rfl)
  · exact fun _ _ _ _ => Returns.add
  · exact fun _ _ => Returns.inv
  · exact fun _ _ _ _ => Returns.mul

theorem intrinsic_not_real_simple (h : Ready u m) (orb : Orbit m A)
    {f : ℝ → ℝ} (hf : ∀ s, AnalyticAt ℝ f s) :
    intrinsic h ≠ IntermediateField.adjoin ℂ {inc (lift f hf)} := by
  intro eq
  have mem : inc (lift f hf) ∈ intrinsic h := by
    rw [eq]
    exact IntermediateField.subset_adjoin ℂ _ (mem_singleton _)
  obtain ⟨d,hd,_,per,_⟩ := orb.periodic
  have pf : Function.Periodic f d :=
    fun s => Complex.ofReal_injective ((intrinsic_returns h per mem).periodic s)
  by_cases c : ∃ c : ℝ, f = fun _ => c
  · obtain ⟨c,rfl⟩ := c
    have e : inc (lift (fun _ => c) hf) = algebraMap ℂ K c := inc.commutes (c : ℂ)
    have bottom : intrinsic h ≤ ⊥ := by
      rw [eq,e,IntermediateField.adjoin_le_iff]
      exact singleton_subset_iff.mpr (IntermediateField.algebraMap_mem _ _)
    obtain ⟨x,hx⟩ := intrinsic_free h orb
    obtain ⟨z,hz⟩ := IntermediateField.mem_bot.mp (bottom x.property)
    have hzx : algebraMap ℂ (intrinsic h) z = x := Subtype.ext hz
    exact hx (hzx ▸ isAlgebraic_algebraMap z)
  · have stable := intrinsic_stable h _ mem
    rw [eq] at stable
    exact no_single_parameter hf pf hd (free_of_analytic hf c) stable

end QSR.Integration.Ord.AxisField
