import MethodGf
import CenterTc
import RulesTc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastTc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}


variable {r : Remaining} {ρ E ξ : ℂ}
open Spectrum0x

structure Site (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (w x t ρ E ξ : ℂ) : Prop where
  co : ConstantsIn O
  st : Equal0v.Stationary h r O co (putConstant co w) (putConstant co x) (putConstant co t)
  nt : t≠0
  nw : w≠0
  nx : putConstant co x≠0
  nr : 2-ρ≠0
  scale : x=ρ*w
  sq : w^2= -(m.a:ℂ)*m.b
  e : t^2=E
  zero : r.p₂ 1=0
  dif : (Bound0y.diff m r:ℂ)=ξ
  shear : Reduces O (k h*(W h-c w)) (putConstant co (-2*(m.a:ℂ)*t/((2-ρ)*w)))

theorem obtainSite {co : ConstantsIn O} {v y T p : ResidueField O} [CharZero (ResidueField O)]
    (st : Equal0v.Stationary h r O co v y T) (nt : T≠0) (nx : y≠0)
    (pr : r.p₂ 1=0)
    (rp : Reduces O (P h/k h) p) (eq : (y-2*v)*p=4*putConstant co (m.a:ℂ)*v*T)
    (nr : 2-ρ≠0) (mx : y=putConstant co ρ*v) (e : T^2=putConstant co E)
    (xi : (Bound0y.diff m r:ℂ)=ξ) :
    ∃ w x t : ℂ, Site h r O w x t ρ E ξ := by
  have sq : v^2=putConstant co (-(m.a:ℂ)*m.b) := by
    rw [neg_mul,map_neg];exact st.base.sq
  obtain ⟨w,rfl⟩ := pick co v _ sq
  obtain ⟨t,rfl⟩ := pick co T _ e
  rw [←map_mul] at mx
  subst y
  have sq0 : w^2= -(m.a:ℂ)*m.b := by
    apply (putConstant co).injective
    rw [map_pow];exact sq
  refine ⟨w,ρ*w,t,⟨co,st,fun h=>nt (by rw [h,map_zero]),
    fun z=>st.base.nw (by rw [z,map_zero]),nx,nr,rfl,sq0,?_,pr,xi,?_⟩⟩
  · apply (putConstant co).injective
    rw [map_pow];exact e
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nw := st.base.nw
  have eta : Reduces O (k h)⁻¹ 0 := (small_iff (inv_ne_zero nk)).mpr (by rw [inv_inv];exact st.base.out)
  have id : c w^2 = -q68 h := by
    unfold c q68
    rw [←map_pow,sq0,map_mul,map_neg,neg_mul]
  have a := (co.specialize (m.a:ℂ)).pow 2
  have sm := (eta.pow 3).mul a
  rw [zero_pow (by decide : 3≠0),zero_mul] at sm
  have nz : putConstant co w+putConstant co w≠0 := by
    rw [←two_mul]
    exact mul_ne_zero two_ne_zero nw
  have rs := (rp.sub sm).div (st.base.shear.add (co.specialize w)) nz
  rw [sub_zero] at rs
  convert rs using 1
  · apply (eq_div_iff (st.base.shear.add (co.specialize w) |>.nonzero nz)).mpr
    rw [P_expand]
    change k h * (W h-c w) * (W h + c w)=_
    have z0 : (W h-c w)*(W h+c w)=W h^2+q68 h := by rw [mul_comm,←sq_sub_sq,id,sub_neg_eq_add]
    rw [mul_assoc,z0,show realInclusion m.a=algebraMap ℂ K (m.a:ℂ) from rfl]
    unfold U₀
    field_simp
    ring
  · have m : 2-putConstant co ρ≠0 := by
      rw [←map_ofNat (putConstant co) 2,←map_sub]
      exact (map_ne_zero _).mpr nr
    rw [map_div₀,map_mul,map_mul,map_neg,map_ofNat,map_mul,map_sub,map_ofNat]
    rw [map_mul] at eq
    apply (div_eq_div_iff (mul_ne_zero m nw) nz).mpr
    linear_combination eq

theorem Site.tangent (g : Site h r O w x t ρ E ξ) : FastGe.Tangent h O w x t :=
  ⟨g.co,g.st.base,g.st.rx,g.st.rt,g.nx,as_member g.shear⟩

theorem Site.parameters (g : Site h r O w x t ρ E ξ) :
    (m.b:ℂ)= -w^2/(m.a:ℂ) ∧ (r.p₂ 0:ℂ)=ξ-w^2*(r.p₂ 2:ℂ)/(m.a:ℂ)^2 ∧ (r.p₂ 1:ℂ)=0 := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  refine ⟨?_,?_,by rw [g.zero,Complex.ofReal_zero]⟩
  · rw [g.sq];field_simp
  rw [←g.dif,g.sq]
  unfold Bound0y.diff
  push_cast
  field_simp
  ring

theorem Site.extra (g : Site h r O w x t ρ E ξ) :
    cb m r w=(tbB m r:ℂ) ∧ cd m r w=w*((Label0z.D m r/m.a:ℝ):ℂ) := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  unfold cb cd tbB Label0z.D
  rw [g.sq]
  push_cast
  constructor <;> field_simp <;> ring

theorem Site.norms (g : Site h r O w x t ρ E ξ) :
    cf m r w=(tcF m r:ℂ) ∧ cm m r w=(Label0z.M m r:ℂ) ∧
    cc m r w=(m.b:ℂ)*r.K₀ ∧ cl m w=(m.b:ℂ)*m.lam := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  unfold cf cm cc cl tcF Label0z.F Label0z.M
  rw [g.sq]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem Site.nonzero (g : Site h r O w x t ρ E ξ) (a : Position h O w x t)
    (v : a.U≠0 ∨ a.T≠0) : cu a≠0 ∨ cv a≠0 := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  rcases v with v|v
  · exact .inl (div_ne_zero (mul_ne_zero (mul_ne_zero g.nt v) g.nw) na)
  · exact .inr (div_ne_zero (mul_ne_zero v (pow_ne_zero _ g.nw)) na)

end QSR.Integration.Ord.AxisField.Lower.FastTc
