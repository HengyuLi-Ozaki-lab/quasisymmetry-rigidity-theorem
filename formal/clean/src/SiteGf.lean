import MethodGf
import FinalGe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGf
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}


variable {r : Remaining} {ρ E ξ : ℂ}
open Spectrum0x

structure Spot (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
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
  xi : (ShearGd.datum m r : ℂ)=ξ
  pr : profile m r
  lab : Strong0aa.StrongLabels m r
  shear : Reduces O (k h*(W h-c w)) (putConstant co (-2*(m.a:ℂ)*t/((2-ρ)*w)))

theorem extract {co : ConstantsIn O} {v y T p : ResidueField O} [CharZero (ResidueField O)]
    (st : Equal0v.Stationary h r O co v y T) (nt : T≠0) (nx : y≠0)
    (pr : profile m r) (lab : Strong0aa.StrongLabels m r)
    (rp : Reduces O (P h/k h) p) (eq : (y-2*v)*p=4*putConstant co (m.a:ℂ)*v*T)
    (nr : 2-ρ≠0) (mx : y=putConstant co ρ*v) (e : T^2=putConstant co E)
    (xi : (ShearGd.datum m r : ℂ)=ξ) :
    ∃ w x t : ℂ, Spot h r O w x t ρ E ξ := by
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
    fun z=>st.base.nw (by rw [z,map_zero]),nx,nr,rfl,sq0,?_,xi,pr,lab,?_⟩⟩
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

theorem Spot.tangent (g : Spot h r O w x t ρ E ξ) : FastGe.Tangent h O w x t :=
  ⟨g.co,g.st.base,g.st.rx,g.st.rt,g.nx,as_member g.shear⟩

end QSR.Integration.Ord.AxisField.Lower.FastGf
