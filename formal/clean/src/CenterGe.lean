import TagGe
import InputGe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w t : ℂ} {r : Remaining}

structure Center (h : Ready u m) (r : Remaining) (O : ValuationSubring K) (w t : ℂ) : Prop where
  co : ConstantsIn O
  st : Equal0v.Stationary h r O co (putConstant co w) (putConstant co w) (putConstant co t)
  nt : t≠0
  nw : w≠0
  sq : w^2= -(m.a:ℂ)*m.b
  xi : (ShearGd.datum m r : ℂ)=2+72*t^2
  pr : profile m r

theorem pick (co : ConstantsIn O) (x : ResidueField O) (u : ℂ) (s : x^2=putConstant co u) :
    ∃ y : ℂ, x=putConstant co y := by
  obtain ⟨y,p⟩ := IsAlgClosed.exists_pow_nat_eq u (n:=2) (by decide)
  rw [←p,map_pow] at s
  have h : (x-putConstant co y)*(x+putConstant co y)=0 := by linear_combination s
  rcases mul_eq_zero.mp h with h|h
  · exact ⟨y,sub_eq_zero.mp h⟩
  exact ⟨-y,by rw [map_neg];exact eq_neg_of_add_eq_zero_left h⟩

theorem center {co : ConstantsIn O} {v T : ResidueField O}
    (st : Equal0v.Stationary h r O co v v T) (nt : T≠0) (pr : profile m r) :
    ∃ w t, Center h r O w t ∧ T=putConstant co t := by
  letI : CharZero (ResidueField O) := co.characteristic
  have sq : v^2=putConstant co (-(m.a:ℂ)*m.b) := by
    rw [neg_mul,map_neg];exact st.base.sq
  have x : putConstant co (ShearGd.datum m r : ℂ)=2+72*T^2 := by
    apply mul_right_cancel₀ st.base.nw
    linear_combination connect st pr
  have e : T^2=putConstant co (((ShearGd.datum m r : ℂ)-2)/72) := by
    rw [map_div₀,map_sub,map_ofNat,map_ofNat,x]
    ring
  obtain ⟨w,rfl⟩ := pick co v _ sq
  obtain ⟨t,rfl⟩ := pick co T _ e
  refine ⟨w,t,⟨co,st,fun h=>nt (by rw [h,map_zero]),
    fun z=>st.base.nw (by rw [z,map_zero]),?_,?_,pr⟩,rfl⟩
  · apply (putConstant co).injective
    rw [map_pow];exact sq
  · apply (putConstant co).injective
    rw [map_add,map_mul,map_pow,map_ofNat,map_ofNat];exact x

theorem Center.parameters (g : Center h r O w t) :
    (m.b:ℂ)= -w^2/m.a ∧
    (r.p₂ 0:ℂ)=30*t^2-1-w^2*m.lam/(2*m.a) ∧
    (r.p₂ 1:ℂ)=0 ∧
    (r.p₂ 2:ℂ)=(3-24*t^2)*(m.a:ℂ)^2/w^2+m.a*m.lam/2 := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have nb := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  have pa : (r.p₂ 0:ℂ)=(5*(ShearGd.datum m r:ℂ)-22)/12+(m.b:ℂ)*m.lam/2 := by
    have h0 : r.p₂ 0 = (5*ShearGd.datum m r-22)/12+m.b*m.lam/2 := by
      unfold ShearGd.datum
      rw [show 2*m.b*r.p₂ 2/m.a=2*(m.b*r.p₂ 2/m.a) by ring]
      exact g.pr.2.1
    rw [h0]
    push_cast
    ring
  have pb : (m.b:ℂ)*r.p₂ 2/m.a=((ShearGd.datum m r:ℂ)-11)/3+(m.b:ℂ)*m.lam/2 := by
    have h0 : m.b*r.p₂ 2/m.a = (ShearGd.datum m r-11)/3+m.b*m.lam/2 := by
      unfold ShearGd.datum
      rw [show 2*m.b*r.p₂ 2/m.a=2*(m.b*r.p₂ 2/m.a) by ring]
      exact g.pr.2.2
    exact_mod_cast h0
  rw [g.xi] at pa pb
  refine ⟨?_,?_,?_,?_⟩
  · rw [g.sq]
    field_simp
  · rw [pa,g.sq]
    field_simp
    ring
  · rw [show r.p₂ 1=0 from g.pr.1,Complex.ofReal_zero]
  · rw [g.sq]
    field_simp at pb ⊢
    linear_combination -(m.a:ℂ)*pb/3

theorem Center.eta (g : Center h r O w t) : Reduces O (k h)⁻¹ 0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  exact (small_iff (inv_ne_zero nk)).mpr (by rw [inv_inv];exact g.st.base.out)

theorem Center.shear (g : Center h r O w t) :
    Reduces O (k h*(W h-c w)) (putConstant g.co (-2*(m.a:ℂ)*t/w)) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nw := g.st.base.nw
  obtain ⟨z,rz,eq⟩ := Spectrum0x.scaled g.st.base g.st.rx g.st.rt (.inl rfl)
  have id : c w^2 = -q68 h := by
    unfold c q68
    rw [←map_pow,g.sq,map_mul,map_neg,neg_mul]
  have a := (g.co.specialize (m.a:ℂ)).pow 2
  have sm := (g.eta.pow 3).mul a
  rw [zero_pow (by decide : 3≠0),zero_mul] at sm
  have nr : putConstant g.co w+putConstant g.co w≠0 := by
    rw [←two_mul]
    exact mul_ne_zero two_ne_zero nw
  have rs := (rz.sub sm).div (g.st.base.shear.add (g.co.specialize w)) nr
  rw [sub_zero] at rs
  convert rs using 1
  · apply (eq_div_iff (g.st.base.shear.add (g.co.specialize w) |>.nonzero nr)).mpr
    rw [P_expand]
    change k h * (W h-c w) * (W h + c w)=_
    have z0 : (W h-c w)*(W h+c w)=W h^2+q68 h := by rw [mul_comm,←sq_sub_sq,id,sub_neg_eq_add]
    rw [mul_assoc,z0, show realInclusion m.a=algebraMap ℂ K (m.a:ℂ) from rfl]
    unfold U₀
    field_simp
    ring
  · rw [map_div₀,map_mul,map_mul,map_neg,map_ofNat]
    field_simp
    linear_combination eq

end QSR.Integration.Ord.AxisField.Lower.FastGe
