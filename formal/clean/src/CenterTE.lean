import RulesTE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTE
open FaceZ





open Time0s Time0t EndW0r FastGe Spectrum0x
variable {w x t : ℂ} {r : Remaining}


structure LocalTE (h : Ready u m) (r : Remaining) (O : ValuationSubring K) (w t : ℂ) : Prop where
  co : ConstantsIn O
  st : Equal0v.Stationary h r O co (putConstant co w) (putConstant co w) (putConstant co t)
  nt : t≠0
  nw : w≠0
  sq : w^2= -(m.a:ℂ)*m.b

theorem LocalTE.parameters (s : LocalTE h r O w t) :
    (m.b:ℂ)= -w^2/m.a ∧
    (r.p₂ 1:ℂ)=(m.a:ℂ)*(r.p₂ 0-2-6*t^2)/w+r.p₂ 2*w/m.a := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have nb := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  have nw := s.nw
  have ev : (m.b:ℂ)*((m.a:ℂ)*r.p₂ 0-(m.b:ℂ)*r.p₂ 2-r.p₂ 1*w)+2*w*w+2*t^2*w*(4*w-w)=0 := by
    apply (putConstant s.co).injective
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
    exact s.st.even
  have k0 : (m.a:ℂ)*r.p₂ 0-(m.b:ℂ)*r.p₂ 2-r.p₂ 1*w-2*m.a*(1+3*t^2)=0 := by
    apply mul_left_cancel₀ nb
    linear_combination ev-(2+6*t^2)*s.sq
  refine ⟨?_,?_⟩
  · rw [s.sq]
    field_simp
  field_simp
  linear_combination -(m.a:ℂ)*k0-(r.p₂ 2:ℂ)*s.sq

theorem LocalTE.eta (g : LocalTE h r O w t) : Reduces O (k h)⁻¹ 0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  exact (small_iff (inv_ne_zero nk)).mpr (by rw [inv_inv];exact g.st.base.out)

theorem LocalTE.shear (g : LocalTE h r O w t) :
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

theorem LocalTE.tangent {r : Remaining} (s : LocalTE h r O w t) : FastGe.Tangent h O w w t :=
  ⟨s.co,s.st.base,s.st.rx,s.st.rt,s.st.base.nw,as_member s.shear⟩


end CommonTE
end QSR.Integration.Ord.AxisField.Lower
