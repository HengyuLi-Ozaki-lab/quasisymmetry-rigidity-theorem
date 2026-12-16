import CarryGe
import RulesTb
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}

variable {r : Remaining}

structure FreeTb (h : Ready u m) (r : Remaining) (O : ValuationSubring K) (w t : ℂ) : Prop where
  co : ConstantsIn O
  st : Equal0v.Stationary h r O co (putConstant co w) (putConstant co w) (putConstant co t)
  nt : t≠0
  nw : w≠0
  sq : w^2= -(m.a:ℂ)*m.b

theorem FreeTb.eta (g : FreeTb h r O w t) : Reduces O (k h)⁻¹ 0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  exact (small_iff (inv_ne_zero nk)).mpr (by rw [inv_inv];exact g.st.base.out)

theorem FreeTb.shear (g : FreeTb h r O w t) :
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

theorem FreeTb.tangent {r : Remaining} (s : FreeTb h r O w t) : Tangent h O w w t :=
  ⟨s.co,s.st.base,s.st.rx,s.st.rt,s.st.base.nw,as_member s.shear⟩

theorem FreeTb.readRem (s : FreeTb h r O w t) :
    Reduces O (remShear h w)
      (putConstant s.co ((m.a:ℂ)*m.lam-(headRate m.a w t)^2)) := by
  have v := (s.co.specialize ((m.a:ℂ)^2)).mul (s.eta.pow 2)
  rw [zero_pow (by decide : 2≠0),mul_zero] at v
  unfold remShear
  rw [map_sub,map_pow]
  have y := ((s.co.specialize ((m.a:ℂ)*m.lam)).sub (s.shear.pow 2)).sub v
  rw [sub_zero] at y
  exact y

theorem FreeTb.shifted (s : FreeTb h r O w t) :
    δ (shearChange h w-c (headRate m.a w t)) =
      -c w*(shearChange h w-c (headRate m.a w t))+
      (X h-c w)*shearChange h w-c (2*(m.a:ℂ))*(torque h/k h-c t)+
      (k h)⁻¹*remShear h w := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nw : c w≠0 := (map_ne_zero_iff (algebraMap ℂ K) (algebraMap ℂ K).injective).mpr s.nw
  have id : c w^2 = -q68 h := by
    unfold c q68
    rw [←map_pow,s.sq,map_mul,map_neg,neg_mul]
  have dw : δ (W h) = c m.a*c m.lam/k h^2-(c m.a)^2/k h^4-
      2*(c m.a*torque h/k h^2)+c w^2-W h^2 := by
    rw [id]
    change δ (W h) = realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
      2*(realInclusion m.a*torque h/k h^2)+ -q68 h-W h^2
    have law : δ (W h)+q68 h+W h^2=
        realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-2*(realInclusion m.a*torque h/k h^2) := shear_law h
    linear_combination law
  have f (a : ℂ) : δ (c a)=0 := Derivation.map_algebraMap δ a
  unfold remShear shearChange headRate
  rw [map_sub,f,sub_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_sub,f,sub_zero,dw]
  simp only [c,map_div₀,map_mul,map_neg,map_ofNat,map_pow,X] at nw ⊢
  field_simp
  ring

theorem FreeTb.readChange (s : FreeTb h r O w t)
    (sm : short h O (X h-c w) ∧ short h O (torque h/k h-c t)) :
    short h O (shearChange h w-c (headRate m.a w t)) := by
  let z := shearChange h w-c (headRate m.a w t)
  have mz : z ∈ intrinsic h := by
    have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    exact sub_mem (mul_mem (intrinsic_jets h 0).1
      (sub_mem (l (first_coords h).2.1) ((intrinsic h).algebraMap_mem _))) ((intrinsic h).algebraMap_mem _)
  have sz : Reduces O z 0 := by
    have e := s.shear.sub (s.co.specialize (-2*(m.a:ℂ)*t/w))
    rw [sub_self] at e
    exact e
  by_contra n
  have nc : ¬short h O z := n
  have nz := (dominant h O nc).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have se := short_of_big h O s.eta (z:=(k h)⁻¹) (by rw [mul_inv_cancel₀ nk];exact O.one_mem)
  have a := smulW1f (short_ratio nc sm.1) (as_member s.shear)
  have b := smulW1f (short_ratio nc sm.2) (s.co (2*(m.a:ℂ)))
  have d := smulW1f (short_ratio nc se) (as_member s.readRem)
  have v : Reduces O (δ z/z) (putConstant s.co (-w)) := by
    have e := ((((s.co.specialize w).neg.add a).sub b).add d)
    rw [add_zero,sub_zero,add_zero,←map_neg] at e
    have eq : δ z= -c w*z+(X h-c w)*shearChange h w-
        c (2*(m.a:ℂ))*(torque h/k h-c t)+(k h)⁻¹*remShear h w := s.shifted
    rw [eq]
    convert e using 1
    unfold shearChange c
    field_simp
    ring
    rw [map_neg]
  obtain ⟨q,_,lt,g⟩ := s.tangent.slope mz sz nc
  have h := (putConstant s.co).injective (v.unique g)
  have r : (1:ℂ)=(q:ℂ) := by
    apply mul_right_cancel₀ s.nw
    linear_combination -h
  have p : (1:ℚ)=q := by exact_mod_cast r
  linarith

theorem FreeTb.riccati (s : FreeTb h r O w t) (g : Position h O w w t)
    (M : g.p.M=k h) (sm : short h O (X h-c w) ∧ short h O (torque h/k h-c t)) :
    2*g.T*w^2=m.lam*w^2-4*(m.a:ℂ)*t^2-2*g.U*t*w := by
  let z := shearChange h w-c (headRate m.a w t)
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have mz : z ∈ intrinsic h := by
    have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    exact sub_mem (mul_mem mk
      (sub_mem (l (first_coords h).2.1) ((intrinsic h).algebraMap_mem _))) ((intrinsic h).algebraMap_mem _)
  have dz : δ z= -c w*z+(X h-c w)*shearChange h w-
        c (2*(m.a:ℂ))*(torque h/k h-c t)+(k h)⁻¹*remShear h w := s.shifted
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=k h*X h := by unfold X;field_simp
  have kd : δ (k h*z)= k h*((X h-c w)*z)+k h*((X h-c w)*z)+
      c (headRate m.a w t)*(k h*(X h-c w))-c (2*(m.a:ℂ))*(k h*(torque h/k h-c t))+remShear h w := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dk,dz]
    unfold z
    field_simp
    ring
  have su : Reduces O (k h*((X h-c w)*z)) 0 := short_cross sm.1 (s.readChange sm)
  have rate := g.p.Λ.kill (mul_mem mk mz)
  have vx := g.vx.value
  have vt := g.vt.value
  rw [M] at vx vt
  rw [kd,map_add,map_sub,map_add,map_add,g.p.Λ.tiny su,zero_add,zero_add,
    g.p.Λ.scale,g.p.Λ.scale,vx,vt,project_value g.p.Λ s.readRem] at rate
  unfold headRate at rate
  have nw := s.nw
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  field_simp at rate
  apply mul_left_cancel₀ (mul_ne_zero na nw)
  linear_combination -rate

end QSR.Integration.Ord.AxisField.Lower.FastGe
