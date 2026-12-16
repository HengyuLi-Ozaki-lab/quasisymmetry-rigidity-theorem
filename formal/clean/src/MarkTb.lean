import DriftTb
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


variable {co : ConstantsIn O} {W₁ X₁ T₁ : ResidueField O}
theorem evenTb (s : Equal0v.Stationary h r O co W₁ X₁ T₁) {n : ℂ}
    (x : X₁=putConstant co n*W₁) :
    putConstant co (Bound0y.diff m r:ℂ) =
      2*putConstant co n + (8*putConstant co n-2)*T₁^2+
      W₁*putConstant co ((r.p₂ 1:ℂ)/m.a) := by
  letI : CharZero (ResidueField O) := co.characteristic
  let i := putConstant co
  have nw := s.base.nw
  have sq : W₁^2= -(i (m.a:ℂ)*i (m.b:ℂ)) := by rw [←map_mul];exact s.base.sq
  have ev : i (m.b:ℂ)*(i (m.a:ℂ)*i (r.p₂ 0:ℂ)-i (m.b:ℂ)*i (r.p₂ 2:ℂ)-i (r.p₂ 1:ℂ)*W₁)+
           2*W₁*X₁+2*T₁^2*W₁*(4*X₁-W₁)=0 := s.even
  rw [x] at ev
  apply mul_left_cancel₀ (show i (m.a:ℂ)*i (m.b:ℂ)≠0 by
    rw [←neg_ne_zero,←sq];exact pow_ne_zero 2 nw)
  simp only [Bound0y.diff,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
    map_sub,map_mul,map_div₀]
  have na : i (m.a:ℂ)≠0 := (map_ne_zero i).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have a1 := div_mul_cancel₀ (i (m.b:ℂ)*i (r.p₂ 2:ℂ)) na
  have a2 := div_mul_cancel₀ (i (r.p₂ 1:ℂ)) na
  unfold i at *
  linear_combination ev - (2*putConstant co n+(8*putConstant co n-2)*T₁^2)*sq -
    putConstant co (m.b:ℂ)*a1 - W₁*putConstant co (m.b:ℂ)*a2

theorem freeTb (st : Equal0v.Stationary h r O co W₁ W₁ T₁) (nt : T₁≠0) :
    ∃ w t, FreeTb h r O w t ∧ W₁=putConstant co w ∧ T₁=putConstant co t := by
  letI : CharZero (ResidueField O) := co.characteristic
  have sq : W₁^2=putConstant co (-(m.a:ℂ)*m.b) := by
    rw [neg_mul,map_neg];exact st.base.sq
  obtain ⟨w,rfl⟩ := pick co W₁ _ sq
  have a := evenTb st (n:=1) (by rw [map_one,one_mul])
  have e : T₁^2=putConstant co (((Bound0y.diff m r:ℂ)-2-w*((r.p₂ 1:ℂ)/m.a))/6) := by
    rw [map_one] at a
    rw [map_div₀,map_sub,map_sub,map_mul,map_ofNat,map_ofNat]
    linear_combination -a/6
  obtain ⟨t,rfl⟩ := pick co T₁ _ e
  refine ⟨w,t,⟨co,st,fun h=>nt (by rw [h,map_zero]),fun z=>st.base.nw (by rw [z,map_zero]),?_⟩,rfl,rfl⟩
  apply (putConstant co).injective
  rw [map_pow];exact sq

theorem FreeTb.parameters (s : FreeTb h r O w t) :
    (m.b:ℂ)= -w^2/m.a ∧
    (r.p₂ 0:ℂ)=6*t^2+2-w^2*r.p₂ 2/(m.a:ℂ)^2+w*(r.p₂ 1:ℂ)/m.a := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  have a := evenTb s.st (n:=1) (by rw [map_one,one_mul])
  rw [map_one] at a
  have e : (Bound0y.diff m r:ℂ)=6*t^2+2+w*((r.p₂ 1:ℂ)/m.a) := by
    apply (putConstant s.co).injective
    rw [map_add,map_add,map_mul,map_mul,map_pow,map_ofNat,map_ofNat]
    linear_combination a
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have b : (m.b:ℂ)= -w^2/m.a := by rw [s.sq];field_simp
  refine ⟨b,?_⟩
  simp only [Bound0y.diff,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,b] at e
  rw [sub_eq_iff_eq_add.mp e]
  ring

theorem FreeTb.fixed_fr (s : FreeTb h r O w t) (g : Position h O w w t)
    (e : g.θ=0) (z : g.S=0) : Fixed (g.σ r) tb_frac := by
  obtain ⟨b,p⟩ := s.parameters
  intro j
  unfold tb_frac
  split_ifs <;> first | rfl | subst j
  · change ((0:ℕ):ℂ)=g.θ
    rw [e,Nat.cast_zero]
  · change ((0:ℕ):ℂ)=g.S
    rw [z,Nat.cast_zero]
  · rfl
  · change ((6:ℕ):ℂ)*t^2+((2:ℕ):ℂ)-w^2*r.p₂ 2/(m.a:ℂ)^2+w*(r.p₂ 1:ℂ)/m.a=(r.p₂ 0:ℂ)
    simpa only [Nat.cast_ofNat] using p.symm
  · exact b.symm

theorem FreeTb.fixed_un (s : FreeTb h r O w t) (g : Position h O w w t)
    (e : g.θ=1) (u : g.d=1) (z : g.S= -2*(m.a:ℂ)*t/w) : Fixed (g.σ r) tb_whole := by
  obtain ⟨b,p⟩ := s.parameters
  intro j
  unfold tb_whole
  split_ifs <;> first | rfl | subst j
  · change ((1:ℕ):ℂ)=g.d
    rw [u,Nat.cast_one]
  · change ((1:ℕ):ℂ)=g.θ
    rw [e,Nat.cast_one]
  · change -((2:ℕ):ℂ)*m.a*t/w=g.S
    simpa only [Nat.cast_ofNat] using z.symm
  · rfl
  · change ((6:ℕ):ℂ)*t^2+((2:ℕ):ℂ)-w^2*r.p₂ 2/(m.a:ℂ)^2+w*(r.p₂ 1:ℂ)/m.a=(r.p₂ 0:ℂ)
    simpa only [Nat.cast_ofNat] using p.symm
  · exact b.symm

end QSR.Integration.Ord.AxisField.Lower.FastGe
