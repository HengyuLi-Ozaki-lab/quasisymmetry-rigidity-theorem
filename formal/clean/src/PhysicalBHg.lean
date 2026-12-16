import RowsBHg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 145000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

variable {w x t : ℂ} {r : Remaining}


open FastGe FastTc
def FixedHg (m : Mark Ω B Ψ) (r : Remaining) : Prop :=
    tcF m r = 24363/4096 ∧ Label0z.M m r = 100262629243/1392185344 ∧
    m.b*m.lam = -30421177892942284/857461764032775 ∧ m.b*r.K₀ = -72008737526492039557/651670940664909000 ∧
    r.p₂ 0 = -1390985091363552413/54877552898097600 ∧ m.b*r.p₂ 2/m.a = -720787667720743069/27438776449048800 ∧ Label0z.D m r = 0

theorem pin (g : FastTc.Seven h r O w x t) (rows : FieldRows h r)
    (xi : Bound0y.tag m r = -7796/583) (p : CommonTD.H2 m r = -3842240/339889) : FixedHg m r := by
  have u := (FastTc.seven_labels g rows).1
  have v := FastTf.seven g.zero u
  have b := FastTf.offset m r
  rw [xi,p] at v
  rw [xi,u.1] at b
  have l : m.b*m.lam = -30421177892942284/857461764032775 := by linear_combination -229432*v/2461239
  have c0 := FastTc.cfgK g rows
  have d0 := u.2.2.2
  rw [l,b] at c0 d0
  have y : m.b*r.p₂ 2/m.a = -720787667720743069/27438776449048800 := by
    unfold tbB at b
    rw [l] at b
    linear_combination b/2
  refine ⟨u.2.2.1,?_,l,?_,?_,y,u.2.1⟩
  · linear_combination d0/120405913600
  · linear_combination c0/1675570575000
  · have z := u.1
    unfold Bound0y.diff at z
    rw [y] at z
    linear_combination z

theorem constants (g : FastTc.Seven h r O w x t) (k0 : FixedHg m r) :
    (m.b:ℂ)= -w^2/m.a ∧
    (m.lam:ℂ)=30421177892942284*m.a/(857461764032775*w^2) ∧
    (r.K₀:ℂ)=72008737526492039557*m.a/(651670940664909000*w^2) ∧
    (r.p₂ 0:ℂ)= -1390985091363552413/54877552898097600 ∧
    (r.p₂ 1:ℂ)=0 ∧
    (r.p₂ 2:ℂ)=720787667720743069*(m.a:ℂ)^2/(27438776449048800*w^2) ∧
    (r.m₂ 0:ℂ)=-333909186108823901743/222437014413622272000+r.m₂ 2*w^2/(m.a:ℂ)^2 ∧
    (r.f₃ 0:ℂ)=17262409201113487443061/333655521620433408000+
      w^2*(-(r.f₃ 2:ℂ)+6*r.m₂ 2)/(m.a:ℂ)^2 ∧
    (r.f₃ 1:ℂ)=3*r.m₂ 1-w^2*r.f₃ 3/(m.a:ℂ)^2 := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have nw := g.nw
  obtain ⟨F,M,L,C,p0,d0,f0⟩ := k0
  have b : (m.b:ℂ)= -w^2/m.a := by rw [g.sq];field_simp
  have p : (r.p₂ 0:ℂ) = -1390985091363552413/54877552898097600 := by rw [p0]; push_cast <;> rfl
  have q : (r.p₂ 1:ℂ)=0 := by rw [g.zero,Complex.ofReal_zero]
  have d : (r.p₂ 2:ℂ)=720787667720743069*(m.a:ℂ)^2/(27438776449048800*w^2) := by
    have z : (m.b:ℂ)*r.p₂ 2/m.a = -720787667720743069/27438776449048800 := by exact_mod_cast d0
    rw [b] at z
    field_simp at z ⊢
    linear_combination z
  have f : (r.f₃ 1:ℂ)=3*r.m₂ 1-w^2*r.f₃ 3/(m.a:ℂ)^2 := by
    have z : (r.f₃ 1:ℂ)-3*r.m₂ 1-(m.b:ℂ)/m.a*r.f₃ 3=0 := by
      unfold Label0z.D at f0
      exact_mod_cast f0
    rw [b] at z
    field_simp at z ⊢
    linear_combination z
  obtain ⟨ff,mm,cc0,ll⟩ := g.norms
  rw [F] at ff
  rw [M] at mm
  rw [←Complex.ofReal_mul,C] at cc0
  rw [←Complex.ofReal_mul,L] at ll
  push_cast at ff mm cc0 ll
  have cl0 : (m.lam:ℂ)=30421177892942284*m.a/(857461764032775*w^2) := by
    unfold cl at ll
    field_simp at ll ⊢
    linear_combination ll
  have ck0 : (r.K₀:ℂ)=72008737526492039557*m.a/(651670940664909000*w^2) := by
    unfold cc at cc0
    field_simp at cc0 ⊢
    linear_combination cc0
  unfold cl at ll
  unfold cc at cc0
  have m0 : (r.m₂ 0:ℂ)=-333909186108823901743/222437014413622272000+r.m₂ 2*w^2/(m.a:ℂ)^2 := by
    unfold cm at mm
    linear_combination mm/2+cc0/2-ll/2
  refine ⟨b,cl0,ck0,p,q,d,m0,?_,f⟩
  unfold cf at ff
  linear_combination ff/6-cc0/2+3*m0

end QSR.Integration.Ord.AxisField.Lower.FastHgB
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 145000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open FastGe
variable {w x t : ℂ} {r : Remaining}

theorem chart_square (g : FastTc.Seven h r O w x t) :
    32*c t^2=1 := by
  have e : 32*t^2=1 := by rw [g.e];norm_num
  simpa only [map_mul,map_pow,map_ofNat,map_one] using congrArg (algebraMap ℂ K) e

theorem chart_basis (g : FastTc.Seven h r O w x t) :
    basis (env h r w t)≠0 :=
  mul_ne_zero ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)) ((map_ne_zero _).mpr g.nw)

theorem chart_eq (g : FastTc.Seven h r O w x t) :
    FastGg.value (env h r w t) squareJet=0 := by
  change -((1:ℕ):K)/((32:ℕ):K)+c t^2=0
  push_cast
  linear_combination chart_square g/32

theorem chart_scale (g : FastTc.Seven h r O w x t) :
    32*axisS h w t*(c t*(c w)^2)/c m.a=(k h)⁻¹ := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nw : c w≠0 := (map_ne_zero _).mpr g.nw
  have na : c m.a≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have mt := chart_square g
  unfold axisS
  rw [show c (t*m.a/w^2)=c t*c m.a/(c w)^2 from by unfold c;rw [map_div₀,map_mul,map_pow]]
  field_simp
  linear_combination c m.a*(c w)^2*k h*mt

theorem chart_t (g : FastTc.Seven h r O w x t) (j : ℕ) :
    axisT h w t j*(c t*(c w)^j)=δ^[j] (torque h)/k h := by
  have nw : c w≠0 := (map_ne_zero _).mpr g.nw
  have mt := chart_square g
  unfold axisT
  rw [show 32*c t*(δ^[j] (torque h)/k h)/(c w)^j*(c t*(c w)^j)=
      (32*c t^2)*(δ^[j] (torque h)/k h) by
        rw [mul_comm (c t) ((c w)^j),←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ nw)]
        ring,mt,one_mul]

theorem chart_x (g : FastTc.Seven h r O w x t) (j : ℕ) :
    axisX h w j*(c w)^(j+1)=δ^[j] (X h) :=
  div_mul_cancel₀ _ (pow_ne_zero _ ((map_ne_zero _).mpr g.nw))

end QSR.Integration.Ord.AxisField.Lower.FastHgB
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 145000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open FastGe
variable {w x t : ℂ} {r : Remaining}

theorem align (g : FastTc.Seven h r O w x t) (labels : FixedHg m r) (i : ℕ) :
    FastGg.value (env h r w t) (actualJet i) = readW0q h r (FastGg.coord i) := by
  obtain ⟨b,l,Kc,p,q,v,j0,f,f1⟩ := constants g labels
  have nw : c w≠0 := (map_ne_zero _).mpr g.nw
  by_cases y : i≤25
  · interval_cases i
    · change ((32:ℕ):K)*axisS h w t*(c t*(c w)^2)/c m.a=(k h)⁻¹
      rw [Nat.cast_ofNat];exact chart_scale g
    · rfl
    · change -((1:ℕ):K)*c w^2/c m.a=c m.b
      rw [b,Nat.cast_one,neg_one_mul]
      unfold c
      rw [map_div₀,map_neg,map_pow]
    · change ((30421177892942284:ℕ):K)*c m.a/(((857461764032775:ℕ):K)*(c w)^2)=c m.lam
      rw [l];unfold c;rw [map_div₀,map_mul,map_mul,map_pow,map_ofNat,map_ofNat,Nat.cast_ofNat,Nat.cast_ofNat]
    · change ((72008737526492039557:ℕ):K)*c m.a/(((651670940664909000:ℕ):K)*(c w)^2)=c r.K₀
      rw [Kc];unfold c;rw [map_div₀,map_mul,map_mul,map_pow,map_ofNat,map_ofNat,Nat.cast_ofNat,Nat.cast_ofNat]
    · change -((1390985091363552413:ℕ):K)/((54877552898097600:ℕ):K)=c (r.p₂ 0)
      rw [p];unfold c;rw [map_div₀,map_neg,map_ofNat,map_ofNat,Nat.cast_ofNat,Nat.cast_ofNat]
    · change ((0:ℕ):K)=c (r.p₂ 1)
      rw [q,Nat.cast_zero];exact (map_zero _).symm
    · change ((720787667720743069:ℕ):K)*c m.a^2/(((27438776449048800:ℕ):K)*(c w)^2)=c (r.p₂ 2)
      rw [v];unfold c;simp only [map_div₀,map_mul,map_pow,map_ofNat,Nat.cast_ofNat]
    · change -((333909186108823901743:ℕ):K)/((222437014413622272000:ℕ):K)+
        c (r.m₂ 2)*(c w)^2/(c m.a)^2=c (r.m₂ 0)
      rw [j0];unfold c;simp only [map_neg,map_add,map_div₀,map_mul,map_pow,map_ofNat,Nat.cast_ofNat]
    · rfl
    · rfl
    · change ((17262409201113487443061:ℕ):K)/((333655521620433408000:ℕ):K)+
        c w^2*(-((1:ℕ):K)*c (r.f₃ 2)+((6:ℕ):K)*c (r.m₂ 2))/(c m.a)^2=c (r.f₃ 0)
      rw [f,Nat.cast_one,neg_one_mul];unfold c;simp only [map_add,map_div₀,map_mul,map_pow,map_neg,map_ofNat,Nat.cast_ofNat]
    · change ((3:ℕ):K)*c (r.m₂ 1)+ -((1:ℕ):K)*(c (r.f₃ 3)*c w^2)/c m.a^2=c (r.f₃ 1)
      rw [f1];unfold c;simp only [map_add,map_sub,map_div₀,map_mul,map_pow,map_neg,map_ofNat,Nat.cast_ofNat,Nat.cast_one]
      ring
    · rfl
    · rfl
    · rfl
    · exact div_mul_cancel₀ _ nw
    · have z := chart_x g 0
      rw [Nat.zero_add,pow_one] at z
      exact z
    · exact chart_x g 1
    · exact chart_x g 2
    · exact chart_x g 3
    · exact chart_x g 4
    · have z := chart_t g 0
      rw [pow_zero,mul_one] at z
      exact z
    · have z := chart_t g 1
      rw [pow_one,mul_comm (c t) (c w)] at z
      exact z
    · exact chart_t g 2
    · exact chart_t g 3
  unfold actualJet FastGg.coord
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact chart_t g 4

end QSR.Integration.Ord.AxisField.Lower.FastHgB
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 145000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open FastGe
variable {w x t : ℂ} {r : Remaining}

theorem transfer (g : FastTc.Seven h r O w x t) (labels : FixedHg m r)
    (old new : Expr68) (den : ℕ) (sc rem : Term55) (u : ℂ) (nu : u≠0)
    (eq : FastGg.value (env h r w t) sc=c u)
    (small : Reduces O (k h^5*FastGg.source h r old) 0)
    (ok : check old new actualJet unitJet den sc squareJet rem=true) :
    tiny O (axisS h w t) (new.read (entries h r w t)) := by
  have law := check_eq h r old new actualJet unitJet den sc squareJet rem _
    (chart_basis g) (align g labels) (chart_eq g) ok
  have chh : (fun i => FastGg.value (env h r w t) (unitJet i)) = entries h r w t :=
    FastGg.chart_read h r w t
  rw [eq,chh] at law
  have nu0 : c u≠0 := (map_ne_zero _).mpr nu
  have bound : (den:K)/(c u*c (t*m.a/w^2)^5)∈O := by
    have z := g.co ((den:ℂ)/(u*(t*m.a/w^2)^5))
    rw [map_div₀,map_natCast,map_mul,map_pow] at z
    exact z
  unfold tiny axisS
  convert smulW1f small bound using 1
  rw [div_pow,div_div_eq_mul_div]
  rw [show k h^5*FastGg.source h r old*((den:K)/(c u*c (t*m.a/w^2)^5))
      = k h^5*((den:K)*FastGg.source h r old)/(c u*c (t*m.a/w^2)^5) by ring,law]
  rw [←mul_assoc,mul_comm (k h^5) (c u),mul_assoc, mul_div_mul_left _ _ nu0]
  ring

theorem physical (g : FastTc.Seven h r O w x t) (labels : FixedHg m r)
    (rows : FieldRows h r) :
    tiny O (axisS h w t) (unitR.read (entries h r w t)) ∧
    tiny O (axisS h w t) (unitH.read (entries h r w t)) ∧
    tiny O (axisS h w t) (unitJ.read (entries h r w t)) := by
  have b := g.st.base
  have mt := as_member g.st.rt
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have nw := pow_ne_zero 2 g.nw
  have na2 := pow_ne_zero 2 na
  refine ⟨transfer g labels row5R unitR denR scaleR quotR ((m.a:ℂ)*w^2)
    (mul_ne_zero na nw) ?_ (row5R_small r rows b mt) validR,
    transfer g labels row5H unitH denH scaleH quotH (12*t*((m.a:ℂ)^2*w^2))
      (mul_ne_zero (mul_ne_zero (by norm_num) g.nt) (mul_ne_zero na2 nw)) ?_
      (row5H_small r rows b mt) validH,
    transfer g labels row5J unitJ denJ scaleJ quotJ ((m.a:ℂ)^2*w^2)
      (mul_ne_zero na2 nw) ?_ (row5J_small r rows b mt) validJ⟩
  · change c m.a*c w^2=_
    unfold c;rw [map_mul,map_pow]
  · change ((12:ℕ):K)*c t*(c m.a^2*c w^2)=_
    unfold c;simp only [map_mul,map_pow,map_ofNat,Nat.cast_ofNat]
  · change c m.a^2*c w^2=_
    unfold c;simp only [map_mul,map_pow]

end QSR.Integration.Ord.AxisField.Lower.FastHgB
end
