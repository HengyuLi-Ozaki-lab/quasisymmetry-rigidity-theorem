import InputGi

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGi
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 145000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
open FastGe
open FastGg (value value_term value_spec check axisX axisZ)
variable {w : ℂ} {r : Remaining}

theorem align (h : Ready u m) (g : w≠0) (sq : w^2= -(m.a:ℂ)*m.b) (labels : Fixed m r) (i : ℕ) :
    FastGg.value (env h r w) (actualJet i) = readW0q h r (coord i) := by
  obtain ⟨b,l,Kc,p,q,v,j0,f,f1,f2⟩ := labels.terms sq g
  have nw : c w≠0 := (map_ne_zero _).mpr g
  have na : c m.a≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  by_cases y : i≤25
  · interval_cases i
    · exact chart_scale h g
    · rfl
    · change -((1:ℕ):K)*c w^2/c m.a=c m.b
      rw [b,Nat.cast_one,neg_one_mul]
      unfold c
      rw [map_div₀,map_neg,map_pow]
    · change ((70:ℕ):K)*c m.a/(((3:ℕ):K)*(c w)^2)=c m.lam
      rw [l];unfold c;simp only [map_div₀,map_mul,map_pow,map_ofNat,Nat.cast_ofNat]
    · change -((1:ℕ):K)*(c (labC m r)*c m.a)/c w^2=c r.K₀
      rw [Kc];unfold c;simp only [map_div₀,map_mul,map_pow,map_neg,Nat.cast_one,neg_one_mul,neg_mul,one_mul]
    · change -((53:ℕ):K)/((3:ℕ):K)=c (r.p₂ 0)
      rw [p];unfold c;simp only [map_div₀,map_neg,map_ofNat,Nat.cast_ofNat]
    · change ((0:ℕ):K)=c (r.p₂ 1)
      rw [q,Nat.cast_zero];exact (map_zero _).symm
    · change ((56:ℕ):K)*c m.a^2/(((3:ℕ):K)*(c w)^2)=c (r.p₂ 2)
      rw [v];unfold c;simp only [map_div₀,map_mul,map_pow,map_ofNat,Nat.cast_ofNat]
    · change ((100:ℕ):K)/((3:ℕ):K)+(c (labC m r)/((2:ℕ):K)+
        c (r.m₂ 2)*(c w)^2/(c m.a)^2)=c (r.m₂ 0)
      rw [j0];unfold c;simp only [map_add,map_div₀,map_mul,map_pow,map_ofNat,Nat.cast_ofNat]
      ring
    · rfl
    · rfl
    · change ((821:ℕ):K)/((12:ℕ):K)+(((9:ℕ):K)*c (labC m r)/((8:ℕ):K)+
        ((2:ℕ):K)*(c (r.m₂ 2)*c w^2)/(c m.a)^2)=c (r.f₃ 0)
      rw [f];unfold c;simp only [map_add,map_sub,map_div₀,map_mul,map_pow,map_neg,map_ofNat,Nat.cast_ofNat]
      ring
    · change ((3:ℕ):K)*c (r.m₂ 1)+ -((1:ℕ):K)*(c (r.f₃ 3)*c w^2)/c m.a^2=c (r.f₃ 1)
      rw [f1];unfold c;simp only [map_add,map_sub,map_div₀,map_mul,map_pow,map_neg,map_ofNat,Nat.cast_ofNat,Nat.cast_one]
      ring
    · change ((4:ℕ):K)*c (r.m₂ 2)+c m.a^2*(((262:ℕ):K)+ -((1:ℕ):K)*c (labC m r))/(((8:ℕ):K)*c w^2)=c (r.f₃ 2)
      rw [f2];unfold c;simp only [map_add,map_sub,map_div₀,map_mul,map_pow,map_neg,map_ofNat,Nat.cast_ofNat,Nat.cast_one]
      ring
    · rfl
    · rfl
    · exact div_mul_cancel₀ _ nw
    · have z := chart_x h g 0
      rw [Nat.zero_add,pow_one] at z
      exact z
    · exact chart_x h g 1
    · exact chart_x h g 2
    · exact chart_x h g 3
    · exact chart_x h g 4
    · change axisV h w 0*c m.a/c w^2=δ^[0] (torque h)
      unfold axisV;field_simp <;> ring
    · change axisV h w 1*c m.a/c w=δ^[1] (torque h)
      unfold axisV;field_simp <;> ring
    · change axisV h w 2*c m.a=δ^[2] (torque h)
      unfold axisV;field_simp <;> ring
    · change axisV h w 3*(c m.a*c w)=δ^[3] (torque h)
      unfold axisV;field_simp <;> ring
  unfold actualJet coord
  repeat rw [if_neg (by omega)]
  change axisV h w 4*(c m.a*c w^2)=δ^[4] (torque h)
  unfold axisV;field_simp <;> ring

end QSR.Integration.Ord.AxisField.Lower.FastGi
