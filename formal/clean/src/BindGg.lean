import InputGg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGg
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 145000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open FastGe
variable {w x t : ℂ} {r : Remaining}

theorem align (g : FastGf.Seven h r O w x t) (labels : Chosen m r) (i : ℕ) :
    value (env h r w t) (actualJet i) = readW0q h r (coord i) := by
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
    · change ((4800853970461:ℕ):K)*c m.a/(((242185917600:ℕ):K)*(c w)^2)=c m.lam
      rw [l];unfold c;rw [map_div₀,map_mul,map_mul,map_pow,map_ofNat,map_ofNat,Nat.cast_ofNat,Nat.cast_ofNat]
    · change ((11579447152388107:ℕ):K)*c m.a/(((184061297376000:ℕ):K)*(c w)^2)=c r.K₀
      rw [Kc];unfold c;rw [map_div₀,map_mul,map_mul,map_pow,map_ofNat,map_ofNat,Nat.cast_ofNat,Nat.cast_ofNat]
    · change -((3948146364893:ℕ):K)/((242185917600:ℕ):K)=c (r.p₂ 0)
      rw [p];unfold c;rw [map_div₀,map_neg,map_ofNat,map_ofNat,Nat.cast_ofNat,Nat.cast_ofNat]
    · change ((0:ℕ):K)=c (r.p₂ 1)
      rw [q,Nat.cast_zero];exact (map_zero _).symm
    · change ((8342823015361:ℕ):K)*c m.a^2/(((484371835200:ℕ):K)*(c w)^2)=c (r.p₂ 2)
      rw [v];unfold c;simp only [map_div₀,map_mul,map_pow,map_ofNat,Nat.cast_ofNat]
    · change ((4231012866028891:ℕ):K)/((1963320505344000:ℕ):K)+
        c (r.m₂ 2)*(c w)^2/(c m.a)^2=c (r.m₂ 0)
      rw [j0];unfold c;simp only [map_add,map_div₀,map_mul,map_pow,map_ofNat,Nat.cast_ofNat]
    · rfl
    · rfl
    · change ((114594591749028803:ℕ):K)/((2944980758016000:ℕ):K)+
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
  unfold actualJet coord
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact chart_t g 4

end QSR.Integration.Ord.AxisField.Lower.FastGg
