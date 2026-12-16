import FirstJTkTb
import FinalFastTj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.LinearTk
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {r : Remaining} {w t : ℂ}

open FractionTj

noncomputable def top (m : Mark Ω B Ψ) (r : Remaining) : ℝ :=
  let a := m.a
  let Z := -(m.a*m.b)
  2*r.K₀*a^3*Z-32*a^4*r.m₂ 0-8*a^4-35*a^3*m.lam*Z+
    3*a^2*m.lam^2*Z^2+32*a^2*r.m₂ 2*Z+30*a^2*r.p₂ 2*Z-
    12*a*m.lam*r.p₂ 2*Z^2+12*(r.p₂ 2)^2*Z^2

noncomputable def gain (m : Mark Ω B Ψ) (r : Remaining) : ℝ :=
  if 2*tcE m r+1=0 then top m r/(12*m.a^4)
  else (1-3*tcE m r)/(2*tcE m r-1)

theorem special (s : FreeTb h r O w t) (rows : FieldRows h r) (q : r.p₂ 1=0)
    (g : FastGe.Position h O w w t) (e : g.θ=1) (z : g.S= -2*(m.a:ℂ)*t/w)
    (d : g.d=1) (M : g.p.M=k h) (ts : t^2= -1/2) :
    12*(m.a:ℂ)^3*(g.U*w)=t*(top m r:ℂ) := by
  have ric := s.riccati g M (s.control rows)
  have mt := as_member s.st.rt
  have ok := s.fixed_un g e d z
  have J := readFirstJTk r g s.nw ok (rowJ_small r rows s.st.base mt)
  have J₀ := readRestJ r g s.nw ok (rowJ_small r rows s.st.base mt)
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  replace J₀ := (mul_eq_zero.mp ((div_eq_zero_iff.mp J₀).resolve_right na)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 s.nw))
  replace J := (div_eq_zero_iff.mp J).resolve_right na
  rw [q,Complex.ofReal_zero,show t^5=t*(t^2)^2 by ring,show t^4=(t^2)^2 by ring,
    show t^3=t*t^2 by ring,ts] at J
  rw [ts] at J₀ ric
  have zw : ((-(m.a*m.b):ℝ):ℂ)=w^2 := by rw [Complex.ofReal_neg,Complex.ofReal_mul,s.sq,neg_mul]
  unfold top
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_ofNat,zw]
  linear_combination J/12+16*(m.a:ℂ)*t*J₀+
    t*(22*(m.a:ℂ)^3+3*(m.a:ℂ)^2*m.lam*w^2-6*(m.a:ℂ)*r.p₂ 2*w^2)*ric-
    2*g.U*w*(22*(m.a:ℂ)^3+3*(m.a:ℂ)^2*m.lam*w^2-6*(m.a:ℂ)*r.p₂ 2*w^2)*ts

theorem projected (s : FreeTb h r O w t) (rows : FieldRows h r) (q : r.p₂ 1=0)
    (g : FastGe.Position h O w w t) (e : g.θ=1) (z : g.S= -2*(m.a:ℂ)*t/w)
    (d : g.d=1) (M : g.p.M=k h) :
    g.U*w=(m.a:ℂ)*t*(gain m r:ℂ) := by
  have ts := FractionTj.square s rows
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  unfold gain
  split_ifs with hE
  · have m₀ := congrArg Complex.ofReal hE
    push_cast at m₀
    rw [←ts] at m₀
    have j := special s rows q g e z d M (by linear_combination m₀/2)
    rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
    rw [←mul_div_assoc,eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 4 na))]
    linear_combination (m.a:ℂ)*j
  · have a : 2*t^2+1≠0 := by
      rw [ts]
      exact_mod_cast (Complex.ofReal_ne_zero.mpr hE)
    have b : 2*t^2-1≠0 := by
      intro z₀
      have v := s.Force rows
      rw [z₀,zero_mul] at v
      exact zero_ne_one v
    have v := (mul_eq_zero.mp (leadR s rows g e z d M)).resolve_left a
    simp only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_one,Complex.ofReal_ofNat,←ts]
    rw [←mul_div_assoc,eq_div_iff b]
    linear_combination v

end QSR.Integration.Ord.AxisField.Lower.LinearTk
