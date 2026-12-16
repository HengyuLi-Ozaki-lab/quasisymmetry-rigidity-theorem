import CoordsGg
import PartsGg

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

noncomputable def axisS (h : Ready u m) (w t : ℂ) : K :=
  c (t*m.a/w^2)/k h
noncomputable def axisX (h : Ready u m) (w : ℂ) (j : ℕ) : K :=
  δ^[j] (X h)/(c w)^(j+1)
noncomputable def axisZ (h : Ready u m) (w : ℂ) := W h/c w
noncomputable def axisT (h : Ready u m) (w t : ℂ) (j : ℕ) : K :=
  32*c t*(δ^[j] (torque h)/k h)/(c w)^j

noncomputable def env (h : Ready u m) (r : Remaining) (w t : ℂ) (i : ℕ) :=
  if i=0 then c m.a else if i=1 then c t else if i=2 then c w else
  if i=3 then axisS h w t else if i=4 then c (r.m₂ 2) else if i=5 then c (r.m₂ 1) else
  if i=6 then c (r.f₃ 3) else if i=7 then c (r.f₃ 2) else if i=8 then c r.n₂ else
  if i=9 then axisZ h w else if i≤14 then axisX h w (i-10) else axisT h w t (i-15)

noncomputable def gaugeB (m : Mark Ω B Ψ) (w : ℂ) := -w^6/(m.a:ℂ)^2
noncomputable def gaugeD (m : Mark Ω B Ψ) (r : Remaining) (w : ℂ) :=
  w^2*((r.f₃ 2:ℂ)-4*r.m₂ 2)/(m.a:ℂ)^2
noncomputable def gaugeN (m : Mark Ω B Ψ) (r : Remaining) (w : ℂ) :=
  r.n₂*w^4/(m.a:ℂ)^2

theorem chart_square (g : FastGf.Seven h r O w x t) :
    32*c t^2=1 := by
  have e : 32*t^2=1 := by rw [g.e];norm_num
  simpa only [map_mul,map_pow,map_ofNat,map_one] using congrArg (algebraMap ℂ K) e

theorem chart_basis (g : FastGf.Seven h r O w x t) :
    basis (env h r w t)≠0 :=
  mul_ne_zero ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)) ((map_ne_zero _).mpr g.nw)

theorem chart_eq (g : FastGf.Seven h r O w x t) :
    value (env h r w t) squareJet=0 := by
  change -((1:ℕ):K)/((32:ℕ):K)+c t^2=0
  push_cast
  linear_combination chart_square g/32

theorem chart_scale (g : FastGf.Seven h r O w x t) :
    32*axisS h w t*(c t*(c w)^2)/c m.a=(k h)⁻¹ := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nw : c w≠0 := (map_ne_zero _).mpr g.nw
  have na : c m.a≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have mt := chart_square g
  unfold axisS
  rw [show c (t*m.a/w^2)=c t*c m.a/(c w)^2 from by unfold c;rw [map_div₀,map_mul,map_pow]]
  field_simp
  linear_combination c m.a*(c w)^2*k h*mt

theorem chart_t (g : FastGf.Seven h r O w x t) (j : ℕ) :
    axisT h w t j*(c t*(c w)^j)=δ^[j] (torque h)/k h := by
  have nw : c w≠0 := (map_ne_zero _).mpr g.nw
  have mt := chart_square g
  unfold axisT
  rw [show 32*c t*(δ^[j] (torque h)/k h)/(c w)^j*(c t*(c w)^j)=
      (32*c t^2)*(δ^[j] (torque h)/k h) by
        rw [mul_comm (c t) ((c w)^j),←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ nw)]
        ring,mt,one_mul]

theorem chart_x (g : FastGf.Seven h r O w x t) (j : ℕ) :
    axisX h w j*(c w)^(j+1)=δ^[j] (X h) :=
  div_mul_cancel₀ _ (pow_ne_zero _ ((map_ne_zero _).mpr g.nw))

end QSR.Integration.Ord.AxisField.Lower.FastGg
