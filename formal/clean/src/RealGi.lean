import BindGi
import TestRGi
import TestHGi
import TestJGi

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
variable {w x t : ℂ} {r : Remaining}

open FastGg (seriesVec value axisZ axisX gaugeB gaugeN check)
noncomputable def entries (h : Ready u m) (r : Remaining) (w : ℂ) :=
  seriesVec (axisS h w) (c (gaugeB m w)) (c (labC m r)) (c (gaugeN m r w))
    (axisZ h w) (axisX h w) (axisV h w)

theorem chart_read (h : Ready u m) (r : Remaining) (w : ℂ) :
    (fun i => FastGg.value (env h r w) (unitJet i)) = entries h r w := by
  funext i
  by_cases j : i≤13
  · interval_cases i <;> try rfl
    · change -((1:ℕ):K)*c w^6/c m.a^2=c (gaugeB m w)
      unfold gaugeB c
      simp only [map_div₀,map_pow,map_neg,Nat.cast_one,neg_one_mul]
    · change c r.n₂*c w^4/c m.a^2=c (gaugeN m r w)
      unfold gaugeN c
      simp only [map_div₀,map_pow,map_mul]
  unfold unitJet entries seriesVec
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rfl

def tiny (O : ValuationSubring K) (s x : K) := Reduces O (x/s^5) 0

theorem transfer (co : ConstantsIn O) (g : w≠0) (sq : w^2= -(m.a:ℂ)*m.b) (labels : Fixed m r)
    (old new : Expr68) (den : ℕ) (sc : Term55) (u : ℂ) (nu : u≠0)
    (eq : FastGg.value (env h r w) sc=c u)
    (small : Reduces O (k h^10*source h r old) 0)
    (ok : FastGg.check old new actualJet unitJet den sc (.lit 0) (.lit 0)=true) :
    tiny O (axisS h w) (new.read (entries h r w)) := by
  have law := check_eq h r old new actualJet unitJet den sc (.lit 0) (.lit 0) _
    (chart_basis h r g) (align h g sq labels) (Nat.cast_zero) ok
  rw [eq,chart_read] at law
  have nu0 : c u≠0 := (map_ne_zero _).mpr nu
  have bound : (den:K)/(c u*c (scale m w)^5)∈O := by
    have z := co ((den:ℂ)/(u*scale m w^5))
    rw [map_div₀,map_natCast,map_mul,map_pow] at z
    exact z
  unfold tiny axisS
  convert smulW1f small bound using 1
  rw [div_pow,div_div_eq_mul_div,←pow_mul]
  rw [show k h^10*source h r old*((den:K)/(c u*c (scale m w)^5))
      = k h^10*((den:K)*source h r old)/(c u*c (scale m w)^5) by ring,law]
  rw [←mul_assoc,mul_comm (k h^10) (c u),mul_assoc, mul_div_mul_left _ _ nu0]
  ring

theorem physical (co : ConstantsIn O) (g : w≠0) (sq : w^2= -(m.a:ℂ)*m.b) (labels : Fixed m r)
    {v : ResidueField O} (b : Time0u.Base h O co v) (mt : torque h ∈ O)
    (rows : FieldRows h r) :
    tiny O (axisS h w) (unitR.read (entries h r w)) ∧
    tiny O (axisS h w) (unitH.read (entries h r w)) ∧
    tiny O (axisS h w) (unitJ.read (entries h r w)) := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have nw := pow_ne_zero 2 g
  have na2 := pow_ne_zero 2 na
  refine ⟨transfer co g sq labels row10R unitR denR scaleR ((m.a:ℂ)*w^2)
    (mul_ne_zero na nw) ?_ (row10R_small r rows b mt) validR,
    transfer co g sq labels row10H unitH denH scaleH (12*(m.a:ℂ)^3)
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 na)) ?_
      (row10H_small r rows b mt) validH,
    transfer co g sq labels row10J unitJ denJ scaleJ ((m.a:ℂ)^2*w^2)
      (mul_ne_zero na2 nw) ?_ (row10J_small r rows b mt) validJ⟩
  · change c m.a*c w^2=_
    unfold c;rw [map_mul,map_pow]
  · change ((12:ℕ):K)*c m.a^3=_
    unfold c;simp only [map_mul,map_pow,map_ofNat,Nat.cast_ofNat]
  · change c m.a^2*c w^2=_
    unfold c;simp only [map_mul,map_pow]

end QSR.Integration.Ord.AxisField.Lower.FastGi
