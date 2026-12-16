import BindGg
import TestRGg
import TestHGg
import TestJGg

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

noncomputable def seriesVec {F : Type} (s b d n z : F) (X T : ℕ → F) (i : ℕ) : F :=
  if i=0 then s else if i=1 then b else if i=2 then d else if i=3 then n else
  if i=4 then z else if i≤9 then X (i-5) else if i≤13 then T (i-10) else T 4

noncomputable def entries (h : Ready u m) (r : Remaining) (w t : ℂ) :=
  seriesVec (axisS h w t) (c (gaugeB m w)) (c (gaugeD m r w)) (c (gaugeN m r w))
    (axisZ h w) (axisX h w) (axisT h w t)

theorem chart_read (h : Ready u m) (r : Remaining) (w t : ℂ) :
    (fun i => value (env h r w t) (unitJet i)) = entries h r w t := by
  funext i
  by_cases j : i≤13
  · interval_cases i <;> try rfl
    · change -((1:ℕ):K)*c w^6/c m.a^2=c (gaugeB m w)
      unfold gaugeB c
      simp only [map_div₀,map_pow,map_neg,Nat.cast_one,neg_one_mul]
    · change c w^2*(c (r.f₃ 2)+ -((4:ℕ):K)*c (r.m₂ 2))/c m.a^2=c (gaugeD m r w)
      unfold gaugeD c
      simp only [map_div₀,map_pow,map_sub,map_ofNat,Nat.cast_ofNat,map_mul,neg_mul,sub_eq_add_neg,map_add,map_neg]
    · change c r.n₂*c w^4/c m.a^2=c (gaugeN m r w)
      unfold gaugeN c
      simp only [map_div₀,map_pow,map_mul]
  unfold unitJet entries seriesVec
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rfl

def tiny (O : ValuationSubring K) (s x : K) := Reduces O (x/s^5) 0

theorem transfer (g : FastGf.Seven h r O w x t) (labels : Chosen m r)
    (old new : Expr68) (den : ℕ) (sc rem : Term55) (u : ℂ) (nu : u≠0)
    (eq : value (env h r w t) sc=c u)
    (small : Reduces O (k h^5*source h r old) 0)
    (ok : check old new actualJet unitJet den sc squareJet rem=true) :
    tiny O (axisS h w t) (new.read (entries h r w t)) := by
  have law := check_eq h r old new actualJet unitJet den sc squareJet rem _
    (chart_basis g) (align g labels) (chart_eq g) ok
  rw [eq,chart_read] at law
  have nu0 : c u≠0 := (map_ne_zero _).mpr nu
  have bound : (den:K)/(c u*c (t*m.a/w^2)^5)∈O := by
    have z := g.co ((den:ℂ)/(u*(t*m.a/w^2)^5))
    rw [map_div₀,map_natCast,map_mul,map_pow] at z
    exact z
  unfold tiny axisS
  convert smulW1f small bound using 1
  rw [div_pow,div_div_eq_mul_div]
  rw [show k h^5*source h r old*((den:K)/(c u*c (t*m.a/w^2)^5))
      = k h^5*((den:K)*source h r old)/(c u*c (t*m.a/w^2)^5) by ring,law]
  rw [←mul_assoc,mul_comm (k h^5) (c u),mul_assoc, mul_div_mul_left _ _ nu0]
  ring

theorem physical (g : FastGf.Seven h r O w x t) (labels : Chosen m r)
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

end QSR.Integration.Ord.AxisField.Lower.FastGg
