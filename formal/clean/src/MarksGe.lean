import Labels0aa
import RootsGe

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

noncomputable def mark (m : Mark Ω B Ψ) (r : Remaining) : ℝ :=
    6*Label0z.F m r+3*m.b*r.K₀

theorem Center.mix_eq (s : Center h r O w t) :
    mix m r w= -(m.a:ℂ)^3*((mark m r:ℂ)+Label0z.M m r)+6*(m.a:ℂ)^2*w*Label0z.D m r := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  unfold mix mark Label0z.F Label0z.M Label0z.D
  rw [pow_succ w 2,s.sq]
  push_cast
  field_simp
  ring

theorem Center.mid_eq (s : Center h r O w t) :
    mid m r w t=(m.a:ℂ)^3*(116*(t^2)^2+124*t^2+26-mark m r)+6*(m.a:ℂ)^2*w*Label0z.D m r := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  unfold mid mark Label0z.F Label0z.D
  rw [pow_succ w 2,s.sq]
  push_cast
  field_simp
  ring

theorem rootConflict {q E F M : ℂ} (v : q=2+72*E)
    (s : 40*F-24*M+q^2-128*q-620=0)
    (r : 54*E^2-30*E+1=0)
    (g : -(F+M)+62*E^2+46*E+33=0)
    (j : 116*E^2+124*E+26-F=0) : False := by
  rw [v] at s
  have z : 904*E^2+8*E-9=0 := by
    linear_combination s/8-3*g+8*j-9*r
  have e : E=1390/27552 := by linear_combination (54*z-904*r)/27552
  rw [e] at r
  norm_num at r

theorem Center.unpaired (s : Center h r O w t)
    (lab : Strong0aa.StrongLabels m r) (sig : signature m r w t) : False := by
  obtain ⟨e,g,j⟩ := sig
  have n := pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr m.a_ne)
  have q : 40*(mark m r:ℂ)-24*Label0z.M m r+(ShearGd.datum m r:ℂ)^2-128*ShearGd.datum m r-620=0 := by
    have q₀ : 40*mark m r-24*Label0z.M m r+(ShearGd.datum m r)^2-128*ShearGd.datum m r-620=0 := lab.2
    exact_mod_cast q₀
  rw [s.mix_eq,lab.1,Complex.ofReal_zero,mul_zero,add_zero] at g
  rw [s.mid_eq,lab.1,Complex.ofReal_zero,mul_zero,add_zero] at j
  apply rootConflict s.xi q e _ ((mul_eq_zero.mp j).resolve_left n)
  apply mul_left_cancel₀ n
  linear_combination g

end QSR.Integration.Ord.AxisField.Lower.FastGe
