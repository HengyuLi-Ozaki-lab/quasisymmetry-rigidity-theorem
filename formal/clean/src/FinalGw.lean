import SignGw
import SpecialGw
import OrdinaryGw
import ReadGw
import CenterTc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGw
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x PackT HarmonicGt
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 150000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m}
open FastGe Bound0y

theorem excludeOne {r : Remaining} {β η T J : ℝ} {x s : K}
    (rows : FieldRows h r) (hq : r.p₂ 1=0)
    (i : HarmonicGt.Orbit h 1 (16*tcE m r) β η T J x s)
    (center : FastGe.centerTb m r) : False := by
  let E := tcE m r
  have ne : E≠0 := right_ne_zero_of_mul i.nk
  have nt : T≠0 := left_ne_zero_of_mul i.tpos.ne'
  have nj : J≠0 := by
    have lab := i.lab
    intro jz
    rw [jz,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at lab
    exact (mul_ne_zero (mul_ne_zero (by norm_num) m.a_ne) (pow_ne_zero _ (Input.bne m))) lab
  have cb : (2*E-1)*(6*E+3+tbB m r)=1 := by
    unfold E tcE
    linear_combination center.2/3
  have ds : diff m r=2+6*E := by unfold E tcE;ring
  have e := readFour i rows hq
  rw [ds] at e
  obtain ⟨a,b,split⟩ := pair E T J (tbB m r) (m.b*m.lam) (m.b*r.K₀) ne nt cb
    e.1 e.2.1 e.2.2.1 e.2.2.2
  have sg : 16*E*T<0 := sign_relation i
  rcases mul_eq_zero.mp split with es|eg
  · have spec : E= -1/2 := by linear_combination es/2
    rw [spec] at a b sg
    have pt : 0<T := by linarith only [sg]
    have t1 : 1<T := sub_pos.mp (pos_of_mul_pos_right i.tpos pt.le)
    exact special T J (m.b*m.lam) t1 i.jpos nj a b
  · have nt0 : T<0 := by
      by_contra! n
      have pt : 0<T := n.lt_of_ne nt.symm
      have t1 : 1<T := sub_pos.mp (pos_of_mul_pos_right i.tpos pt.le)
      have fact : 0<(4*T-1)*E := by rw [sub_eq_zero.mp eg];linarith
      have pe := pos_of_mul_pos_right fact (show 0≤4*T-1 by linarith)
      exact (not_lt.mpr (mul_nonneg (mul_nonneg (by norm_num) pe.le) n)) sg
    exact ordinary E T J (m.b*m.lam) nt0 eg a b

end QSR.Integration.Ord.AxisField.Lower.HarmonicGw
