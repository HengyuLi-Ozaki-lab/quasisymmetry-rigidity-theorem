import SlopeN1q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {e : K}

variable {b x : K}
theorem ratioN1q (g : MovingW0j h O e 1) (sb : Reduces O b 0)
    (db : e*δ b=(8-2*b)*x) {v : ResidueField O}
    (lv : Reduces O (e*δ b/b) v) : Reduces O (x/b) (v/8) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have eight : Reduces O 8 8 := by simpa only [map_ofNat] using g.co.specialize (8:ℂ)
  have sc := eight.sub (two.mul sb)
  rw [mul_zero,sub_zero] at sc
  have nc : (8:K)-2*b≠0 := by
    intro h
    rw [h] at sc
    exact (by norm_num : (8:ResidueField O)≠0) (sc.unique (Reduces.zero O))
  have l := lv.div sc (by norm_num)
  rw [db,mul_div_assoc,mul_div_cancel_left₀ _ nc] at l
  exact l

theorem resonanceN1q (g : MovingW0j h O e 1)
    (mb : b∈intrinsic h) (bad : b/e∉O) {v : ResidueField O}
    (lv : Reduces O (e*δ b/b) v) : (v+2)*(1+8*(v/8))≠0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have n1 : v≠ -1 := by
    intro h1
    rw [h1] at lv
    exact bad (rateN1q g g.me g.ne mb (ratesN1q g).1 lv)
  have n2 : v≠ -2 := by
    intro h2
    rw [h2] at lv
    have l := rateN1q g (pow_mem g.me 2) (pow_ne_zero 2 g.ne) mb (ratesN1q g).2 lv
    apply bad
    have ne := g.ne
    convert O.toSubring.mul_mem l (as_member g.te) using 1
    field_simp
    ring
  exact mul_ne_zero (fun h0 => n2 (by linear_combination h0)) (fun h0 => n1 (by linear_combination h0))

end QSR.Integration.Ord.AxisField.Lower
