import ToolsAV
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.EulerAV
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {i j k l : ℤ} {n p : ℕ} {x y a b c d f r s : ResidueField O}

theorem impossible {t w J N C R S K₁ Y c' d d' : ResidueField O}
    (co : ConstantsIn O) (g : Tangent69 h O η)
    (nt : t≠0) (nw : w≠0)
    (et : Eigen h O η 1 t) (ew : Eigen h O η 0 w)
    (a0 : Top h O η 1 N (-3*t) (4*w))
    (cc : Top h O η 3 C (-41*t^3/512) (t^2*(520*J-567*w)/128))
    (rr : Top h O η 3 R (3*t^3/16) (-t^2*(404*J-441*w)/64))
    (ss : Top h O η 3 S (-71*t^3/128) (541*t^2*(8*J-9*w)/128))
    (kk : Top h O η 3 K₁ (-45*t^3/256) (9*t^2*(24*J-19*w)/256))
    (cy : Pair74 h O η 1 Y (-4*Y+N))
    (dc : Pair74 h O η 1 C c') (dd : Pair74 h O η 1 d d')
    (hd : 4*d=c'+10*C-S+4*R)
    (hq : (3*t*w/16)*Y=d'-2*d+9*C+9*R-K₁) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  have dp := cc.deriv co g dc
  have four : Eigen h O η 0 4 := Eigen.lit _ _ _ 4
  have two : Eigen h O η 0 2 := Eigen.lit _ _ _ 2
  have nine : Eigen h O η 0 9 := Eigen.lit _ _ _ 9
  have ten : Eigen h O η 0 10 := Eigen.lit _ _ _ 10
  have td : Top h O η 3 d (-117*t^3/1024) (9*t^2*(200*J-201*w)/512) := by
    have x := (((dp.add (ten.top.mul cc)).sub ss).add (four.top.mul rr)).div four
    rw [←hd,mul_div_cancel_left₀ _ (by norm_num : (4:ResidueField O)≠0)] at x
    refine x.change ?_ ?_ <;> norm_num <;> ring
  have oh : Eigen h O η 1 (3*t*w/16) := (((Eigen.lit _ _ _ 3).mul et).mul ew).div (Eigen.lit _ _ _ 16)
  have pd : Pair74 h O η 1 (3*t*w/16) (4*(3*t*w/16)) := by simpa only [Eigen,Int.cast_one,mul_one] using oh
  have hh : Pair74 h O η 1 ((3*t*w/16)*Y) ((3*t*w/16)*N) := by
    convert pd.times cy using 1
    ring
  have tm : Top h O η 3 ((3*t*w/16)*Y) 0 (207*t^2*w/128) := by
    have z := ((((td.deriv co g dd).sub (two.top.mul td)).add (nine.top.mul cc)).add (nine.top.mul rr)).sub kk
    rw [hq]
    refine z.change ?_ ?_ <;> norm_num <;> ring
  have he : 27/2*t^2*w=0 := by
    have eq := ((tm.deriv co g hh).unique co g (oh.top.mul a0).up).2
    norm_num at eq
    linear_combination eq
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 nt)) nw he

end QSR.Integration.Ord.AxisField.Lower.EulerAV
