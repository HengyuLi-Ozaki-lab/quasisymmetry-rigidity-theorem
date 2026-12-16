import DefAG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAG
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

variable {x e d y R : K}
theorem pairScale {i j : K} (a : i/R∈O) (b : j/R∈O) : i*j/R^2∈O := by
  rw [sq,←div_mul_div_comm]
  exact O.toSubring.mul_mem a b

theorem restTiny (rx : Reduces O x 0) (re : Reduces O e 0)
    (rd : Reduces O d 0) (ry : Reduces O y 0)
    (wx : x^2/R∈O) (we : e^2/R∈O) (wd : d/R∈O)
    (wy : y/R∈O) (wm : x*e/R∈O) : Tiny134 O (R^2) (rest x e d y) := by
  have b0 : Reduces O ((((-9856)*e)+((-2560)*(x^2)))+(((-272)*(e^2))+(1088*(e*x)))) 0 := by
    have z := (((((CubicI.num O 9856).neg).mul re).add (((CubicI.num O 2560).neg).mul (rx.pow 2))).add ((((CubicI.num O 272).neg).mul (re.pow 2)).add ((CubicI.num O 1088).mul (re.mul rx))))
    norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at z
    convert z using 1 <;> ring
  have a0 := weighted (pairScale wx wx) b0
  have b1 : Reduces O (((((-56064)*x)+(9*(e^3)))+((912*(e^2))+(8064*e)))+(((13312*(x^2))+((-1408)*(e*x)))+(((-72)*(x*(e^2)))+(240*(e*(x^2)))))) 0 := by
    have z := ((((((CubicI.num O 56064).neg).mul rx).add ((CubicI.num O 9).mul (re.pow 3))).add (((CubicI.num O 912).mul (re.pow 2)).add ((CubicI.num O 8064).mul re))).add ((((CubicI.num O 13312).mul (rx.pow 2)).add (((CubicI.num O 1408).neg).mul (re.mul rx))).add ((((CubicI.num O 72).neg).mul (rx.mul (re.pow 2))).add ((CubicI.num O 240).mul (re.mul (rx.pow 2))))))
    norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at z
    convert z using 1 <;> ring
  have a1 := weighted (pairScale wd wx) b1
  have b2 : Reduces O ((((((-1728)*(x^2))+((-800)*(x^3)))+(((-192)*y)+((-160)*(x^4))))+((((-96)*(y^2))+(16128*x))+(((-1344)*(e*(x^2)))+(((-1296)*(e*y))+((-864)*(x*y))))))+(((((-672)*(d*x))+((-256)*(y*(x^2))))+(((-6)*(y*(e^2)))+(((-6)*((e^2)*(x^2)))+(6*(x*(e^2))))))+(((48*(e*(x^3)))+(672*(d*y)))+((672*(d*(x^2)))+((960*(e*x))+((48*e)*(x*y))))))) 0 := by
    have z := (((((((CubicI.num O 1728).neg).mul (rx.pow 2)).add (((CubicI.num O 800).neg).mul (rx.pow 3))).add ((((CubicI.num O 192).neg).mul ry).add (((CubicI.num O 160).neg).mul (rx.pow 4)))).add (((((CubicI.num O 96).neg).mul (ry.pow 2)).add ((CubicI.num O 16128).mul rx)).add ((((CubicI.num O 1344).neg).mul (re.mul (rx.pow 2))).add ((((CubicI.num O 1296).neg).mul (re.mul ry)).add (((CubicI.num O 864).neg).mul (rx.mul ry)))))).add ((((((CubicI.num O 672).neg).mul (rd.mul rx)).add (((CubicI.num O 256).neg).mul (ry.mul (rx.pow 2)))).add ((((CubicI.num O 6).neg).mul (ry.mul (re.pow 2))).add ((((CubicI.num O 6).neg).mul ((re.pow 2).mul (rx.pow 2))).add ((CubicI.num O 6).mul (rx.mul (re.pow 2)))))).add ((((CubicI.num O 48).mul (re.mul (rx.pow 3))).add ((CubicI.num O 672).mul (rd.mul ry))).add (((CubicI.num O 672).mul (rd.mul (rx.pow 2))).add (((CubicI.num O 960).mul (re.mul rx)).add (((CubicI.num O 48).mul re).mul (rx.mul ry)))))))
    norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at z
    convert z using 1 <;> ring
  have a2 := weighted (pairScale wd wd) b2
  have b3 : Reduces O ((((-13440)*e)+((-8704)*x))+(((-6656)*(x^2))+(((-416)*(e^2))+(2048*(e*x))))) 0 := by
    have z := (((((CubicI.num O 13440).neg).mul re).add (((CubicI.num O 8704).neg).mul rx)).add ((((CubicI.num O 6656).neg).mul (rx.pow 2)).add ((((CubicI.num O 416).neg).mul (re.pow 2)).add ((CubicI.num O 2048).mul (re.mul rx)))))
    norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at z
    convert z using 1 <;> ring
  have a3 := weighted (pairScale wy wx) b3
  have b4 : Reduces O ((((-240)*e)+((-3)*(e^2)))+((1728*x)+(36*(e*x)))) 0 := by
    have z := (((((CubicI.num O 240).neg).mul re).add (((CubicI.num O 3).neg).mul (re.pow 2))).add (((CubicI.num O 1728).mul rx).add ((CubicI.num O 36).mul (re.mul rx))))
    norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at z
    convert z using 1 <;> ring
  have a4 := weighted (pairScale wx we) b4
  have b5 : Reduces O (((((-52992)*x)+(9*(e^3)))+((816*(e^2))+((2880*e)+(11520*y))))+(((24320*(x^2))+((-960)*(e*x)))+(((-72)*(x*(e^2)))+((144*(e*y))+(384*(e*(x^2))))))) 0 := by
    have z := ((((((CubicI.num O 52992).neg).mul rx).add ((CubicI.num O 9).mul (re.pow 3))).add (((CubicI.num O 816).mul (re.pow 2)).add (((CubicI.num O 2880).mul re).add ((CubicI.num O 11520).mul ry)))).add ((((CubicI.num O 24320).mul (rx.pow 2)).add (((CubicI.num O 960).neg).mul (re.mul rx))).add ((((CubicI.num O 72).neg).mul (rx.mul (re.pow 2))).add (((CubicI.num O 144).mul (re.mul ry)).add ((CubicI.num O 384).mul (re.mul (rx.pow 2)))))))
    norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at z
    convert z using 1 <;> ring
  have a5 := weighted (pairScale wd wy) b5
  have b6 : Reduces O ((((-7680)*x)+(((-5632)*(x^2))+((-4608)*e)))+(((-1536)*y)+(((-144)*(e^2))+(960*(e*x))))) 0 := by
    have z := (((((CubicI.num O 7680).neg).mul rx).add ((((CubicI.num O 5632).neg).mul (rx.pow 2)).add (((CubicI.num O 4608).neg).mul re))).add ((((CubicI.num O 1536).neg).mul ry).add ((((CubicI.num O 144).neg).mul (re.pow 2)).add ((CubicI.num O 960).mul (re.mul rx)))))
    norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at z
    convert z using 1 <;> ring
  have a6 := weighted (pairScale wy wy) b6
  have b7 : Reduces O (((-720)*x)+((-6)*(e*x))) 0 := by
    have z := ((((CubicI.num O 720).neg).mul rx).add (((CubicI.num O 6).neg).mul (re.mul rx)))
    norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at z
    convert z using 1 <;> ring
  have a7 := weighted (pairScale wd we) b7
  have b8 : Reduces O ((((-216)*e)+((-3)*(e^2)))+((1440*x)+(36*(e*x)))) 0 := by
    have z := (((((CubicI.num O 216).neg).mul re).add (((CubicI.num O 3).neg).mul (re.pow 2))).add (((CubicI.num O 1440).mul rx).add ((CubicI.num O 36).mul (re.mul rx))))
    norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at z
    convert z using 1 <;> ring
  have a8 := weighted (pairScale wy we) b8
  convert ((((((((a0.add a1).add a2).add a3).add a4).add a5).add a6).add a7).add a8) using 1
  unfold rest
  ring

end QSR.Integration.Ord.AxisField.Lower.OriginAG
