import ErrorPN1
import ErrorGN1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z l a b : K} {n : ℕ}
variable {η w f g : K} {d i j p q t r s u : ℕ}

variable {v : K}

theorem funXn1 (x y η : K) : timeW1m η x=6*x^2-7*x*y+8*y^2+errorXW1m x y η := by
  unfold errorXW1m speedXW1m
  ring
theorem funYn1 (x y η : K) : timeW1m η y=4*x*y-3*y^2+errorYW1m x y η := by
  unfold errorYW1m speedYW1m
  ring

theorem estimateN1 (co : ConstantsIn O) (gx : GradeN1 O x y z η d 1 1 0 x)
    (gy : GradeN1 O x y z η d 1 1 0 y) (gv : GradeN1 O x y z η d 2 4 0 (v+2))
    (pp : GradeN1 O x y z η d 2 4 0 (pN1 η x y v))
    (gg : GradeN1 O x y z η d 2 4 0 (gN1 η x y v)) :
    GradeN1 O x y z η d 2 4 0 (errorXW1m x y η) ∧
    GradeN1 O x y z η d 2 4 0 (errorYW1m x y η) := by
  have a : GradeN1 O x y z η d 1 2 0 (x^2) := (gx.pow 2).lower (by decide) (by decide)
  have b : GradeN1 O x y z η d 1 2 0 (x*y) := (gx.mul gy).lower (by decide) (by decide)
  have c : GradeN1 O x y z η d 1 2 0 (y^2) := (gy.pow 2).lower (by decide) (by decide)
  have r : GradeN1 O x y z η d 1 2 0 (errorXW1m x y η) := by
    convert gx.rate.sub (((a.num 6).sub (b.num 7)).add (c.num 8)) using 1
    unfold errorXW1m speedXW1m
    norm_num
    <;> ring
  have s : GradeN1 O x y z η d 1 2 0 (errorYW1m x y η) := by
    convert gy.rate.sub ((b.num 4).sub (c.num 3)) using 1
    unfold errorYW1m speedYW1m
    norm_num
    <;> ring
  have pa := expandPN1 gx gy gv r s (funXn1 ..) (funYn1 ..)
  have ga := expandGN1 gx gy gv r s (funXn1 ..) (funYn1 ..)
  rw [add_sub_cancel_right] at pa ga
  constructor
  · apply GradeN1.strip co 384 (by decide)
    have eq := ga.sub gg
    rwa [add_sub_cancel_left] at eq
  · apply GradeN1.strip co 16 (by decide)
    have eq := pp.sub pa
    rwa [sub_sub_cancel] at eq

end QSR.Integration.Ord.AxisField.Lower
