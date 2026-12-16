import Rate57
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

variable {F : Type} [Field F]

noncomputable def rowG57 (z u v t x y i3 i4 j4 : F) : F :=
  24*i3^2 - 480*i3*u*x*z^2 - 216*i3*u*y*z^2 - 600*i3*u*z^2 + 48*i4*u*x*z + 24*i4*u*y*z + 88*i4*u*z + 6*j4*u*v +
    6*t^2 + 36*t*u*v*x*z + 18*t*u*v*y*z + 174*t*u*v*z + 108*u^2*v^2*x*z^2 + 60*u^2*v^2*y*z^2 + 436*u^2*v^2*z^2 -
    1200*u^2*x*z^4 - 480*u^2*y*z^4 - 2000*u^2*z^4

theorem norm_center (a b l z w v t i3 i4 j4 : F) (nz : a ≠ 0) :
    norm57 1 0 a b l 1 0 i3 i4 v t j4 z w =
    a * rowG57 z w v t (b/a) (l/a) i3 i4 j4 := by
  unfold norm57 rowG57
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero,zero_mul,
    one_pow,one_mul,mul_one,neg_zero,zero_add,add_zero]
  field_simp
  ring

theorem finite_row [CharZero F] {z w v t x y i3 i4 j4 : F}
    (first : 8*i3+2*w*v^2+40*w*z^2=0)
    (eq : rowG57 z w v t x y i3 i4 j4 = 0)
    (inf : w=0) (top : t=1) : False := by
  rw [inf] at first
  have hz : i3 = 0 := by linear_combination first / 8
  unfold rowG57 at eq
  rw [top,hz,inf] at eq
  norm_num at eq

end QSR.Integration.Ord.AxisField.Fast
