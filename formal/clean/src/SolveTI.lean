import BasicTI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTI
open FaceZ





open Time0s Time0t EndW0r CommonTB
open CommonTF (Clock eps frame_x inputs normX normT term term_spec act coeff mainR mainH)
variable {E x y : K} {d v w a b : ResidueField O}


theorem solve {F : Type} [Field F] [CharZero F]
    {a b l p q r kw f2 m2 A B C I chi : F}
    (na : a≠0) (si : I^2= -1) (xi : ((((((2 * a) * b) * l) - ((8 * a) * p)) - (31 * a)) + ((4 * b) * r))=0)
    (tr : B=2*A*chi)
    (r0 : ((-((((((((((((((((1920 * A) * (I ^ 2)) * a) * chi) - (((2304 * A) * a) * chi)) - ((((192 * B) * a) * b) * l)) + (((768 * B) * a) * p)) + ((1536 * B) * a)) - (((384 * B) * b) * r)) + (((6912 * C) * I) * a)) - (((2304 * (I ^ 2)) * (a ^ 2)) * b)) + (((25 * (I ^ 2)) * a) * (chi ^ 2))) + (((3456 * I) * a) * q)) - ((2304 * (a ^ 2)) * b)) + ((((1152 * a) * b) * chi) * q)) - ((576 * a) * (l ^ 2)))) / 192)=0)
    (h0 : ((-(((((((((((((((((((((((33984 * A) * I) * (a ^ 2)) * chi) - (((17280 * B) * I) * (a ^ 2))) - ((182016 * C) * (a ^ 2))) + (((325 * (I ^ 3)) * (a ^ 2)) * (chi ^ 2))) - ((((720 * (I ^ 2)) * (a ^ 2)) * chi) * l)) - ((((1440 * (I ^ 2)) * a) * chi) * r)) + (((1200 * I) * (a ^ 2)) * (chi ^ 2))) + (((6336 * I) * (a ^ 2)) * (l ^ 2))) + (((192 * kw) * (a ^ 2)) * chi)) + ((((384 * (a ^ 2)) * b) * chi) * (l ^ 2))) - ((((1920 * (a ^ 2)) * chi) * l) * p)) - (((1344 * (a ^ 2)) * chi) * l)) + ((38016 * (a ^ 2)) * q)) + (((((768 * a) * b) * chi) * l) * r)) - (((1536 * a) * chi) * f2)) + (((6144 * a) * chi) * m2)) + ((((2304 * a) * chi) * p) * r)) + (((192 * a) * chi) * (q ^ 2))) + (((4608 * a) * chi) * r)) - (((1536 * b) * chi) * (r ^ 2)))) / 64)=0) :
    B=((((((11376 * (a ^ 2)) * b) * chi) * q) - ((575 * (a ^ 2)) * (chi ^ 2))) - ((8064 * (a ^ 2)) * (l ^ 2)))/(34968*a^2)+I*(2*((((((((((((((-36) * (a ^ 2)) * b) * chi) * (l ^ 2)) + (((72 * (a ^ 2)) * chi) * kw)) + (((2556 * (a ^ 2)) * chi) * l)) + ((48384 * (a ^ 2)) * q)) + (((((144 * a) * b) * chi) * l) * r)) - (((576 * a) * chi) * f2)) + (((2304 * a) * chi) * m2)) + (((72 * a) * chi) * (q ^ 2))) - (((1080 * a) * chi) * r)) - (((144 * b) * chi) * (r ^ 2)))/(34968*a^2))/2 := by
  have n : (34968:F)*a^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ na)
  have t : 34968*a^2*B-((((((11376 * (a ^ 2)) * b) * chi) * q) - ((575 * (a ^ 2)) * (chi ^ 2))) - ((8064 * (a ^ 2)) * (l ^ 2)))-I*((((((((((((((-36) * (a ^ 2)) * b) * chi) * (l ^ 2)) + (((72 * (a ^ 2)) * chi) * kw)) + (((2556 * (a ^ 2)) * chi) * l)) + ((48384 * (a ^ 2)) * q)) + (((((144 * a) * b) * chi) * l) * r)) - (((576 * a) * chi) * f2)) + (((2304 * a) * chi) * m2)) + (((72 * a) * chi) * (q ^ 2))) - (((1080 * a) * chi) * r)) - (((144 * b) * chi) * (r ^ 2)))=0 := by
    linear_combination (norm := ring1)
      24*(79*a*r0+I*h0)+(((-a) * (((((((((((-253632) * A) * a) * chi) + ((51840 * B) * a)) - (((975 * (I ^ 2)) * a) * (chi ^ 2))) + ((((2160 * I) * a) * chi) * l)) + (((4320 * I) * chi) * r)) + ((182016 * (a ^ 2)) * b)) - ((4600 * a) * (chi ^ 2))) - ((19008 * a) * (l ^ 2)))) / 8)*si+(27228 * (a ^ 2))*tr+((-6) * ((((158 * B) * a) - ((((15 * I) * a) * chi) * l)) + (((18 * I) * chi) * r)))*xi
  apply mul_left_cancel₀ n
  calc
    _ = ((((((11376 * (a ^ 2)) * b) * chi) * q) - ((575 * (a ^ 2)) * (chi ^ 2))) - ((8064 * (a ^ 2)) * (l ^ 2)))+I*((((((((((((((-36) * (a ^ 2)) * b) * chi) * (l ^ 2)) + (((72 * (a ^ 2)) * chi) * kw)) + (((2556 * (a ^ 2)) * chi) * l)) + ((48384 * (a ^ 2)) * q)) + (((((144 * a) * b) * chi) * l) * r)) - (((576 * a) * chi) * f2)) + (((2304 * a) * chi) * m2)) + (((72 * a) * chi) * (q ^ 2))) - (((1080 * a) * chi) * r)) - (((144 * b) * chi) * (r ^ 2))) := by linear_combination t
    _ = _ := by
      have id (u v x : F) (nx : x≠0) :
          x*(u/x+I*(2*v/x)/2)=u+I*v := by
        rw [mul_add,mul_div_cancel₀ _ nx]
        rw [show x*(I*(2*v/x)/2)=I*(x*(2*v/x))/2 by ring,
          mul_div_cancel₀ _ nx]
        ring
      exact (id _ _ _ n).symm

noncomputable def center (m : Mark Ω B Ψ) (r : Remaining) (c : ℝ) :=
    ((((((11376 * (m.a ^ 2)) * m.b) * c) * (r.p₂ 1)) - ((575 * (m.a ^ 2)) * (c ^ 2))) - ((8064 * (m.a ^ 2)) * (m.lam ^ 2)))/(34968*m.a^2)

noncomputable def width (m : Mark Ω B Ψ) (r : Remaining) (c : ℝ) :=
    2*((((((((((((((-36) * (m.a ^ 2)) * m.b) * c) * (m.lam ^ 2)) + (((72 * (m.a ^ 2)) * c) * r.K₀)) + (((2556 * (m.a ^ 2)) * c) * m.lam)) + ((48384 * (m.a ^ 2)) * (r.p₂ 1))) + (((((144 * m.a) * m.b) * c) * m.lam) * (r.p₂ 2))) - (((576 * m.a) * c) * (r.f₃ 2))) + (((2304 * m.a) * c) * (r.m₂ 2))) + (((72 * m.a) * c) * ((r.p₂ 1) ^ 2))) - (((1080 * m.a) * c) * (r.p₂ 2))) - (((144 * m.b) * c) * ((r.p₂ 2) ^ 2)))/(34968*m.a^2)

end CommonTI
end QSR.Integration.Ord.AxisField.Lower
