import RiccatiSta
import QuarticSta
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa

noncomputable def corrected {F : Type} [_root_.Field F] (x y V b : F) :=
  (x-b)*(2*y-V)-2*V

noncomputable def base {F : Type} [_root_.Field F] (s d A : F) :=
  1+2*s+(2*d-2*A)*s^3-d^2*s^4

noncomputable def cap {F : Type} [_root_.Field F] (s d A b p t : F) :=
  -(2*t)+(2*(d+A)-b*(2*(d-p)+4))+
    s*(2*d^2+(4-2*p)*d-2*b*(d+A)-4*(d-A))+
    s^2*(2*d^2-b*(2*d^2+(4-2*p)*d))

theorem certificate {F : Type} [_root_.Field F] [CharZero F]
    (x y w d A b p : F) (nx : x≠0)
    (ode : denom x d A*(2*y)=(x^2+d)*w*(x^2+d)*(x^2+d+4*x+4-2*p)) :
    base x⁻¹ d A*corrected x y ((x^2+d)*w) b=
      (1+d*x⁻¹^2)*w*cap x⁻¹ d A b p (x*(p-(d-b))) := by
  unfold base corrected cap
  unfold denom at ode
  apply mul_left_cancel₀ (pow_ne_zero 4 nx)
  simp only [inv_pow]
  linear_combination (norm := field_simp <;> ring) (x-b)*ode

theorem cap_at (co : ConstantsIn O) {x y j b p : K}
    {w : ResidueField O} (sx : Reduces O x⁻¹ 0)
    (nx : x≠0) (rw : Reduces O j w) (d A B : ℝ) (rb : b=realInclusion B)
    (rp : Reduces O p (putConstant co ((d-B:ℝ):ℂ)))
    (rt : Reduces O (x*(p-(realInclusion d-b))) 0)
    (ode : denom x (realInclusion d) (realInclusion A)*(2*y) =
      (x^2+realInclusion d)*j*(x^2+realInclusion d)*(x^2+realInclusion d+4*x+4-2*p)) :
    Reduces O (corrected x y ((x^2+realInclusion d)*j) b)
      (w*putConstant co ((2*(A+d-B^2-2*B):ℝ):ℂ)) := by
  subst b
  have v := certificate x y j _ _ (realInclusion B) p nx ode
  have rd := co.specialize (d:ℂ)
  have ra := co.specialize (A:ℂ)
  have rb := co.specialize (B:ℂ)
  have i2 : Reduces O 2 2 := by simpa only [Nat.cast_ofNat] using num O 2
  have i4 : Reduces O 4 4 := by simpa only [Nat.cast_ofNat] using num O 4
  have ra0 : Reduces O (base x⁻¹ (realInclusion d) (realInclusion A)) 1 := by
    have z := (((Reduces.one O).add (i2.mul sx)).add
      (((i2.mul rd).sub (i2.mul ra)).mul (sx.pow 3))).sub ((rd.pow 2).mul (sx.pow 4))
    simpa only [zero_pow (by decide : 3≠0),zero_pow (by decide : 4≠0),mul_zero,add_zero,sub_zero] using z
  have t := (i2.mul (rd.pow 2)).add ((i4.sub (i2.mul rp)).mul rd)
  have z := (((i2.mul rt).neg.add ((i2.mul (rd.add ra)).sub
    (rb.mul ((i2.mul (rd.sub rp)).add i4)))).add
    (sx.mul ((t.sub ((i2.mul rb).mul (rd.add ra))).sub (i4.mul (rd.sub ra))))).add
    ((sx.pow 2).mul ((i2.mul (rd.pow 2)).sub (rb.mul t)))
  have body : Reduces O (cap x⁻¹ (realInclusion d) (realInclusion A) (realInclusion B) p
      (x*(p-(realInclusion d-realInclusion B)))) (putConstant co ((2*(A+d-B^2-2*B):ℝ):ℂ)) := by
    convert z using 1
    simp only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_pow,
      Complex.ofReal_ofNat,map_mul,map_ofNat,map_add,map_sub,map_pow]
    ring
  have first := (((Reduces.one O).add (rd.mul (sx.pow 2))).mul rw).mul body
  have t := first.div ra0 one_ne_zero
  simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero,one_mul,div_one] at t
  convert t using 1
  rw [eq_div_iff (ra0.nonzero one_ne_zero),mul_comm]
  exact v

end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
