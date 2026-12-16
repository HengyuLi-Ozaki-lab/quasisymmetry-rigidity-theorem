import FinalFastTb
import Label0z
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

def tcF (m : Mark Ω B Ψ) (r : Remaining) : ℝ := 6*Label0z.F m r+3*m.b*r.K₀
def tcE (m : Mark Ω B Ψ) (r : Remaining) : ℝ := (Bound0y.diff m r-2)/6

def OneTc (m : Mark Ω B Ψ) (r : Remaining) : Prop :=
  centerTb m r ∧ Label0z.D m r=0 ∧
  tcF m r=116*(tcE m r)^2+124*tcE m r+26 ∧
  Label0z.M m r=2*tbB m r*tcE m r-3*tbB m r+12*(tcE m r)^2-12*tcE m r-8

theorem FreeTb.labels (s : FreeTb h r O w t) (rows : FieldRows h r) : OneTc m r := by
  obtain ⟨q,z,e⟩ := ratio_one rows s.st (by
    intro ht;exact s.nt ((putConstant s.co).injective (ht.trans (map_zero _).symm)))
  have ts : t^2=((tcE m r):ℂ) := (putConstant s.co).injective (by rw [map_pow];exact e)
  have sm := s.control rows
  obtain ⟨g,b,v,d,M⟩ := s.tangent.full s.shear (one_mul _).symm sm
  have ric := s.riccati g M sm
  have mt := as_member s.st.rt
  have ok := s.fixed_un g b d v
  have R := readHarborR r g s.nw ok (rowR_small r rows s.st.base mt)
  have H := readHarborH r g s.nw ok (rowH_small r rows s.st.base mt)
  have J := readRestJ r g s.nw ok (rowJ_small r rows s.st.base mt)
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  replace J := (mul_eq_zero.mp ((div_eq_zero_iff.mp J).resolve_right na)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 s.nw))
  rw [q,Complex.ofReal_zero] at H R
  have sq : w^2= -Complex.ofRealHom (m.a*m.b) := by
    rw [s.sq,neg_mul];exact congrArg Neg.neg (Complex.ofReal_mul ..).symm
  let E := tcE m r
  let y := tcF m r-(116*E^2+124*E+26)
  have jy : (y:ℂ)=w*((6*Label0z.D m r/m.a:ℝ):ℂ) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 na)
    unfold y E tcF Label0z.F Label0z.D
    simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_pow,
      Complex.ofReal_sub,Complex.ofReal_ofNat,←ts]
    rw [show w^3=w*w^2 by ring,s.sq] at J
    field_simp
    linear_combination -(m.a:ℂ)^3*J
  have D := BoundedGn.imaginary Complex.ofRealHom m.laws.elliptic sq y jy
  have D0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp D).resolve_right m.a_ne)).resolve_left (by norm_num)
  rw [D,Complex.ofReal_zero,mul_zero] at jy
  refine ⟨z,D0,sub_eq_zero.mp (Complex.ofReal_eq_zero.mp jy),?_⟩
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (pow_ne_zero 3 na)
  unfold Label0z.M tbB
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_pow,
    Complex.ofReal_sub,Complex.ofReal_ofNat,←ts]
  rw [show w^3=w*w^2 by ring,s.sq] at J H
  rw [s.sq] at R ric
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 2 na)
  linear_combination J+H/2-(m.a:ℂ)*t*R+6*(m.a:ℂ)^2*t^2*ric

end QSR.Integration.Ord.AxisField.Lower.FastGe
