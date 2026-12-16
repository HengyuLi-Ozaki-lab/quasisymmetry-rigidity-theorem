import Final2o
import Gamma2o
import Bridge2o

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

variable {O : ValuationSubring K}
variable {p A t w d j v L R Z : ResidueField O}

theorem gamma_eq2o {F : Type} [Field F] [CharZero F] (p A t w d j v L R Z : F)
    (np : p+2≠0) (nt : t≠0)
    (eq : 8*(p+2)*t*(5*p*(numO2n p A t w d j v L R Z/(8*(p+2))) +
        numS2n p A t w d j v L R Z/(8*(p+2))) = t*gamma2o p A t w d j v L R Z) :
    factorQ2n p t (t*p/(p+2)^2) d j w L v = 0 := by
  have nz : 8*(p+2) ≠ 0 := mul_ne_zero (by norm_num) np
  rw [← mul_div_assoc,← add_div,mul_comm (8*(p+2)) t,mul_assoc t,mul_div_cancel₀ _ nz] at eq
  have val := mul_left_cancel₀ nt eq
  have f := gamma_spec2o p A t w d j v L R Z np
  rw [← val,add_sub_cancel_left,sub_self] at f
  exact (mul_eq_zero.mp f.symm).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ np))

theorem gamma_residue2o (co : ConstantsIn O) (np : p+2≠0) (nt : t≠0)
    {P T Y O₁ S₁ : K}
    (rp : Reduces O P p) (rt : Reduces O T t) (ry : Reduces O Y 0)
    (ro : Reduces O O₁ (numO2n p A t w d j v L R Z/(8*(p+2))))
    (rs : Reduces O S₁ (numS2n p A t w d j v L R Z/(8*(p+2))))
    (eq : Reduces O (2*(P+2)^2*Y+8*(P+2)*T*(5*P*O₁+S₁)) (t*gamma2o p A t w d j v L R Z)) :
    factorQ2n p t (t*p/(p+2)^2) d j w L v = 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have five : Reduces O 5 5 := by simpa only [map_ofNat] using co.specialize (5:ℂ)
  have eight : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have u := rp.add two
  have a := ((two.mul (u.mul u)).mul ry).add (((eight.mul u).mul rt).mul (((five.mul rp).mul ro).add rs))
  rw [← sq,mul_zero,zero_add] at a
  exact gamma_eq2o _ _ _ _ _ _ _ _ _ _ np nt (a.unique eq)

end QSR.Integration.Ord.AxisField.Lower
