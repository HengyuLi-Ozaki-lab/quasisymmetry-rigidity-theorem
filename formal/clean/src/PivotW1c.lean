import SlopeW1b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

variable {O : ValuationSubring K} {ε e y z t Y Z T k q a b : K}
variable {κ c : ResidueField O}

theorem liftW1c (co : ConstantsIn O) (non : 4+(κ^3*c)^2 ≠ 0)
    {p x u : K} {w : ResidueField O} (rq : Reduces O q c)
    (ra : Reduces O a 4) (rb : Reduces O b (κ^6*c))
    (rp : Reduces O p (-w*(4+(κ^3*c)^2)))
    (obs : Reduces O (2*(p+a*x+b*u)) 0) (rel : Reduces O (u-q*x) 0) :
    Reduces O x w ∧ Reduces O u (c*w) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have rd := ra.add (rb.mul rq)
  rw [show 4+κ^6*c*c=4+(κ^3*c)^2 by ring] at rd
  have ne := rd.nonzero non
  have s := ((((obs.div two two_ne_zero).sub (rb.mul rel)).sub rp).div rd non)
  rw [mul_div_cancel_left₀ _ (two.nonzero two_ne_zero),zero_div,mul_zero,sub_zero,
    zero_sub,← neg_mul,neg_neg,mul_div_cancel_right₀ _ non] at s
  have rx : Reduces O x w := by
    convert s using 1
    rw [eq_div_iff ne]
    ring
  refine ⟨rx,?_⟩
  simpa only [sub_add_cancel,zero_add] using rel.add (rq.mul rx)

theorem thirdW1c (co : ConstantsIn O) (non : 4+(κ^3*c)^2 ≠ 0)
    (rk : Reduces O k κ) (rq : Reduces O q c)
    (ra : Reduces O (ε*a) 1) (rb : Reduces O (ε*b) (κ^6*c))
    (ry : Reduces O (ε^2*e^1*y) 1) (rY : Reduces O (ε^2*e^1*Y) c)
    (rel : Reduces O (ε^3*e^2*Z-q*(ε^3*e^2*z)) 0)
    (obs : Reduces O (ε^4*e^2*(2*(4*y^2+k^6*Y^2+4*a*z+b*Z))) 0) :
    Reduces O (ε^3*e^2*z) (-1) ∧ Reduces O (ε^3*e^2*Z) (c*(-1)) := by
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have r := four.mul ra
  rw [mul_one] at r
  have p := (four.mul (ry.pow 2)).add ((rk.pow 6).mul (rY.pow 2))
  rw [show 4*(1:ResidueField O)^2+κ^6*c^2= -(-1)*(4+(κ^3*c)^2) by ring] at p
  refine liftW1c co non rq r rb p ?_ rel
  convert obs using 1
  ring

theorem fourthW1c (co : ConstantsIn O) (non : 4+(κ^3*c)^2 ≠ 0)
    (rk : Reduces O k κ) (rq : Reduces O q c)
    (ra : Reduces O (ε*a) 1) (rb : Reduces O (ε*b) (κ^6*c))
    (ry : Reduces O (ε^2*e^1*y) 1) (rY : Reduces O (ε^2*e^1*Y) c)
    (rz : Reduces O (ε^3*e^2*z) (-1)) (rZ : Reduces O (ε^3*e^2*Z) (c*(-1)))
    (rel : Reduces O (ε^4*e^3*T-q*(ε^4*e^3*t)) 0)
    (obs : Reduces O (ε^5*e^3*(2*(3*(4*y*z+k^6*Y*Z)+4*a*t+b*T))) 0) :
    Reduces O (ε^4*e^3*t) 3 ∧ Reduces O (ε^4*e^3*T) (c*3) := by
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have r := four.mul ra
  rw [mul_one] at r
  have p := three.mul (((four.mul ry).mul rz).add (((rk.pow 6).mul rY).mul rZ))
  rw [show 3*(4*1*(-1)+κ^6*c*(c*(-1)))= -3*(4+(κ^3*c)^2) by ring] at p
  refine liftW1c co non rq r rb p ?_ rel
  convert obs using 1
  ring

theorem contradictionW1c (co : ConstantsIn O) (non : 4+(κ^3*c)^2 ≠ 0)
    (rk : Reduces O k κ)
    (ry : Reduces O (ε^2*e^1*y) 1) (rY : Reduces O (ε^2*e^1*Y) c)
    (rz : Reduces O (ε^3*e^2*z) (-1)) (rZ : Reduces O (ε^3*e^2*Z) (c*(-1)))
    (rt : Reduces O (ε^4*e^3*t) 3) (rT : Reduces O (ε^4*e^3*T) (c*3))
    (obs : Reduces O (ε^6*e^4*(2*(4*(y*t+z^2)+k^6*(Y*T+Z^2)))) 0) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have p := two.mul ((four.mul ((ry.mul rt).add (rz.pow 2))).add
    ((rk.pow 6).mul ((rY.mul rT).add (rZ.pow 2))))
  have eq := p.unique (v:=0) (by convert obs using 1;ring)
  exact (mul_ne_zero (by norm_num : (8:ResidueField O) ≠ 0) non) (by linear_combination eq)

end QSR.Integration.Ord.AxisField.Lower
