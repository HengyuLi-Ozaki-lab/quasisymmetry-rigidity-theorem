import EndsN1q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

noncomputable def principalN1r {F : Type} [Field F] (a w b x y z d r : F) :=
    2*a^2*(d+2*z+4*b*x+24*x^2+w*(4*x-8*y-16*r*x+6*b))

noncomputable def quadN1r {F : Type} [Field F] (a b l p q r w v : F) :=
   16*v^2-36*v*w+(12-(4*p-2*b*r/a-b*l))*w^2-6*b*q*w+a*b*(2*p-4*b*r/a+b*l-5)

theorem clearN1r {F : Type} [Field F] [CharZero F]
    {a b l p q r w v j z f t : F} (na : a≠0)
    (h : principalN1r a w (-8*j) j (-1*j) z (-2*z) 0+
      errorN1q a (a*b) l w f p q r 0 t 0 (-4) 1 1 0 0=0) (hj : j= -2*v) :
    quadN1r a b l p q r w v=0 := by
  subst j
  unfold principalN1r errorN1q at h
  apply mul_left_cancel₀ (show -4*a^2≠0 by exact mul_ne_zero (by norm_num) (pow_ne_zero 2 na))
  rw [mul_zero]
  convert h using 1
  unfold quadN1r
  field_simp
  ring
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {e : K}

noncomputable def tailN1r (h : Ready u m) (r : Remaining) (e : K) :=
    errorN1q (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
      (k h)⁻¹ (V76 h) e (e^2*k h^2) (e*X h) (e^2*δ (X h)) (e*δ (V76 h)) (e^2*δ (δ (V76 h)))

theorem cancelN1r (a w b x y z d t : K) (ne : e≠0) :
    e^2*(principalN1r a w (b/e) (x/e) (y/e) (z/e^2) (d/e^2) x+t) =
      2*a^2*(d+2*z+4*b*x+24*x^2+e*w*(4*x-8*y-16*x*x+6*b))+e^2*t := by
  unfold principalN1r
  simp only [div_eq_mul_inv,←inv_pow]
  have eq := mul_inv_cancel₀ ne
  linear_combination (2*a^2*((e*e⁻¹+1)*(d+2*z+4*b*x+24*x^2)+e*w*(4*x-8*y-16*x*x+6*b)))*eq

theorem principalExactN1r (r : Remaining) (rows : FieldRows h r)
    (g : MovingW0j h O e 1) :
    let b := bendN1q h e
    let x := corrN1q h e
    let z := b+8*x
    principalN1r (realInclusion m.a) (W h) (b/e) (x/e) (e*δ x/e) (z/e^2)
      (e*δ z/e^2) x + tailN1r h r e=0 := by
  intro b x z
  have van := normN1q (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h) (realInclusion r.K₀)
    (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    (k h) (k h)⁻¹ (X h) (δ (X h)) (δ (δ (X h))) (V76 h) (δ (V76 h)) (δ (δ (V76 h))) e g.one
  dsimp only at van
  rw [exactW1i h r rows,mul_zero] at van
  have d8 : δ (8:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (8:ℂ)
  have d : e*δ z=(8-2*b)*x+8*(e*δ x) := by
    rw [show z=b+8*x by rfl,map_add,Derivation.leibniz,d8,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,mul_add]
    rw [show e*δ b=(8-2*b)*x from (clockN1q g).1]
    ring
  rw [d,show e*δ x=_ from (clockN1q g).2]
  apply mul_left_cancel₀ (pow_ne_zero 2 g.ne)
  rw [mul_zero]
  rw [cancelN1r _ _ _ _ _ _ _ _ g.ne]
  convert van.symm using 1
  simp only [z,b,x,bendN1q,corrN1q,principalN1r,tailN1r]
  ring

end QSR.Integration.Ord.AxisField.Lower
