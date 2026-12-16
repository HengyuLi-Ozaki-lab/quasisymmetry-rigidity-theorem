import Slots70
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {w v x y d e f : ResidueField O}
variable (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (η * X h) x) (hy : Reduces O (η * y68 h) y)
    (hd : Reduces O (η^2 * δ (X h)) d) (he : Reduces O (η^2 * δ (y68 h)) e)
    (hf : Reduces O (η^3 * δ (δ (X h))) f)

include co hx hd hf in
theorem k70 :
    Reduces O (η * ((k h)⁻¹ * δ^[1] (k h))) x ∧
    Reduces O (η^2 * ((k h)⁻¹ * δ^[2] (k h))) (x^2+d) ∧
    Reduces O (η^3 * ((k h)⁻¹ * δ^[3] (k h))) (x^3+3*x*d+f) := by
  have nz : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h) = k h*X h := (mul_div_cancel₀ _ nz).symm
  obtain ⟨d2,d3⟩ := product_rates68 dk
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  refine ⟨?_,?_,?_⟩
  · change Reduces O (η*((k h)⁻¹ * δ (k h))) x
    rwa [dk,← mul_assoc (k h)⁻¹,inv_mul_cancel₀ nz,one_mul]
  · change Reduces O (η^2*((k h)⁻¹ * δ (δ (k h)))) _
    rw [d2,← mul_assoc (k h)⁻¹,inv_mul_cancel₀ nz,one_mul,mul_add,← mul_pow]
    exact (hx.pow 2).add hd
  · change Reduces O (η^3*((k h)⁻¹ * δ (δ (δ (k h))))) _
    rw [d3,← mul_assoc (k h)⁻¹,inv_mul_cancel₀ nz,one_mul]
    convert ((hx.pow 3).add ((three.mul hx).mul hd)).add hf using 1
    ring

include co hu hx hy hd he in
theorem u70 :
    Reduces O (η*δ (U h)) (v*(y-2*x)) ∧
    Reduces O (η^2*δ (δ (U h))) (v*((y-2*x)^2+(e-2*d))) := by
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  obtain ⟨d2,_⟩ := product_rates68 (du68 h)
  obtain ⟨e1,_⟩ := shift_rates68 h
  have p := hy.sub (two.mul hx)
  have dp := he.sub (two.mul hd)
  constructor
  · rw [du68]
    convert hu.mul p using 1
    ring
  · rw [d2,e1]
    convert hu.mul ((p.pow 2).add dp) using 1
    ring

include co st g hw hu hx hy hd he in
theorem w70 :
    Reduces O (q68 h + W h^2 + δ (W h)) (-2*v) ∧
    Reduces O (η * δ (δ (W h))) (-2*(v*(y-2*x))) ∧
    Reduces O (η^2 * δ (δ (δ (W h)))) (-2*(v*((y-2*x)^2+(e-2*d)))) := by
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have err := error70 h co st g
  have z0 := err 0
  rw [pow_zero,one_mul,Function.iterate_zero_apply,error68] at z0
  have z : Reduces O (q68 h + W h^2 + δ (W h)) (-2*v) := by
    convert z0.sub (two.mul hu) using 1 <;> ring
  have q := (co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ))
  have w1 := (z.sub (q.add (hw.pow 2)))
  change Reduces O (q68 h + W h ^ 2 + δ (W h) - (q68 h + W h ^ 2)) _ at w1
  rw [add_sub_cancel_left] at w1
  have sm := g.tiny.mul w1
  rw [zero_mul] at sm
  obtain ⟨one,two',_⟩ := error_rates68 h
  obtain ⟨u1,u2⟩ := u70 h co hu hx hy hd he
  have z1 : Reduces O (η*δ (error68 h)) 0 := by simpa only [pow_one] using err 1
  have z2 : Reduces O (η^2*δ (δ (error68 h))) 0 := err 2
  rw [one] at z1
  rw [two'] at z2
  have w2 : Reduces O (η * δ (δ (W h))) (-2*(v*(y-2*x))) := by
    convert (z1.sub ((two.mul hw).mul sm)).sub (two.mul u1) using 1 <;> ring
  refine ⟨z,w2,?_⟩
  convert ((z2.sub (two.mul (sm.pow 2))).sub
      ((two.mul hw).mul (g.tiny.mul w2))).sub (two.mul u2) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
