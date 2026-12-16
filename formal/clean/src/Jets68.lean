import JetsSlots68
import JetsLaw68
import Terms68
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
variable {w v x y dx dy ddx ddy : ResidueField O}
variable (co : ConstantsIn O) (small : Reduces O (k h)⁻¹ 0)
  (reg : ∀ z ∈ intrinsic h, δ z / z ∈ O)
  (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
  (hx : Reduces O (X h) x) (hy : Reduces O (y68 h) y)
  (hdx : Reduces O (δ (X h)) dx) (hdy : Reduces O (δ (y68 h)) dy)
  (hddx : Reduces O (δ (δ (X h))) ddx) (hddy : Reduces O (δ (δ (y68 h))) ddy)

include co hx hdx hddx in
theorem curvature_rates68 :
    Reduces O ((k h)⁻¹ * δ^[1] (k h)) x ∧
    Reduces O ((k h)⁻¹ * δ^[2] (k h)) (x^2+dx) ∧
    Reduces O ((k h)⁻¹ * δ^[3] (k h)) (x^3+3*x*dx+ddx) := by
  have nz : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h) = k h*X h := (mul_div_cancel₀ _ nz).symm
  obtain ⟨d2,d3⟩ := product_rates68 dk
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  refine ⟨?_,?_,?_⟩
  · change Reduces O ((k h)⁻¹ * δ (k h)) x
    rwa [dk,← mul_assoc,inv_mul_cancel₀ nz,one_mul]
  · change Reduces O ((k h)⁻¹ * δ (δ (k h))) _
    rw [d2,← mul_assoc,inv_mul_cancel₀ nz,one_mul]
    exact (hx.pow 2).add hdx
  · change Reduces O ((k h)⁻¹ * δ (δ (δ (k h)))) _
    rw [d3,← mul_assoc,inv_mul_cancel₀ nz,one_mul]
    exact ((hx.pow 3).add ((three.mul hx).mul hdx)).add hddx

include co hu hx hy hdx hdy hddx hddy in
theorem torsion_rates68 :
    Reduces O (δ (U h)) (v*(y-2*x)) ∧
    Reduces O (δ (δ (U h))) (v*((y-2*x)^2+(dy-2*dx))) ∧
    Reduces O (δ (δ (δ (U h))))
      (v*((y-2*x)^3+3*(y-2*x)*(dy-2*dx)+(ddy-2*ddx))) := by
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  obtain ⟨d2,d3⟩ := product_rates68 (du68 h)
  obtain ⟨e1,e2⟩ := shift_rates68 h
  have p := hy.sub (two.mul hx)
  have dp := hdy.sub (two.mul hdx)
  have ddp := hddy.sub (two.mul hddx)
  refine ⟨?_,?_,?_⟩
  · rw [du68]
    exact hu.mul p
  · rw [d2,e1]
    exact hu.mul ((p.pow 2).add dp)
  · rw [d3,e2,e1]
    exact hu.mul (((p.pow 3).add ((three.mul p).mul dp)).add ddp)

include co small reg hw hu hx hy hdx hdy hddx hddy in
theorem regular_jets68 :
    Reduces O ((k h)⁻¹ * δ^[1] (k h)) x ∧
    Reduces O ((k h)⁻¹ * δ^[2] (k h)) (x^2+dx) ∧
    Reduces O ((k h)⁻¹ * δ^[3] (k h)) (x^3+3*x*dx+ddx) ∧
    Reduces O (algebraMap ℂ K (m.a:ℂ) * δ^[1] (j h))
      (w1_68 (putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ)) w v x y dx dy ddx ddy) ∧
    Reduces O (algebraMap ℂ K (m.a:ℂ) * δ^[2] (j h))
      (w2_68 (putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ)) w v x y dx dy ddx ddy) ∧
    Reduces O (algebraMap ℂ K (m.a:ℂ) * δ^[3] (j h))
      (w3_68 (putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ)) w v x y dx dy ddx ddy) ∧
    Reduces O (algebraMap ℂ K (m.a:ℂ) * δ^[4] (j h))
      (w4_68 (putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ)) w v x y dx dy ddx ddy) := by
  obtain ⟨k1,k2,k3⟩ := curvature_rates68 h co hx hdx hddx
  obtain ⟨u1,u2,u3⟩ := torsion_rates68 h co hu hx hy hdx hdy hddx hddy
  obtain ⟨eq1,eq2,eq3⟩ := error_rates68 h
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have six : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  let c := putConstant co (m.a:ℂ) * putConstant co (m.b:ℂ)
  have cq : Reduces O (q68 h) c :=
    (co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ))
  have r0 : Reduces O (error68 h) 0 := error_small68 h co small reg 0
  have r1 : Reduces O (δ (error68 h)) 0 := error_small68 h co small reg 1
  have r2 : Reduces O (δ (δ (error68 h))) 0 := error_small68 h co small reg 2
  have r3 : Reduces O (δ (δ (δ (error68 h)))) 0 := error_small68 h co small reg 3
  have d1 : Reduces O (δ (W h)) (w1_68 c w v x y dx dy ddx ddy) := by
    convert ((r0.sub (two.mul hu)).sub cq).sub (hw.pow 2) using 1
    · unfold error68
      ring
    · unfold w1_68
      ring
  have d2 : Reduces O (δ (δ (W h))) (w2_68 c w v x y dx dy ddx ddy) := by
    convert (r1.sub (two.mul u1)).sub ((two.mul hw).mul d1) using 1
    · rw [eq1]
      ring
    · unfold w2_68 w1_68
      ring
  have d3 : Reduces O (δ (δ (δ (W h)))) (w3_68 c w v x y dx dy ddx ddy) := by
    convert ((r2.sub (two.mul u2)).sub ((two.mul hw).mul d2)).sub (two.mul (d1.pow 2)) using 1
    · rw [eq2]
      ring
    · unfold w3_68 w2_68 w1_68
      ring
  have d4 : Reduces O (δ (δ (δ (δ (W h))))) (w4_68 c w v x y dx dy ddx ddy) := by
    convert ((r3.sub (two.mul u3)).sub ((two.mul hw).mul d3)).sub ((six.mul d1).mul d2) using 1
    · rw [eq3]
      ring
    · unfold w4_68 w3_68 w2_68 w1_68
      ring
  refine ⟨k1,k2,k3,?_,?_,?_,?_⟩
  · rw [scaled_rates68]
    exact d1
  · rw [scaled_rates68]
    exact d2
  · rw [scaled_rates68]
    exact d3
  · rw [scaled_rates68]
    exact d4


end QSR.Integration.Ord.AxisField.Lower

