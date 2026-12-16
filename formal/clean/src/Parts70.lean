import Jets70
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

noncomputable def slow70 {F : Type} [Field F] (x d s p q : F) :=
  (8*(x^2+d)*s^2+24*x*s*p)+(4*s*q+4*p^2)
noncomputable def fast70 {F : Type} [Field F] (x d f : F) :=
  16*((5*x^4-7*x^2*d)+(x*f+d^2))

include co st g hw hu hx hy hd he hf in
theorem parts70 :
    Reduces O (η^2 * slow70 ((k h)⁻¹ * δ^[1] (k h)) ((k h)⁻¹ * δ^[2] (k h))
        (q68 h + W h^2 + δ (W h)) (δ (δ (W h))) (δ (δ (δ (W h)))))
        (16*v^2*(e-2*x*y+2*y^2)) ∧
    Reduces O (η^4 * fast70 ((k h)⁻¹ * δ^[1] (k h)) ((k h)⁻¹ * δ^[2] (k h))
        ((k h)⁻¹ * δ^[3] (k h))) (16*(x*f+d^2-2*x^2*d)) := by
  obtain ⟨a,b,c⟩ := k70 h co hx hd hf
  obtain ⟨s,p,q⟩ := w70 h co st g hw hu hx hy hd he
  have r4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have r5 : Reduces O 5 5 := by simpa only [map_ofNat] using co.specialize (5:ℂ)
  have r7 : Reduces O 7 7 := by simpa only [map_ofNat] using co.specialize (7:ℂ)
  have r8 : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have r16 : Reduces O 16 16 := by simpa only [map_ofNat] using co.specialize (16:ℂ)
  have r24 : Reduces O 24 24 := by simpa only [map_ofNat] using co.specialize (24:ℂ)
  constructor
  · unfold slow70
    convert (((r8.mul ((a.pow 2).add b)).mul (s.pow 2)).add
      (((r24.mul a).mul s).mul p)).add (((r4.mul s).mul q).add (r4.mul (p.pow 2))) using 1 <;> ring
  · unfold fast70
    convert r16.mul (((r5.mul (a.pow 4)).sub ((r7.mul (a.pow 2)).mul b)).add
      ((a.mul c).add (b.pow 2))) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
