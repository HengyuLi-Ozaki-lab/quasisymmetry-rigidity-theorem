import ReadRTO
import ReadHTO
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
namespace CommonTO
open FaceZ





open CommonTL Time0s Time0t CommonTN

noncomputable def valueR3 (a b l p r t c z : ℝ) :=
  4*a^2*(4*z*a*b - 4*z*t^2 + 4*z*t*l + 12*a*b*t + 8*a*p + 80*a*c - 2*a - 4*b*r - 6*t^3 + 7*t^2*l - 2*t*l^2)

theorem decodeR3 (σ : ℕ → ℝ) :
    colR3.read σ=valueR3 (σ 0) (σ 1) (σ 2) (σ 4) (σ 6) (σ 15) (σ 16) (σ 17) := by
  have lit : colR3.read σ=(((4:ℕ):ℝ)*(((σ 0)^2)*(((((-((6:ℕ):ℝ))*((σ 15)^3))+((-((2:ℕ):ℝ))*(σ 0)))+(((-((4:ℕ):ℝ))*((σ 17)*((σ 15)^2)))+(((-((4:ℕ):ℝ))*((σ 1)*(σ 6)))+((-((2:ℕ):ℝ))*((σ 15)*((σ 2)^2))))))+(((((7:ℕ):ℝ)*((σ 2)*((σ 15)^2)))+((((8:ℕ):ℝ)*((σ 0)*(σ 4)))+(((80:ℕ):ℝ)*((σ 0)*(σ 16)))))+(((((4:ℕ):ℝ)*(σ 17))*((σ 0)*(σ 1)))+(((((4:ℕ):ℝ)*(σ 17))*((σ 15)*(σ 2)))+((((12:ℕ):ℝ)*(σ 0))*((σ 1)*(σ 15))))))))) := rfl
  rw [lit]
  unfold valueR3
  push_cast
  ring

theorem readR3 {r : Remaining} {t c z : ℝ} (s : Sheet h t c z) (rows : FieldRows h r)
    (q : r.p₂ 1=0) (rel : m.a*r.f₃ 1-3*m.a*r.m₂ 1-m.b*r.f₃ 3=0)
    (co : ConstantsIn O) (out : k h∉O) :
    valueR3 m.a m.b m.lam (r.p₂ 0) (r.p₂ 2) t c z=0 := by
  have v := (readR s rows q rel co out).2.1
  rw [decodeR3] at v
  exact v

noncomputable def valueH6 (a b l K0 p r m0 m2 f0 f2 t c : ℝ) :=
  a*(12*K0*a^2*b - 2160*a^2*b*t*c - 288*a^2*b*t - 36*a^2*b*l*p + 229*a^2*b*l*c + 120*a^2*b*l + 36*a^2*f0 - 96*a^2*m0 + 620*a^2*p*c - 72*a^2*p + 8672*a^2*c^2 + 132*a^2*c + 36*a^2 + 36*a*b^2*l*r - 36*a*b*f2 + 120*a*b*m2 + 36*a*b*p*r + 602*a*b*r*c + 108*a*b*r - 24*a*t^3*c + 36*a*t^2*l*c - 72*a*t*l^2*c - 36*b^2*r^2 - 48*t^2*r*c + 48*t*l*r*c)

theorem decodeH6 (σ : ℕ → ℝ) :
    colH6.read σ=valueH6 (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 6) (σ 7) (σ 9) (σ 10) (σ 12) (σ 15) (σ 16) := by
  have lit : colH6.read σ=((σ 0)*(((((((36:ℕ):ℝ)*((σ 0)^2))+(((-((96:ℕ):ℝ))*((σ 7)*((σ 0)^2)))+((-((72:ℕ):ℝ))*((σ 4)*((σ 0)^2)))))+(((-((36:ℕ):ℝ))*(((σ 1)^2)*((σ 6)^2)))+((((36:ℕ):ℝ)*((σ 10)*((σ 0)^2)))+(((132:ℕ):ℝ)*((σ 16)*((σ 0)^2))))))+(((((8672:ℕ):ℝ)*(((σ 0)^2)*((σ 16)^2)))+((((-((288:ℕ):ℝ))*(σ 1))*((σ 15)*((σ 0)^2)))+(((-((48:ℕ):ℝ))*(σ 6))*((σ 16)*((σ 15)^2)))))+((((-((36:ℕ):ℝ))*(σ 0))*((σ 1)*(σ 12)))+((((-((24:ℕ):ℝ))*(σ 0))*((σ 16)*((σ 15)^3)))+((((12:ℕ):ℝ)*(σ 3))*((σ 1)*((σ 0)^2)))))))+(((((((108:ℕ):ℝ)*(σ 0))*((σ 1)*(σ 6)))+(((((120:ℕ):ℝ)*(σ 0))*((σ 1)*(σ 9)))+((((120:ℕ):ℝ)*(σ 1))*((σ 2)*((σ 0)^2)))))+(((((620:ℕ):ℝ)*(σ 4))*((σ 16)*((σ 0)^2)))+((((-((2160:ℕ):ℝ))*(σ 1))*((σ 15)*((σ 16)*((σ 0)^2))))+(((-((72:ℕ):ℝ))*(σ 0))*((σ 15)*((σ 16)*((σ 2)^2)))))))+(((((-((36:ℕ):ℝ))*(σ 1))*((σ 2)*((σ 4)*((σ 0)^2))))+(((((36:ℕ):ℝ)*(σ 0))*((σ 1)*((σ 4)*(σ 6))))+((((36:ℕ):ℝ)*(σ 0))*((σ 2)*((σ 6)*((σ 1)^2))))))+((((((36:ℕ):ℝ)*(σ 0))*((σ 2)*((σ 16)*((σ 15)^2))))+((((48:ℕ):ℝ)*(σ 15))*((σ 2)*((σ 6)*(σ 16)))))+(((((229:ℕ):ℝ)*(σ 1))*((σ 2)*((σ 16)*((σ 0)^2))))+((((602:ℕ):ℝ)*(σ 0))*((σ 1)*((σ 6)*(σ 16)))))))))) := rfl
  rw [lit]
  unfold valueH6
  push_cast
  ring

theorem readH6 {r : Remaining} {t c z : ℝ} (s : Sheet h t c z) (rows : FieldRows h r)
    (q : r.p₂ 1=0) (rel : m.a*r.f₃ 1-3*m.a*r.m₂ 1-m.b*r.f₃ 3=0)
    (co : ConstantsIn O) (out : k h∉O) :
    valueH6 m.a m.b m.lam r.K₀ (r.p₂ 0) (r.p₂ 2) (r.m₂ 0) (r.m₂ 2) (r.f₃ 0) (r.f₃ 2) t c=0 := by
  have v := (readH s rows q rel co out).2.2.2.2.1
  rw [decodeH6] at v
  exact v

end CommonTO
end QSR.Integration.Ord.AxisField.Lower
