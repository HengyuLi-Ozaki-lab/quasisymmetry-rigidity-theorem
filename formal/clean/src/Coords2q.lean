import Scale2q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem scalesJ2q (h : Ready u m) (s : ℂ) {η : K} (hx : η*X h=1) :
    let A := algebraMap ℂ K s
    let z := z2g h s
    let j := y2g h
    let w := W h
    let p := η^2*δ (X h)
    let f := η^3*δ (δ (X h))
    let t := η^4*δ (δ (δ (X h)))
    η*j=A*(1-η*w)+η*z ∧
    η^2*δ j=A*(p-η^2*δ w)+η*(η*δ z) ∧
    η^3*δ (δ j)=A*(f-η^2*(η*δ (δ w)))+η*(η^2*δ (δ z)) ∧
    η^4*δ (δ (δ j))=A*(t-η^2*(η^2*δ (δ (δ w))))+η*(η^3*δ (δ (δ z))) := by
  intro A z j w p f t
  have e : A*x2g h+z=j := add_sub_cancel _ _
  have aux {b c d : K} (e : A*b+c=d) : A*δ b+δ c=δ d := by
    rw [←e,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      show δ A=0 from Derivation.map_algebraMap _ _,mul_zero,add_zero]
  obtain ⟨e1,e2,e3⟩ := And.intro (aux e) (And.intro (aux (aux e)) (aux (aux (aux e))))
  simp only [x2g,map_sub] at e e1 e2 e3
  unfold p f t w
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -η*e + A*hx
  · linear_combination -η^2*e1
  · linear_combination -η^3*e2
  · linear_combination -η^4*e3

end QSR.Integration.Ord.AxisField.Lower
