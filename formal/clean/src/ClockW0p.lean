import ClockN1q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {e : K}

theorem clockW0p (g : MovingW0j h O e 1) :
    let b := bendN1q h e/e
    let x := corrN1q h e/e
    let y := (e^3*δ (δ (X h))-2)/e
    let z := (e^4*δ (δ (δ (X h)))-6)/e
    δ b=(b+8*x)/e-b*x ∧ y=3*x+e*(x^2+δ x) ∧ z=2*y+6*x+e*(2*x*y+δ y) := by
  intro b x y z
  have ne := g.ne
  have eb : e*b=bendN1q h e := mul_div_cancel₀ _ ne
  have ex : e*x=corrN1q h e := mul_div_cancel₀ _ ne
  have el : e^2*δ (X h)=1+e*x := by rw [ex];unfold corrN1q;ring
  have em : e^3*δ (δ (X h))=2+e*y := by unfold y;rw [mul_div_cancel₀ _ ne];ring
  have en : e^4*δ (δ (δ (X h)))=6+e*z := by unfold z;rw [mul_div_cancel₀ _ ne];ring
  have de : δ e = -(1+e*x) := by
    rw [←el,eq_inv_of_mul_eq_one_left g.one,Derivation.leibniz_inv,smul_eq_mul]
    ring
  obtain ⟨db,dx⟩ := clockN1q g
  rw [←eb,←ex,Derivation.leibniz,smul_eq_mul,smul_eq_mul,de] at db
  rw [←ex,em,el,Derivation.leibniz,smul_eq_mul,smul_eq_mul,de] at dx
  have dy := congrArg δ em
  have d2 : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  simp only [map_add,d2,zero_add,Derivation.leibniz,Derivation.leibniz_pow,nsmul_eq_mul,
    smul_eq_mul,Nat.cast_ofNat,show 3-1=2 by decide,de] at dy
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 ne)
    rw [show e^2*((b+8*x)/e-b*x)=e*(b+8*x)-e^2*b*x by field_simp <;> ring]
    linear_combination db
  · apply mul_left_cancel₀ ne
    linear_combination -dx
  · apply mul_left_cancel₀ ne
    linear_combination e*dy + (3*(1+e*x))*em - en

end QSR.Integration.Ord.AxisField.Lower
