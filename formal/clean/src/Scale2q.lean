import Laws2q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem scale2q (h : Ready u m) {η : K} (hx : η*X h = 1) :
    let T := η*k h^2
    let a := realInclusion m.a
    let l := realInclusion m.lam
    let J := y2g h
    let τ := inc (torsion h)
    let w := W h
    let p := η^2*δ (X h)
    let f := η^3*δ (δ (X h))
    let A := η*J
    let B := η^2*δ J
    let C := η^3*δ (δ J)
    let E := η^4*δ (δ (δ J))
    let w1 := δ w
    let w2 := η*δ (δ w)
    w1=A/T-w^2-q68 h ∧
    w2=(B-2*A)/T-2*η*w*w1 ∧
    η^2*δ (δ (δ w))=(C-4*B+(4-2*p)*A)/T-2*η^2*w1^2-2*η*w*w2 ∧
    2*a*(η*τ)=a*l*η-a^2*η^2/T-A ∧
    2*a*(η^2*δ τ)=2*a^2*η^2/T-B ∧
    2*a*(η^3*δ (δ τ))= -a^2*η^2*(4-2*p)/T-C ∧
    2*a*(η^4*δ (δ (δ τ)))= -a^2*η^2*(-8+12*p-2*f)/T-E := by
  intro T a l J τ w p f A B C E w1 w2
  obtain ⟨v,v2,v3⟩ := invlaw2q h
  obtain ⟨r1,r2,r3⟩ := wlaw2q h
  obtain ⟨s1,s2,s3,s4⟩ := tlaw2q h
  have ne : η≠0 := left_ne_zero_of_mul (show η*X h≠0 by rw [hx];exact one_ne_zero)
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have inv : (k h^2)⁻¹=η/T := by unfold T;field_simp
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · unfold w1 w A J
    rw [r1,inv]
    ring
  · unfold w2 w1 w B A J
    rw [r2,v,inv]
    linear_combination -2*η/T*y2g h*hx
  · unfold w2 w1 w C B A J p
    rw [r3,v2,v,inv]
    linear_combination 4*η/T*(η*X h*y2g h+y2g h-η*δ (y2g h))*hx
  · rw [mul_left_comm (2*a),show 2*a*τ=_ from s1,inv]
    unfold A J a l
    ring
  · rw [mul_left_comm (2*a),show 2*a*δ τ=_ from s2,v,inv]
    unfold B J a
    linear_combination 2*(realInclusion m.a)^2*η^2/T*hx
  · rw [mul_left_comm (2*a),show 2*a*δ (δ τ)=_ from s3,v2,inv]
    unfold C J p a
    linear_combination -4*(realInclusion m.a)^2*η^2/T*(η*X h+1)*hx
  · rw [mul_left_comm (2*a),show 2*a*δ (δ (δ τ))=_ from s4,v3,inv]
    unfold E J p f a
    linear_combination (realInclusion m.a)^2*η^2/T*
      (8*(η^2*X h^2+η*X h+1)-12*η^2*δ (X h))*hx

end QSR.Integration.Ord.AxisField.Lower
