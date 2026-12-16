import GradeTK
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
namespace CommonTK
open FaceZ





variable {η : K} {R Z T : ResidueField O}
theorem five (g : ClockW0j h O η R) {γ L : K} {y z : ResidueField O}
    (mg0 : γ∈intrinsic h) (ng0 : γ≠0) (m0 : L∈intrinsic h)
    (d0 : Reduces O (η*δ γ/γ) (-y)) (v0 : Reduces O (γ*L) z) :
    Reduces O (γ*η^1*(δ L)) (y*z) ∧
    Reduces O (γ*η^2*(δ (δ L))) ((y+1*R)*y*z) ∧
    Reduces O (γ*η^3*(δ (δ (δ L)))) ((y+2*R)*(y+1*R)*y*z) ∧
    Reduces O (γ*η^4*(δ (δ (δ (δ L))))) ((y+3*R)*(y+2*R)*(y+1*R)*y*z) ∧
    Reduces O (γ*η^5*(δ (δ (δ (δ (δ L)))))) ((y+4*R)*(y+3*R)*(y+2*R)*(y+1*R)*y*z) := by
  have v1 := jetW1i h g.still mg0 ng0 m0 d0 v0
  have mg1 := mul_mem mg0 g.me
  have ng1 := mul_ne_zero ng0 g.ne
  have m1 := intrinsic_stable h _ m0
  have d1 := CommonTA.logStep g ng0 d0
  have v2 := jetW1i h g.still mg1 ng1 m1 d1 v1
  have mg2 := mul_mem mg1 g.me
  have ng2 := mul_ne_zero ng1 g.ne
  have m2 := intrinsic_stable h _ m1
  have d2 := CommonTA.logStep g ng1 d1
  have v3 := jetW1i h g.still mg2 ng2 m2 d2 v2
  have mg3 := mul_mem mg2 g.me
  have ng3 := mul_ne_zero ng2 g.ne
  have m3 := intrinsic_stable h _ m2
  have d3 := CommonTA.logStep g ng2 d2
  have v4 := jetW1i h g.still mg3 ng3 m3 d3 v3
  have mg4 := mul_mem mg3 g.me
  have ng4 := mul_ne_zero ng3 g.ne
  have m4 := intrinsic_stable h _ m3
  have d4 := CommonTA.logStep g ng3 d3
  have v5 := jetW1i h g.still mg4 ng4 m4 d4 v4
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [pow_one];exact v1
  · convert v2 using 1 <;> ring
  · convert v3 using 1 <;> ring
  · convert v4 using 1 <;> ring
  · convert v5 using 1 <;> ring

end CommonTK
end QSR.Integration.Ord.AxisField.Lower
