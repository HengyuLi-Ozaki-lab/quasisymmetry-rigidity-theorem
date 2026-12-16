import LiftSte
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa
namespace Flat

variable {x t T : K}

theorem perturb (x y v D H H1 : K)
    (e : x^2*y=v*x^2+D) (s : drift x x=H) (d : drift x H=H1) (nc : δ v=0) (nd : δ D=0) :
    x^4*δ y= -2*D*H ∧ x^6*δ (δ y)= -2*x*D*H1+8*D*H^2 := by
  have u : drift x v=0 := by rw [drift,nc,mul_zero]
  have j : drift x D=0 := by rw [drift,nd,mul_zero]
  have z : x^4*δ y= -2*D*H := by
    rw [lift _ _ _ _ e rfl,drift_sum,drift_mul,drift_pow,s,u,j]
    ring
  refine ⟨z,?_⟩
  have g : drift x (-2)=0 := by rw [drift,map_neg,twoD,neg_zero,mul_zero]
  rw [extend _ _ _ _ z rfl,drift_mul,drift_mul,s,g,j,d];ring

theorem Conic.torque (g : Conic h x t T) :
    ∃ v : ℝ, let D := tauAmp (q68 h) (realInclusion m.b) t
             x^2*FaceZ.torque h=realInclusion v*x^2+D ∧
             x^4*δ (FaceZ.torque h)= -2*D*H x t T ∧
             x^6*δ (δ (FaceZ.torque h))= -2*x*D*H1 x t T (q68 h)+8*D*H x t T^2 := by
  obtain ⟨b,ht⟩ := g.ct
  let v := m.lam/2+(m.a*m.b)*m.b*b^2/8
  let D := tauAmp (q68 h) (realInclusion m.b) t
  have p := g.dp
  unfold drive at p
  have cc := nz h
  field_simp at p
  have e : x^2*FaceZ.torque h=realInclusion v*x^2+D := by
    apply mul_left_cancel₀ ((map_ne_zero realInclusion).mpr m.a_ne)
    unfold v D tauAmp
    simp only [map_add,map_div₀,map_mul,map_pow,map_ofNat,←ht]
    change realInclusion m.a*(x^2*FaceZ.torque h)=_
    rw [show q68 h=realInclusion m.a*realInclusion m.b from rfl] at p ⊢
    linear_combination -p/8
  have nd : δ D=0 := by
    have z : D=realInclusion ((m.a*m.b)*m.b*(27*b+14)/8) := by
      simp only [D,tauAmp,ht,map_add,map_div₀,map_mul,map_ofNat]
      rfl
    rw [z,realD]
  exact ⟨v,e,perturb _ _ _ _ _ _ e g.s g.hOne (realD v) nd⟩

end Flat
end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
