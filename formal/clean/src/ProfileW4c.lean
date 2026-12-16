import QuadW4c
import RigidW4c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 74000

namespace Transport4c

open Polynomial

noncomputable def Test (p : ℝ) (i : ℂ) (a b l q i₀ i₁ i₂ : ℝ) : Polynomial ℂ :=
  C (c0 a b l i₀ i₂) + Polynomial.X*(C (c1 b l q i₁ p i)+Polynomial.X*C (c2 a b l i₀ i₂ p))

theorem profile {O : ValuationSubring K} {E A d w x z : K} {a b l q i₀ i₁ i₂ p : ℝ} {i : ℂ}
    (co : ConstantsIn O) {v : ResidueField O}
    (tw : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
          Transcendental ℂ v)
    (g : Rigid O E A d w)
    (ab : 0 < a*b) (sq : i^2 = -1) (pos : 0 ≤ p)
    (px : x ∈ coefficients A d w) (pz : z ∈ coefficients A d w)
    (h : Tiny134 O (E^2) (A*(x+E*z)-E^2*aeval w (Test p i a b l q i₀ i₁ i₂))) :
    q=3*l ∧ i₁=0 ∧ i₀=b*l/2+(4*p-1)/6 ∧ i₂=a*l/2-a*(7-p)/(3*b) := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  apply slice ab sq pos
  apply quad tw
  have t := congrArg (aeval v) (g _ px _ pz _ h)
  simp only [Test,map_add,map_mul,aeval_C,aeval_X,map_zero] at t
  exact t

end Transport4c
end QSR.Integration.Ord.AxisField.Lower

