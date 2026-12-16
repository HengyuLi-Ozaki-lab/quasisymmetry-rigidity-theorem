import Low97
import Pair97
import Data97H

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

/-- Multiplying H by -2i converts its wedges to differences. Retain the
    smaller factor J/Z in the correction until the last reduction. -/
private theorem hform98 (k : K) {η Z J Z₁ J₁ Z₂ J₂ Z₃ J₃ I P Q V a : K}
    (nz : Z ≠ 0) (nj : J ≠ 0)
    (hp : 2*I*P = Z₃*J-Z*J₃) (hq : 2*I*Q = Z₂*J₁-Z₁*J₂)
    (hv : 2*I*V = Z₂-J₂) :
    -2*I*(η^3*(-2*(P+Q)-k^2*a*V)/(Z*J)) =
      2*(η^3*Z₃/Z-η^3*J₃/J+η^2*Z₂/Z*(η*J₁/J)-η*Z₁/Z*(η^2*J₂/J))+
        a*(η/(k⁻¹^2*J))*(η^2*Z₂/Z-η^2*J₂/J*(J/Z)) := by
  calc
    _ = η^3*(2*(2*I*P+2*I*Q)+k^2*a*(2*I*V))/(Z*J) := by ring
    _ = _ := by
      rw [hp,hq,hv]
      field_simp
      ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}
variable {co : ConstantsIn O} {v b d u₁ z₂ u₂ γ z₃ u₃ : ResidueField O} {i : ℂ}

theorem h98 (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (pZ : Reduces O (η^3*δ^[3] (big95 h i)/big95 h i) z₃)
    (pJ : Reduces O (η^3*δ^[3] (little95 h i)/little95 h i) u₃)
    (low : Light97 h r O η 3 face97H) :
    2*(z₃-u₃+z₂*u₁-d*u₂)+putConstant co (m.a:ℂ)*γ*z₂=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨ii,_,_,nx,_,_,_,_,_,fac,nZ,nJ,rZ,rJ,_,rate,_⟩ := chart
  obtain ⟨s₁,r₂,s₂,rg⟩ := pt
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have small := rJ.div rZ (mul_ne_zero two_ne_zero nx)
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero nk)),zero_div] at small
  have hp := (split_pair97 h r ii 0 3).2
  rw [Function.iterate_zero_apply,Function.iterate_zero_apply] at hp
  have hq := (split_pair97 h r ii 1 2).2
  have hv : 2*algebraMap ℂ K i*read55 h r (vec97 2).2 =
      δ^[2] (big95 h i)-δ^[2] (little95 h i) := by
    rw [(split_vec97 h r i 2).1,(split_vec97 h r i 2).2]
    ring
  change Reduces O (η^3*(-2*(read55 h r (pair97 true 0 3)+read55 h r (pair97 true 1 2))-
    (k h)^2*realInclusion m.a*read55 h r (vec97 2).2)/disc94 h r) 0 at low
  have two : Reduces O (2:K) 2 := by
    simpa only [map_ofNat] using co.specialize 2
  have a : Reduces O (realInclusion m.a) (putConstant co (m.a:ℂ)) := co.specialize _
  have lhs := (two.neg.mul (co.specialize i)).mul low
  rw [mul_zero,← fac,hform98 (k h) nZ nJ hp hq hv] at lhs
  have rhs := (two.mul (((pZ.sub pJ).add (r₂.mul s₁)).sub (rate.mul s₂))).add
    ((a.mul rg).mul (r₂.sub (s₂.mul small)))
  rw [mul_zero,sub_zero] at rhs
  exact rhs.unique lhs

end QSR.Integration.Ord.AxisField.Lower
