import SpectralW4l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 14000000
set_option maxRecDepth 74000
set_option Elab.async false
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}

open Drift4d

def final0 (a w d i P A E : K) : K :=
  E^5*(1584*a^4*d*w^2 - 816*a^3*d*P*w + 768*a^2*P*w^2)+A*E^2*(64*i*a^4*w^2 - 64*i*a^3*P*w)

def final1 (a w d P E : K) : K :=
  E^5*(-(1920*a^4*d*w^2) - 960*a^3*d*P*w)

def Bad5 (R : Subring K) (σ : ℕ → K) (p : ℝ) : Prop :=
  let A:=σ 9
  let d:=σ 10
  let E:=base σ
  let P:=pc.eval σ/(A*d)
  ∃ u∈R, ∃ v∈R, ∃ z∈R, ∃ t∈R,
    (p=0 ∧ final0 (σ 2) (σ 11) d (σ 0) P A E=A*d*u+E^6*v+A*E^3*z+A^2*E^2*t) ∨
    (p=1 ∧ final1 (σ 2) (σ 11) d P E=A*d*u+E^6*v)

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

