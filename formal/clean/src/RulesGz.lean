import LoRGz
import LoHGz
import LoJGz
import HiRGz
import HiHGz
import HiGGz
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FractionGz
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ FastGe FastGf PackT
open ReadingTi ReadingTi.Reader
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 980000000
set_option maxRecDepth 380000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {r : Remaining}
variable {s α : K} {D : Derivation ℂ K K} {q ν b g : ℂ}
variable {p : Reader h O s α D q ν b g}

variable {a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3 : ℂ}

theorem ruleLo (rows : FieldRows h r) (f : p.Chart r (assign a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3) lawLo)
    (ts : t^2=-1) (na : A≠0) : False := by
  have eR := readLoR rows f ts
  have eH := readLoH rows f ts
  have eJ := readLoJ rows f ts
  apply na
  apply sq_eq_zero_iff.mp
  linear_combination (99*eR-18*eH+eJ)/2800

theorem ruleHi (rows : FieldRows h r) (f : p.Chart r (assign a t w l Kc M N A m0 m1 m2 f0 f1 f2 f3) lawHi)
    (ts : t^2=-1/4) (na : A≠0) : False := by
  have eR := readHiR rows f ts
  have eH := readHiH rows f ts
  have eG := readHiG rows f ts
  apply na
  linear_combination -(eG+(19+12*l*w^2/a)*eH+(-144+45*l*w^2/a)*eR)/300

end QSR.Integration.Ord.AxisField.Lower.FractionGz
