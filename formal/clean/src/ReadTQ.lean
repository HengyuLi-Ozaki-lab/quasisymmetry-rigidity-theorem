import FeedTQ
import ExactRTQ
import ExactHTQ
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
namespace CommonTQ
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL Normal0as
open Scale0at (deriv)
variable {r : Remaining}
variable {s z : K} {j : ℕ} {d A B₀ C V₀ : ResidueField O}

open CommonTF (coeff frame_x)
open FastGe
variable {χ t v y : ResidueField O} {E x : K}
variable {p : Issue h O E j z d}

theorem Run.readR (g : Run p χ t A B₀ C) (nc : χ≠0) (r : Remaining) (rows : FieldRows h r) :
    stepR (putConstant p.co ((m.a):ℂ)) (putConstant p.co ((m.b):ℂ)) (putConstant p.co ((m.lam):ℂ)) (putConstant p.co ((r.p₂ 0):ℂ)) (putConstant p.co ((r.p₂ 1):ℂ)) (putConstant p.co ((r.p₂ 2):ℂ)) χ t d A B₀ C 0=0 := by

  letI : CharZero (ResidueField O) := p.co.characteristic
  have e0 : (E^2*k h^2)^3*mainR.read (inputs h r E)+(inputs h r E 0)^4*tailR.read (inputs h r E)=0 := by
    exact actualR r rows E
  have ini : inputs h r E 0=E := by
    change E^1*↑(1:ℕ)=E
    rw [pow_one,Nat.cast_one,mul_one]
  rw [ini] at e0
  have z0 := Witness.infer (symbols_ne (panel p) r 0 χ t A B₀ C)
    (Witness.eval _ feed (g.transfer r) mainR) rateR readR_ok
    (g.uu.pow p 3) (pow_ne_zero 3 nc)
    (Witness.eval _ feed (g.transfer r) tailR) (by decide : 0<4) e0
  change ((((((((((((((((((((((4:ℕ):ResidueField O) * A) * (putConstant p.co ((m.a):ℂ))) * (χ ^ 2)) * d) + (((((8:ℕ):ResidueField O) * A) * (putConstant p.co ((m.a):ℂ))) * (χ ^ 2))) - ((((((32:ℕ):ResidueField O) * A) * (putConstant p.co ((m.a):ℂ))) * χ) * (d ^ 2))) + ((((((16:ℕ):ResidueField O) * A) * (putConstant p.co ((m.a):ℂ))) * χ) * d)) + ((((((40:ℕ):ResidueField O) * A) * (putConstant p.co ((m.a):ℂ))) * χ) * (t ^ 2))) + (((((320:ℕ):ResidueField O) * A) * (putConstant p.co ((m.a):ℂ))) * χ)) + (((((((2:ℕ):ResidueField O) * B₀) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((m.b):ℂ))) * χ) * (putConstant p.co ((m.lam):ℂ)))) - ((((((8:ℕ):ResidueField O) * B₀) * (putConstant p.co ((m.a):ℂ))) * χ) * (putConstant p.co ((r.p₂ 0):ℂ)))) - (((((24:ℕ):ResidueField O) * B₀) * (putConstant p.co ((m.a):ℂ))) * χ)) - (((((40:ℕ):ResidueField O) * B₀) * (putConstant p.co ((m.a):ℂ))) * (t ^ 2))) - ((((160:ℕ):ResidueField O) * B₀) * (putConstant p.co ((m.a):ℂ)))) + ((((((4:ℕ):ResidueField O) * B₀) * (putConstant p.co ((m.b):ℂ))) * χ) * (putConstant p.co ((r.p₂ 2):ℂ)))) + (((((((16:ℕ):ResidueField O) * C) * (putConstant p.co ((m.a):ℂ))) * χ) * (d ^ 2)) * t)) - (((((((8:ℕ):ResidueField O) * C) * (putConstant p.co ((m.a):ℂ))) * χ) * d) * t)) - ((((((80:ℕ):ResidueField O) * C) * (putConstant p.co ((m.a):ℂ))) * χ) * t)) - (((((((6:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((m.b):ℂ))) * (χ ^ 2)) * (0:ResidueField O)) * (putConstant p.co ((r.p₂ 1):ℂ)))) + (((((((36:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * χ) * (0:ResidueField O)) * (putConstant p.co ((m.lam):ℂ))) * t))=0 at z0
  unfold CommonTL.stepR
  simpa only [Nat.cast_ofNat,Nat.cast_one] using z0

theorem Run.readH (g : Run p χ t A B₀ C) (nc : χ≠0) (r : Remaining) (rows : FieldRows h r) :
    stepH (putConstant p.co ((m.a):ℂ)) (putConstant p.co ((m.b):ℂ)) (putConstant p.co ((m.lam):ℂ)) (putConstant p.co ((r.K₀):ℂ)) (putConstant p.co ((r.p₂ 0):ℂ)) (putConstant p.co ((r.p₂ 1):ℂ)) (putConstant p.co ((r.p₂ 2):ℂ)) (putConstant p.co ((r.m₂ 2):ℂ)) (putConstant p.co ((r.f₃ 2):ℂ)) χ t d A B₀ C 0=0 := by

  letI : CharZero (ResidueField O) := p.co.characteristic
  have e0 : ((3:ℕ):K)*(E^2*k h^2)^5*mainH.read (inputs h r E)+(inputs h r E 0)^3*tailH.read (inputs h r E)=0 := by
    rw [mul_assoc ((3:ℕ):K)]
    exact actualH r rows E
  have ini : inputs h r E 0=E := by
    change E^1*↑(1:ℕ)=E
    rw [pow_one,Nat.cast_one,mul_one]
  rw [ini] at e0
  have z0 := Witness.infer (symbols_ne (panel p) r 0 χ t A B₀ C)
    (Witness.eval _ feed (g.transfer r) mainH) rateH readH_ok
    ((p.num 3).mul (g.uu.pow p 5) p) (mul_ne_zero (by norm_num) (pow_ne_zero 5 nc))
    (Witness.eval _ feed (g.transfer r) tailH) (by decide : 0<3) e0
  change ((((((((((((((((((((((((((((((((((((((8:ℕ):ResidueField O) * A) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ) * d) * t) - ((((((128:ℕ):ResidueField O) * A) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ) * t)) + ((((((16:ℕ):ResidueField O) * A) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (d ^ 3)) * t)) - ((((((152:ℕ):ResidueField O) * A) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (d ^ 2)) * t)) + ((((((480:ℕ):ResidueField O) * A) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * d) * t)) - (((((80:ℕ):ResidueField O) * A) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (t ^ 3))) - (((((64:ℕ):ResidueField O) * A) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * t)) + (((((116:ℕ):ResidueField O) * B₀) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * t)) - ((((((4:ℕ):ResidueField O) * C) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ) * (d ^ 2))) + (((((116:ℕ):ResidueField O) * C) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ)) + (((((32:ℕ):ResidueField O) * C) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (d ^ 3))) - ((((((32:ℕ):ResidueField O) * C) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (d ^ 2)) * (t ^ 2))) - (((((432:ℕ):ResidueField O) * C) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (d ^ 2))) + ((((((120:ℕ):ResidueField O) * C) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * d) * (t ^ 2))) + (((((1440:ℕ):ResidueField O) * C) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * d)) - (((((192:ℕ):ResidueField O) * C) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (t ^ 2))) - ((((256:ℕ):ResidueField O) * C) * ((putConstant p.co ((m.a):ℂ)) ^ 2))) - ((((putConstant p.co ((r.K₀):ℂ)) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ) * (0:ResidueField O))) - (((((((2:ℕ):ResidueField O) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (putConstant p.co ((m.b):ℂ))) * χ) * (0:ResidueField O)) * ((putConstant p.co ((m.lam):ℂ)) ^ 2))) + (((((((10:ℕ):ResidueField O) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ) * (0:ResidueField O)) * (putConstant p.co ((m.lam):ℂ))) * (putConstant p.co ((r.p₂ 0):ℂ)))) - ((((((47:ℕ):ResidueField O) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ) * (0:ResidueField O)) * (putConstant p.co ((m.lam):ℂ)))) + ((((((48:ℕ):ResidueField O) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (0:ResidueField O)) * (putConstant p.co ((m.lam):ℂ))) * (t ^ 2))) - (((((408:ℕ):ResidueField O) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (0:ResidueField O)) * (putConstant p.co ((m.lam):ℂ)))) - ((((((((4:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((m.b):ℂ))) * χ) * (0:ResidueField O)) * (putConstant p.co ((m.lam):ℂ))) * (putConstant p.co ((r.p₂ 2):ℂ)))) + ((((((8:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * χ) * (putConstant p.co ((r.f₃ 2):ℂ))) * (0:ResidueField O))) - ((((((32:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * χ) * (0:ResidueField O)) * (putConstant p.co ((r.m₂ 2):ℂ)))) - (((((((12:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * χ) * (0:ResidueField O)) * (putConstant p.co ((r.p₂ 0):ℂ))) * (putConstant p.co ((r.p₂ 2):ℂ)))) - ((((putConstant p.co ((m.a):ℂ)) * χ) * (0:ResidueField O)) * ((putConstant p.co ((r.p₂ 1):ℂ)) ^ 2))) - ((((((28:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * χ) * (0:ResidueField O)) * (putConstant p.co ((r.p₂ 2):ℂ)))) - ((((((40:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * (0:ResidueField O)) * (putConstant p.co ((r.p₂ 2):ℂ))) * (t ^ 2))) - (((((160:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * (0:ResidueField O)) * (putConstant p.co ((r.p₂ 2):ℂ)))) + ((((((8:ℕ):ResidueField O) * (putConstant p.co ((m.b):ℂ))) * χ) * (0:ResidueField O)) * ((putConstant p.co ((r.p₂ 2):ℂ)) ^ 2)))=0 at z0
  unfold CommonTL.stepH
  simpa only [Nat.cast_ofNat,Nat.cast_one] using z0

end CommonTQ
end QSR.Integration.Ord.AxisField.Lower
