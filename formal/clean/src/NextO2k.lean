import Tick2k
import Linear2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 170000
attribute [local instance] czW1f

variable {Ω : Set V} {B₁ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₁ Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R p t w A J X Y B Dx Dy DDy W1 : K}
variable {p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ : ResidueField O}
variable (c : Dynamics2k h O η R p t w A J X Y B Dx Dy DDy W1 p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀)

include c in
theorem nextO2k
    (rp : Reduces O (R*R*(rowP2k p t w A J X Y B η Dx Dy DDy)) (-32*Y₀^2)) (rh : Reduces O (R*R*(rowH2k p t w A J X Y B η Dx Dy DDy)) (-8*B₀*X₀ - 24*B₀*Y₀*p₀ + 96*X₀*Y₀ + 160*Y₀^2*p₀ - 64*Y₀^2))
    (rg : Reduces O (R*R*(rowG2k p t w A J X Y B η Dx Dy DDy)) (12*B₀*X₀*p₀ - 4*B₀*X₀ + 18*B₀*Y₀*p₀^2 + 144*B₀*Y₀*p₀ - 24*B₀*Y₀ - 48*X₀^2 - 96*X₀*Y₀*p₀ - 320*X₀*Y₀ - 96*Y₀^2*p₀^2 - 984*Y₀^2*p₀ - 392*Y₀^2)) (rx : Reduces O (R*R*(64*(Dx-dx2k p t w A X Y B η))) (16*B₀*X₀ - 128*X₀*Y₀)) :
    Reduces O (R*R*(obs2k p t w A J X Y B η)) (12*B₀*X₀*p₀ + 12*B₀*X₀ - 12*B₀*Y₀*p₀ - 24*B₀*Y₀ - 48*X₀^2 - 72*X₀*Y₀*p₀ - 240*X₀*Y₀ + 48*Y₀^2*p₀ + 96*Y₀^2) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have num (i : ℕ) : Reduces O (i:K) i := by simpa only [map_natCast] using c.co.specialize (i:ℂ)
  have d := ((rg.add (((((num 3).mul c.rp).add (num 26)).div (num 4) (by norm_num)).mul rh)).sub (((((num 3).mul c.rp).neg.add (num 34).neg).div (num 8) (by norm_num)).mul rx)).sub (((((num 3).mul (c.rp.mul c.rp)).neg.add (((num 5).mul c.rp).add (num 113))).div (num 4) (by norm_num)).mul rp)
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  unfold rowP2k rowH2k rowG2k dx2k at d
  unfold obs2k
  convert d using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
