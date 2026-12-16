import KillH2k
import NextX2k
import NextO2k
import NextR2k
import NextS2k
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
theorem impossible2k (np : p₀≠ -2) (ne : B₀-4*Y₀≠0)
    (rp : Reduces O (R*R*(rowP2k p t w A J X Y B η Dx Dy DDy)) (-32*Y₀^2)) (rh : Reduces O (R*R*(rowH2k p t w A J X Y B η Dx Dy DDy)) (-8*B₀*X₀ - 24*B₀*Y₀*p₀ + 96*X₀*Y₀ + 160*Y₀^2*p₀ - 64*Y₀^2))
    (rg : Reduces O (R*R*(rowG2k p t w A J X Y B η Dx Dy DDy)) (12*B₀*X₀*p₀ - 4*B₀*X₀ + 18*B₀*Y₀*p₀^2 + 144*B₀*Y₀*p₀ - 24*B₀*Y₀ - 48*X₀^2 - 96*X₀*Y₀*p₀ - 320*X₀*Y₀ - 96*Y₀^2*p₀^2 - 984*Y₀^2*p₀ - 392*Y₀^2)) : False := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have num (i : ℕ) : Reduces O (i:K) i := by simpa only [map_natCast] using c.co.specialize (i:ℂ)
  have x := nextX2k c rp rh
  have r := nextO2k c rp rh rg x
  have s := nextR2k c rp x r
  have u := nextS2k c rp x s
  have d := (((((((num 16).mul c.rp).mul (c.rp.mul c.rp)).add ((num 120).mul (c.rp.mul c.rp))).add (((num 96).mul c.rp).add (num 32))).mul r).add ((((num 9).mul (c.rp.mul c.rp)).add (((num 70).mul c.rp).add (num 32))).mul s)).add ((((num 1).mul c.rp).add (num 8)).mul u)
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  unfold obs2k rOne2k rTwo2k at d
  apply killH2k c np ne
  refine Reduces.unique (O:=O) (x:=0) ?_ (Reduces.zero O)
  convert d using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
