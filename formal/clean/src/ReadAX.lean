import GradientAX
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.DiffAX
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL JointAR RawAP StationAV


theorem read_gradM {z T W L dz dt dw dl : K} {z₀ T₀ W₀ L₀ dz₀ dt₀ dw₀ dl₀ : ResidueField O} 
    (hz : Reduces O z z₀)
    (hT : Reduces O T T₀)
    (hW : Reduces O W W₀)
    (hL : Reduces O L L₀)
    (hdz : Reduces O dz dz₀)
    (hdt : Reduces O dt dt₀)
    (hdw : Reduces O dw dw₀)
    (hdl : Reduces O dl dl₀) :
    Reduces O (gradM z T W L dz dt dw dl) (gradM z₀ T₀ W₀ L₀ dz₀ dt₀ dw₀ dl₀) := by
  
  unfold gradM
  simpa only [Nat.cast_ofNat] using
    (((((((num O 128).neg).mul ((hdl.mul hz).add (hL.mul hdz))).sub (hdt.mul (hz.add (num O 6)))).sub (hT.mul hdz)).add (hdw.mul (((num O 10).mul hz).sub (num O 20)))).add (((num O 10).mul hW).mul hdz))

theorem read_gradG {z T W R dz dt dw dr dl : K} {z₀ T₀ W₀ R₀ dz₀ dt₀ dw₀ dr₀ dl₀ : ResidueField O} (co : ConstantsIn O) (nz : z₀≠0)
    (hz : Reduces O z z₀)
    (hT : Reduces O T T₀)
    (hW : Reduces O W W₀)
    (hR : Reduces O R R₀)
    (hdz : Reduces O dz dz₀)
    (hdt : Reduces O dt dt₀)
    (hdw : Reduces O dw dw₀)
    (hdr : Reduces O dr dr₀)
    (hdl : Reduces O dl dl₀) :
    Reduces O (gradG z T W R dz dt dw dr dl) (gradG z₀ T₀ W₀ R₀ dz₀ dt₀ dw₀ dr₀ dl₀) := by
  letI : CharZero (ResidueField O) := co.characteristic
  unfold gradG
  simpa only [Nat.cast_ofNat] using
    (((((((((num O 48).mul hdl).sub hdt).sub ((num O 13).mul hdw)).add (((((num O 5).neg).mul hdt).add ((num O 30).mul hdw)).div hz nz)).sub ((((((num O 5).neg).mul hT).add ((num O 30).mul hW)).mul hdz).div (hz.pow 2) (pow_ne_zero _ nz))).sub (((num O 4).mul hdt).div (hz.pow 2) (pow_ne_zero _ nz))).add ((((num O 8).mul hT).mul hdz).div (hz.pow 3) (pow_ne_zero _ nz))).add ((num O 12).mul ((hdz.mul hR).add (hz.mul hdr))))

theorem read_slopeX {z T W R dz dt dw dr dl : K} {z₀ T₀ W₀ R₀ dz₀ dt₀ dw₀ dr₀ dl₀ : ResidueField O} (co : ConstantsIn O) (nz : z₀≠0)
    (hz : Reduces O z z₀)
    (hT : Reduces O T T₀)
    (hW : Reduces O W W₀)
    (hR : Reduces O R R₀)
    (hdz : Reduces O dz dz₀)
    (hdt : Reduces O dt dt₀)
    (hdw : Reduces O dw dw₀)
    (hdr : Reduces O dr dr₀)
    (hdl : Reduces O dl dl₀) :
    Reduces O (slopeX z T W R dz dt dw dr dl) (slopeX z₀ T₀ W₀ R₀ dz₀ dt₀ dw₀ dr₀ dl₀) := by
  letI : CharZero (ResidueField O) := co.characteristic
  unfold slopeX
  simpa only [Nat.cast_ofNat] using
    (((((((((((num O 48).neg).mul hdl).sub hdt).add ((num O 13).mul hdw)).add ((((num O 3).mul hdt).sub ((num O 30).mul hdw)).div hz nz)).sub (((((num O 3).mul hT).sub ((num O 30).mul hW)).mul hdz).div (hz.pow 2) (pow_ne_zero _ nz))).add (((num O 4).mul hdt).div (hz.pow 2) (pow_ne_zero _ nz))).sub ((((num O 8).mul hT).mul hdz).div (hz.pow 3) (pow_ne_zero _ nz))).div (num O 2) (by norm_num)).sub ((num O 6).mul ((hdz.mul hR).add (hz.mul hdr))))

end QSR.Integration.Ord.AxisField.Lower.DiffAX
