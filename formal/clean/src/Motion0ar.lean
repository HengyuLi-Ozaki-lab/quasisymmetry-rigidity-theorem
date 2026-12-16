import JetGu
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGu
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x PackT HarmonicGt
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 240000000
set_option maxRecDepth 170000
attribute [local instance] czW1f

structure Moving (D : Derivation ℂ K K) (N A L T J M x s : K) : Prop where
  dn : D N=0
  da : D A=0
  dl : D L=0
  dt : D T=0
  dj : D J=0
  dm : D M=0
  dx : D x=N*s
  ds : D s=N*M*wave T x
  sq : s^2=M*cap T J x

variable {d : Derivation ℂ K K} {N A L T J M x s : K}
variable (c : Moving d N A L T J M x s)
include c

theorem Moving.v : d (quad T J x)=N*s*slope T x := by
  simp only [quad,slope,pow_two,map_add,map_sub,Derivation.leibniz,smul_eq_mul,
    c.dt,c.dj,c.dx,show d 2=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast d 2]
  ring

theorem Moving.w : d (wave T x)= -(N*s) := by
  simp only [wave,map_sub,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,
    c.dt,c.dx,show d 2=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast d 2]
  ring

theorem Moving.m : d (slope T x)=2*N*s := by
  simp only [slope,map_add,Derivation.leibniz,smul_eq_mul,
    c.dt,c.dx,show d 2=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast d 2]
  ring

theorem Moving.z : d (cap T J x)=2*N*s*wave T x := by
  simp only [cap,wave,pow_two,map_neg,map_add,map_sub,Derivation.leibniz,smul_eq_mul,
    Derivation.map_one_eq_zero,c.dt,c.dj,c.dx,
    show d 2=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast d 2,
    show d 4=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast d 4]
  ring

theorem Moving.dV : d (vel1 N T J x)=N*s*velD N T J x := by
  simp only [vel1,velD,vel0,map_neg,map_add,map_sub,Derivation.leibniz,smul_eq_mul,
    c.dt,c.dn,c.dx,c.z,c.v,c.m,c.w]
  ring

theorem Moving.dB : d (base N L A T J x)=N*s*baseD N A T x := by
  simp only [base,baseD,map_neg,map_add,map_sub,Derivation.leibniz,smul_eq_mul,
    Derivation.map_one_eq_zero,c.dt,c.dn,c.dx,c.z,c.w,c.dl,c.dj,c.da,
    div_eq_mul_inv,Derivation.leibniz_inv,
    show d 2=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast d 2,
    show d 4=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast d 4]
  ring

theorem Moving.dB' : d (baseD N A T x)=N*s*(N*A) := by
  simp only [baseD,map_neg,map_add,map_sub,Derivation.leibniz,smul_eq_mul,
    c.dn,c.dx,c.w,c.da,div_eq_mul_inv,Derivation.leibniz_inv,
    show d 2=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast d 2,
    show d 3=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast d 3,
    show d 4=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast d 4]
  ring

theorem Moving.dT : d (tau0 N L A T J x)=N*s*tau1 N L A T J x := by
  simp only [tau0,tau1,map_neg,map_add,map_sub,Derivation.leibniz,smul_eq_mul,
    c.dt,c.dn,c.dx,c.z,c.v,c.dB,c.da,div_eq_mul_inv,Derivation.leibniz_inv,
    show d 2=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast d 2]
  ring

theorem Moving.dT' : d (tau1 N L A T J x)=N*s*tau2 N L A T J x := by
  simp only [tau1,tau2,map_neg,map_add,map_sub,Derivation.leibniz,smul_eq_mul,
    c.dt,c.dn,c.dx,c.z,c.v,c.m,c.w,c.dB,c.dB',c.da,div_eq_mul_inv,Derivation.leibniz_inv,
    show d 2=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast d 2]
  ring

theorem Moving.dR : d (rot1 N L A T J x)=N*s*rotD N L A T J x := by
  simp only [rot1,rotD,map_sub,Derivation.leibniz,smul_eq_mul,c.dn,c.dT,c.dT',c.v,c.m]
  ring

end QSR.Integration.Ord.AxisField.Lower.HarmonicGu
