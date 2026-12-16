import NearAO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OrderAO
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}

variable {n : ResidueField O} {a b f j F J z : K}

theorem pair (co : ConstantsIn O) (nz : n≠0) (rz : Reduces O z n)
    (rf : Reduces O f (-8*n^2-96*n+96))
    (rj : Reduces O j (4*n^2+24*n-48))
    (rF : Reduces O F (-18432*n^2+(-2048*n^3+18432*n)))
    (rJ : Reduces O J (-9216*n+(1024*n^3+4608*n^2)))
    (s : (a*f+b*j)/η^2∈O)
    (t : 2*z^2*((a*F+b*J)/η^2)∈O) :
    a/η^2∈O ∧ b/η^2∈O := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa using num O 2
  have d := two.mul (rz.pow 2)
  have q := O.toSubring.mul_mem (as_member (d.inv (mul_ne_zero (by norm_num) (pow_ne_zero _ nz)))) t
  rw [inv_mul_cancel_left₀ (d.nonzero (mul_ne_zero (by norm_num) (pow_ne_zero _ nz)))] at q
  have det : Reduces O (f*J-j*F) (-12288*n^4) := by
    convert (rf.mul rJ).sub (rj.mul rF) using 1
    ring
  have nd : -12288*n^4≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nz)
  have get {v : K} (e : v*(f*J-j*F)∈O) : v∈O := by
    have k := O.toSubring.mul_mem e (as_member (det.inv nd))
    rwa [mul_assoc,mul_inv_cancel₀ (det.nonzero nd),mul_one] at k
  constructor
  · apply get
    convert O.toSubring.sub_mem (O.toSubring.mul_mem s (as_member rJ)) (O.toSubring.mul_mem q (as_member rj)) using 1
    ring
  · apply get
    convert O.toSubring.sub_mem (O.toSubring.mul_mem q (as_member rf)) (O.toSubring.mul_mem s (as_member rF)) using 1
    ring

end QSR.Integration.Ord.AxisField.Lower.OrderAO
