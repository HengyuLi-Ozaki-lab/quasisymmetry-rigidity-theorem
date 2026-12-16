import GainW0p
import JetsW0o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {e : K}

theorem div8W0p (g : MovingW0j h O e 1) {v : K} (i : 8*v∈O) : v∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have eight : Reduces O 8 8 := by simpa only [map_ofNat] using g.co.specialize (8:ℂ)
  have t := (Reduces.one O).div eight (by norm_num)
  convert O.toSubring.mul_mem (as_member t) i using 1
  ring

theorem curveW0p (g : MovingW0j h O e 1)
    {b x y z : K} (ib : b∈O) (ix : x∈O) (iy : y∈O)
    (mb : b∈intrinsic h) (mx : x∈intrinsic h)
    (my : y∈intrinsic h) (mz : z∈intrinsic h)
    (reg : (b+8*x)/e∈O)
    (db : δ b=(b+8*x)/e-b*x)
    (fy : y=3*x+e*(x^2+δ x))
    (fz : z=2*y+6*x+e*(2*x*y+δ y)) :
    δ (3*b+2*y+z)∈O ∧ (8*(3*b+2*y+z)-6*b)/e∈O := by
  have ne := g.ne
  have num (n : ℕ) : (n:K)∈O := natCast_mem O.toSubring n
  have c2 : (2:K)∈O := num 2
  have c3 : (3:K)∈O := num 3
  have c6 : (6:K)∈O := num 6
  have c8 : (8:K)∈O := num 8
  have d2 : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have d3 : δ (3:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (3:ℂ)
  have d6 : δ (6:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (6:ℂ)
  have d8 : δ (8:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (8:ℂ)
  have bd : δ b∈O := db.symm ▸ O.toSubring.sub_mem reg (O.toSubring.mul_mem ib ix)
  have xd : δ x∈O := by
    have i := deltaW0p g (add_mem mb (mul_mem (natCast_mem (intrinsic h) 8) mx)) reg
    simp only [Nat.cast_ofNat,map_add,Derivation.leibniz,d8,smul_eq_mul,mul_zero,add_zero] at i
    apply div8W0p g
    simpa only [add_sub_cancel_left] using O.toSubring.sub_mem i bd
  have sy : (y-3*x)/e∈O := by
    rw [fy,add_sub_cancel_left,mul_div_cancel_left₀ _ ne]
    exact O.toSubring.add_mem (O.pow_mem ix 2) xd
  have yd : δ y∈O := by
    have i := deltaW0p g (sub_mem my (mul_mem (natCast_mem (intrinsic h) 3) mx)) sy
    simp only [Nat.cast_ofNat,map_sub,Derivation.leibniz,d3,smul_eq_mul,mul_zero,add_zero] at i
    simpa only [sub_add_cancel] using O.toSubring.add_mem i (O.toSubring.mul_mem c3 xd)
  have sz : (z-(2*y+6*x))/e∈O := by
    rw [fz,add_sub_cancel_left,mul_div_cancel_left₀ _ ne]
    exact O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem c2 ix) iy) yd
  have zd : δ z∈O := by
    have i := deltaW0p g (sub_mem mz (add_mem (mul_mem (natCast_mem (intrinsic h) 2) my)
      (mul_mem (natCast_mem (intrinsic h) 6) mx))) sz
    simp only [Nat.cast_ofNat,map_sub,map_add,Derivation.leibniz,d2,d6,smul_eq_mul,mul_zero,add_zero] at i
    simpa only [sub_add_cancel] using O.toSubring.add_mem i
      (O.toSubring.add_mem (O.toSubring.mul_mem c2 yd) (O.toSubring.mul_mem c6 xd))
  constructor
  · simp only [Nat.cast_ofNat,map_add,Derivation.leibniz,d2,d3,smul_eq_mul,mul_zero,add_zero]
    exact O.toSubring.add_mem (O.toSubring.add_mem
      (O.toSubring.mul_mem c3 bd) (O.toSubring.mul_mem c2 yd)) zd
  · have c18 : (18:K)∈O := num 18
    have c32 : (32:K)∈O := num 32
    convert O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.mul_mem c18 reg)
      (O.toSubring.mul_mem c32 sy)) (O.toSubring.mul_mem c8 sz) using 1
    ring

end QSR.Integration.Ord.AxisField.Lower
