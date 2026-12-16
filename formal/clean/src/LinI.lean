import ErrorI
import DerivI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ScaleI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


variable {x y d z r : K}

theorem project (co : ConstantsIn O) (rz : Reduces O z n) (nn : n≠0) (np : n+1≠0)
    (L : Span O η (r^2) (lin z x y d)) (A : Span O η (r^2) (adv z x y d)) :
    Span O η (r^2) (2*z*x+3*d) ∧ Span O η (r^2) (z*y+3*d) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have mz := as_member rz
  have c192 : Reduces O 192 192 := by simpa only [map_ofNat] using co.specialize (192:ℂ)
  have c384 : Reduces O 384 384 := by simpa only [map_ofNat] using co.specialize (384:ℂ)
  have mf : f z∈O := by
    unfold f
    repeat' first | assumption | exact O.one_mem | exact O.zero_mem |
      (exact ofNat_mem O.toSubring _) | apply O.toSubring.mul_mem | apply O.toSubring.add_mem |
      apply O.toSubring.sub_mem | apply O.toSubring.neg_mem | apply O.toSubring.pow_mem
  have mj : j z∈O := by
    unfold j
    repeat' first | assumption | exact O.one_mem | exact O.zero_mem |
      (exact ofNat_mem O.toSubring _) | apply O.toSubring.mul_mem | apply O.toSubring.add_mem |
      apply O.toSubring.sub_mem | apply O.toSubring.neg_mem | apply O.toSubring.pow_mem
  have mu : u2 z∈O := by
    unfold u2
    repeat' first | assumption | exact O.one_mem | exact O.zero_mem |
      (exact ofNat_mem O.toSubring _) | apply O.toSubring.mul_mem | apply O.toSubring.add_mem |
      apply O.toSubring.sub_mem | apply O.toSubring.neg_mem | apply O.toSubring.pow_mem
  have mv : v2 z∈O := by
    unfold v2
    repeat' first | assumption | exact O.one_mem | exact O.zero_mem |
      (exact ofNat_mem O.toSubring _) | apply O.toSubring.mul_mem | apply O.toSubring.add_mem |
      apply O.toSubring.sub_mem | apply O.toSubring.neg_mem | apply O.toSubring.pow_mem
  have h1 := (L.mul mv).minus (A.mul mj)
  have h2 := (A.mul mf).minus (L.mul mu)
  rw [mul_comm (lin ..),mul_comm (adv ..),lin_id] at h1
  rw [mul_comm (lin ..),mul_comm (adv ..),adv_id] at h2
  exact ⟨h1.kill ((c192.mul (rz.pow 2)).mul (rz.add (Reduces.one O)))
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nn)) np),
    h2.kill ((c384.mul (rz.pow 2)).mul (rz.add (Reduces.one O)))
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nn)) np)⟩

theorem first (co : ConstantsIn O) (g : Tangent69 h O η)
    (mx : x∈intrinsic h) (my : y∈intrinsic h) (md : d∈intrinsic h) (mz : z∈intrinsic h)
    (ix : x∈O) (iy : y∈O) (rz : Reduces O z n) (nn : n≠0) (np : n+1≠0)
    (rx : x/r∈O) (ry : y/r∈O) (rd : d/r∈O) (nr : r≠0)
    (dx : η*δ x=y) (de : η*δ d=(2-z)*(d+4*z)-4*(η*δ z))
    (hm : eqM2g (x-2) z (d+4*z) (η*δ z)/η∈O)
    (hq : eqQ2g (x-2) z (d+4*z) y (η*δ y)/η∈O)
    (hb : eqB2g (x-2) z (d+4*z) y/η∈O) :
    Span O η (r^2) (2*z*x+3*d) ∧ Span O η (r^2) (z*y+3*d) := by
  have iz := as_member rz
  have L := berr g.ne ix iy iz rx ry rd nr hb
  have Q := qerr co g.ne ix iy iz rx ry rd nr hq
  obtain ⟨dd,dz⟩ := merr co g.ne ix rx rd nr hm de
  have der := L.der g (mem_lin mx my md mz)
  have diff : Span O η (r^2) (η*δ (lin z x y d) - adv z x y d) := by
    rw [lin_der dx,differentiate]
    refine Span.minus (Span.plus (Span.plus ((dz x ix rx).mul ?_) ((dz y iy ry).mul ?_))
      (Q.mul ?_)) (dd.mul (ofNat_mem O.toSubring 72))
    all_goals try unfold j
    all_goals repeat' first | assumption | exact O.one_mem | exact O.zero_mem |
      (exact ofNat_mem O.toSubring _) | apply O.toSubring.mul_mem | apply O.toSubring.add_mem |
      apply O.toSubring.sub_mem | apply O.toSubring.neg_mem | apply O.toSubring.pow_mem
  have A := der.minus diff
  rw [sub_sub_cancel] at A
  exact project co rz nn np L A

end QSR.Integration.Ord.AxisField.Lower.ScaleI
