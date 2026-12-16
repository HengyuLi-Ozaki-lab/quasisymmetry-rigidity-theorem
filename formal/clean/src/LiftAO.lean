import PairAO
import SlopeAO
import FourthAO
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

open TestAL
variable {n t w l j₀ i : ResidueField O}
variable {p y z r T W L j H : K}
theorem lift (co : ConstantsIn O) (g : Tangent69 h O η)
    (rx : Reduces O (p+2) 0) (ry : Reduces O y 0) (rz : Reduces O z n) (rr : Reduces O r 0)
    (rt : Reduces O T t) (rw : Reduces O W w) (rl : Reduces O L l) (rj : Reduces O j j₀) (ri : Reduces O H i)
    (nn : n≠0) (mx : (p+2)/η∈O) (my : y/η∈O) (mr : r/η∈O)
    (hb : Near O η (eqB2g p z (4*z^2*r+4*z) y/η) (bu z T W L j))
    (hc : comb (p+2) y z r T W L j H η/η^2 ∈ O) :
    (p+2-px z r-η*ax z T W L j)/η^2 ∈ O ∧
    (y-py z r-η*ay z T W L j)/η^2 ∈ O := by
  letI : CharZero (ResidueField O) := co.characteristic
  have c := num O
  have two : Reduces O 2 2 := by simpa using c 2
  have main := (((c 4).neg.mul rj).sub ((c 48).mul rl))
  have last := ((c 4).mul rt).div (rz.pow 2) (pow_ne_zero 2 nn)
  have tail := (c 30).mul rw
  have hX' : Reduces O (ax z T W L j) (ax n t w l j₀) := by
    simpa only [Nat.cast_ofNat] using
      (((((main.sub rt).add ((c 13).mul rw)).add
        ((((c 3).mul rt).sub tail).div rz nn)).add last).div two (by norm_num))
  have hY' : Reduces O (ay z T W L j) (ay n t w l j₀) := by
    simpa only [Nat.cast_ofNat] using
      ((((main.sub ((c 3).mul rt)).add ((c 13).mul rw)).add ((rt.sub tail).div rz nn)).add last)

  let a := p+2-px z r-η*ax z T W L j
  let b := y-py z r-η*ay z T W L j
  have xp : Reduces O (px z r) 0 := by
    simpa only [Nat.cast_ofNat,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add,add_zero] using
      ((((c 6).neg.mul rz).mul rr).add (((c 24).mul rz).mul (rr.pow 2)))
  have yp : Reduces O (py z r) 0 := by
    simpa only [Nat.cast_ofNat,zero_pow (by decide : (2:ℕ)≠0),mul_zero,sub_zero] using
      ((((c 12).neg.mul rz).mul rr).sub ((((c 24).mul rz).mul (rz.sub two)).mul (rr.pow 2)))
  have ra : Reduces O a 0 := by simpa only [sub_zero,zero_mul] using (rx.sub xp).sub (g.tiny.mul hX')
  have rb : Reduces O b 0 := by simpa only [sub_zero,zero_mul] using (ry.sub yp).sub (g.tiny.mul hY')
  have hp : Near O η p (-2) := Near.ofErr g (as_member two.neg) (by rwa [sub_neg_eq_add])
  have nb := bTest g (as_member rz) (rz.nonzero nn) mr hp (Near.zeroOf g my) (as_member hX') (as_member hY') hb
  change obs z r a b/η^2∈O at nb
  rw [obs_eq] at nb
  have r₃ := scaled g mr
  have mb := O.toSubring.sub_mem nb (O.toSubring.mul_mem r₃ (as_member (obsL_read rz rr ra rb)))
  have b₀ : (a*obsF z r a b+b*obsJ z r a b)/η^2∈O := by
    convert mb using 1
    ring
  have ff := facX_read rx ry rz rr rt rw rl rj ri
  have fj := facY_read rx ry rz rr rt rw rl rj ri
  have mc := fourth (as_member rz) (rz.nonzero nn) g.ne mx my mr r₃
    (as_member (facC_read rx ry rz rr rt rw rl rj ri))
    (as_member (quaX_read rx ry rz rr rt rw rl rj ri))
    (as_member (quaY_read rx ry rz rr rt rw rl rj ri))
    (as_member (quaR_read rx ry rz rr rt rw rl rj ri)) hc
  exact OrderAO.pair co nn rz (obsF_read rz rr ra rb) (obsJ_read rz rr ra rb) ff fj b₀ mc

end QSR.Integration.Ord.AxisField.Lower.OrderAO
