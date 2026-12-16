import SlopeN1q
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

variable {b x C : K}
theorem secondN1q (g : MovingW0j h O e 1)
    (mb : b∈intrinsic h) (mx : x∈intrinsic h)
    (_sb : Reduces O b 0) (sx : Reduces O x 0) (_db : e*δ b=(8-2*b)*x)
    (mc : C∈O)
    (eq : e*δ (b+8*x)+2*(b+8*x)+4*b*x+24*x^2+
      e*W h*(4*x-8*(e*δ x)-16*x^2+6*b)=e^2*C)
    (be : b/e∈O) (xe : x/e∈O) : (b+8*x)/e^2∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have ne := g.ne
  let z := b+8*x
  have mz : z∈intrinsic h := add_mem mb (mul_mem (natCast_mem (intrinsic h) 8) mx)
  obtain ⟨s,rx⟩ : ∃ s, Reduces O (x/e) s := ⟨_,Reduces.self (⟨_,xe⟩:O)⟩
  have dx := scaledN1q g g.me ne (ratesN1q g).1 mx rx
  have nn (n : ℕ) : (n:K)∈O := natCast_mem O.toSubring n
  have c4 : (4:K)∈O := nn 4
  have c8 : (8:K)∈O := nn 8
  have c6 : (6:K)∈O := nn 6
  have c16 : (16:K)∈O := nn 16
  have c24 : (24:K)∈O := nn 24
  have k₁ := O.toSubring.mul_mem (O.toSubring.mul_mem c4 be) xe
  have k₂ := O.toSubring.mul_mem c24 (O.pow_mem xe 2)
  have k₃ := O.toSubring.mul_mem g.iw (O.toSubring.add_mem (O.toSubring.sub_mem
    (O.toSubring.sub_mem (O.toSubring.mul_mem c4 xe) (O.toSubring.mul_mem c8 (as_member dx)))
    (O.toSubring.mul_mem c16 (O.toSubring.mul_mem (as_member sx) xe))) (O.toSubring.mul_mem c6 be))
  have prod : (e*δ z+2*z)/e^2∈O := by
    convert O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem mc k₁) k₂) k₃ using 1
    unfold z
    field_simp
    rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at eq
    linear_combination e^5*eq
  apply Classical.byContradiction
  intro bad
  have nz : z≠0 := by intro a; change z/e^2∉O at bad;rw [a,zero_div] at bad;exact bad O.zero_mem
  obtain ⟨c,t,_,s⟩ := pole_inverse bad
  have se : Reduces O (e^2/z) 0 := by rw [←inv_div];exact ⟨c,eq_inv_of_mul_eq_one_left t,s⟩
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have lv : Reduces O (e*δ z/z) (-2) := by
    have dv := (smulW1f se prod).sub two
    rw [zero_sub] at dv
    convert dv using 1
    field_simp
    ring
  exact bad (rateN1q g (pow_mem g.me 2) (pow_ne_zero 2 ne) mz (ratesN1q g).2 lv)

end QSR.Integration.Ord.AxisField.Lower
