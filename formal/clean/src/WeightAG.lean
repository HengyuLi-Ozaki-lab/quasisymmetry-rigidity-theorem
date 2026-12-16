import PivotAG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAG
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


variable {A R x y E H : K}

theorem rescale (na : A≠0) (a : A/R∈O) {f : K} (z : Tiny134 O A f) :
    Tiny134 O R f := by
  unfold Tiny134
  have u := (Reduces.self (⟨_,a⟩:O)).mul z
  dsimp only at u
  rwa [mul_zero,div_mul_div_comm,mul_comm R A,mul_div_mul_left _ _ na] at u

theorem weighted (a : A/R∈O) (z : Reduces O x 0) :
    Tiny134 O R (A*x) := by
  unfold Tiny134
  rw [←div_mul_eq_mul_div]
  simpa only [mul_zero] using (Reduces.self (⟨_,a⟩:O)).mul z

noncomputable def hcoef (H x E : K) :=
  H*(2*x^2-2*x)-3*E*x^2+2*E*x-32*x^2+144*x
noncomputable def ycoef (H x E y : K) :=
  32*y+2*H^2-3*H*E-16*H+E^2-4*E*x+24*E+64*x^2-160*x

theorem hcoef0 (h : Reduces O H 0) (a : Reduces O x 0) (b : Reduces O E 0) :
    Reduces O (hcoef H x E) 0 := by
  unfold hcoef
  have i := CubicI.num O 2
  have j := ((((h.mul ((i.mul (a.pow 2)).sub (i.mul a))).sub
    (((CubicI.num O 3).mul b).mul (a.pow 2))).add ((i.mul b).mul a)).sub
    ((CubicI.num O 32).mul (a.pow 2))).add ((CubicI.num O 144).mul a)
  convert j using 1 <;> norm_num

theorem ycoef0 (h : Reduces O H 0) (a : Reduces O x 0) (b : Reduces O E 0)
    (c : Reduces O y 0) : Reduces O (ycoef H x E y) 0 := by
  unfold ycoef
  have i := ((((((((CubicI.num O 32).mul c).add ((CubicI.num O 2).mul (h.pow 2))).sub
    (((CubicI.num O 3).mul h).mul b)).sub ((CubicI.num O 16).mul h)).add (b.pow 2)).sub
    (((CubicI.num O 4).mul b).mul a)).add ((CubicI.num O 24).mul b)).add
    ((CubicI.num O 64).mul (a.pow 2))
  convert i.sub ((CubicI.num O 160).mul a) using 1 <;> norm_num

theorem bound (co : ConstantsIn O) (h : Reduces O H 0) (a : Reduces O x 0) (b : Reduces O E 0)
    (c : Reduces O y 0) (wH : H/R∈O) (w3 : x^3/R∈O) (wE : x*E/R∈O)
    (z : Tiny134 O R (eqB2g (x-2) ((E-H)/4) E (y+2*x))) :
    y/R∈O ∧ Tiny134 O R (4*y+6*H+x*E+4*x^3) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have v := ycoef0 h a b c
  have v1 : Reduces O (x*(E+32)) 0 := by
    convert a.mul (b.add (CubicI.num O 32)) using 1 <;> norm_num
  have v2 : Reduces O (32*x-4*E) 0 := by
    convert ((CubicI.num O 32).mul a).sub ((CubicI.num O 4).mul b) using 1 <;> norm_num
  have f := (((z.mul (show (4:K)∈O from natCast_mem O.toSubring 4)).sub (weighted wH (hcoef0 h a b))).sub
    (weighted wE v1)).sub (weighted w3 v2)
  have f1 : Tiny134 O R (y*(ycoef H x E y-192) - 288*H - 48*(x*E) - 192*x^3) := by
    convert f using 1
    unfold ycoef hcoef eqB2g
    ring
  have r : Reduces O (ycoef H x E y-192) (-192) := by
    convert v.sub (CubicI.num O 192) using 1 <;> norm_num
  have t : y/R∈O := by
    have l := as_member f1
    rw [sub_div,sub_div,sub_div,← div_mul_eq_mul_div,mul_div_assoc,mul_div_assoc (48:K),mul_div_assoc (192:K)] at l
    have k := O.toSubring.add_mem l (O.toSubring.mul_mem (natCast_mem O.toSubring 192) w3)
    rw [Nat.cast_ofNat,sub_add_cancel] at k
    have j := O.toSubring.add_mem k (O.toSubring.mul_mem (natCast_mem O.toSubring 48) wE)
    rw [Nat.cast_ofNat,sub_add_cancel] at j
    have m := O.toSubring.add_mem j (O.toSubring.mul_mem (natCast_mem O.toSubring 288) wH)
    rw [Nat.cast_ofNat,sub_add_cancel] at m
    have u := O.toSubring.mul_mem m (as_member (r.inv (by norm_num)))
    rwa [mul_inv_cancel_right₀ (r.nonzero (by norm_num))] at u
  refine ⟨t,cancelNat co 48 ?_⟩
  convert (weighted t v).sub f1 using 1
  ring

theorem slopeQ (co : ConstantsIn O) (h : Reduces O H 0) (a : Reduces O x 0) (b : Reduces O E 0)
    (wH : H/R∈O) (wE : x*E/R∈O) (wy : y/R∈O) {D : K}
    (z : Tiny134 O R (eqQ2g (x-2) ((E-H)/4) E (y+2*x) (D+2*(y+2*x)))) :
    Tiny134 O R (D-4*y+2*x^3) := by
  have v : Reduces O (2*x-2*x^2) 0 := by
    convert ((CubicI.num O 2).mul a).sub ((CubicI.num O 2).mul (a.pow 2)) using 1 <;> norm_num
  have l : Reduces O (E+16*x-2*H) 0 := by
    convert (b.add ((CubicI.num O 16).mul a)).sub ((CubicI.num O 2).mul h) using 1 <;> norm_num
  refine cancelNat co 4 ?_
  convert ((z.sub (weighted wH v)).sub (weighted wE a)).sub (weighted wy l) using 1
  unfold eqQ2g
  ring

theorem slopeH (co : ConstantsIn O) (h : Reduces O H 0) (a : Reduces O x 0) (b : Reduces O E 0)
    (wH : H/R∈O) {M : K}
    (z : Tiny134 O R (eqM2g (x-2) ((E-H)/4) E M)) :
    Tiny134 O R ((2-(E-H)/4)*E-4*M-4*H) := by
  have s : Reduces O (-(E-H)/4-x) 0 := by
    letI : CharZero (ResidueField O) := co.characteristic
    convert (((b.sub h).neg).div (CubicI.num O 4) (by norm_num)).sub a using 1 <;> norm_num
  convert (weighted wH s).sub z using 1
  unfold eqM2g
  ring

end QSR.Integration.Ord.AxisField.Lower.OriginAG
