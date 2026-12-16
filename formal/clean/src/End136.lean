import Tangent136
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000
variable {O : ValuationSubring K} {σ : ℕ → K}

theorem shift136 (c : Side136 O σ) {x : K} {b : ResidueField O}
    (rx : Reduces O (x/σ 13) b) (u : K) (hu : u ∈ O) :
    Tiny134 O (σ 1*σ 13^2) (σ 1*σ 1*σ 13*(u*x)) := by
  have rz := (qlift136 c u hu).mul rx
  rw [zero_mul] at rz
  unfold Tiny134
  convert rz using 1
  have ng := c.ng
  have nz := c.nz
  field_simp
  ring

theorem refine136 (co : ConstantsIn O) (c : Side136 O σ)
    (hb : Tiny134 O (σ 1*σ 13^2) (packB136.eval σ))
    (hx : Reduces O (X136.eval σ/σ 13) (-10))
    (hv : Reduces O (σ 14/σ 13) 10)
    (hu : Reduces O (σ 15/σ 13) 0) :
    Tiny134 O (σ 1*σ 13^2) (K136.eval σ) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have aux := (shift136 c hx _ (member131 c.mem bx136)).add
    ((shift136 c hv _ (member131 c.mem bv136)).add (shift136 c hu _ (member131 c.mem bu136)))
  rw [← mul_add,← mul_add] at aux
  change Tiny134 O (σ 1*σ 13^2)
    (σ 1*σ 1*σ 13*(combination136 bx136 bv136 bu136).eval σ) at aux
  change Tiny134 O (σ 1*σ 13^2) ((((3:ℤ):K)*q136.eval σ)*K136.eval σ +
    σ 1*σ 1*σ 13*(combination136 bx136 bv136 bu136).eval σ) at hb
  have t := hb.sub aux
  rw [add_sub_cancel_right] at t
  exact t.cancel ((coef136 co 3).mul (param136 co c)) (by norm_num)

theorem obstruction136 (co : ConstantsIn O) (c : Side136 O σ)
    (rx : Reduces O (σ 12) (-1/2)) (hx : Reduces O (X136.eval σ/σ 13) (-10))
    (hv : Reduces O (σ 14/σ 13) 10)
    (h : Tiny134 O (σ 1*σ 13^2) (σ 1*σ 13*term136.eval σ)) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  have a : Reduces O (rx136.eval σ) (-100) := by
    have r := ((coef136 co 120).mul rx).add (coef136 co (-40))
    have t := residue136 (x:=rx136.eval σ) r (c.sound testRX136)
    convert t using 1
    norm_num
  have b : Reduces O (rv136.eval σ) (-40) := by
    have r := ((coef136 co 256).mul rx).add (coef136 co 88)
    have t := residue136 (x:=rv136.eval σ) r (c.sound testRV136)
    convert t using 1
    norm_num
  have d : Reduces O (rz136.eval σ) 664 := by
    have r := ((coef136 co (-4096)).mul rx).add (coef136 co (-1384))
    have t := residue136 (x:=rz136.eval σ) r (c.sound testRZ136)
    convert t using 1
    norm_num
  unfold Tiny134 at h
  rw [pow_two,← mul_assoc (σ 1) (σ 13) (σ 13),
    mul_div_mul_left _ _ (mul_ne_zero c.ng c.nz)] at h
  change Reduces O ((rx136.eval σ*X136.eval σ +
    (rv136.eval σ*σ 14+rz136.eval σ*σ 13))/σ 13) 0 at h
  rw [add_div,add_div,mul_div_cancel_right₀ _ c.nz,mul_div_assoc,mul_div_assoc] at h
  have eq := ((a.mul hx).add ((b.mul hv).add d)).unique h
  norm_num at eq

end QSR.Integration.Ord.AxisField.Lower
