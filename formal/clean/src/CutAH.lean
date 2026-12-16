import LiftAH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShiftedAH
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


open CubicI
variable {a b r z x y N : K} {A U C L₀ J : ResidueField O}

def Lift (O : ValuationSubring K) (η z d x y : K) (n t w L₀ J : ResidueField O) : Prop :=
  let r := d/(4*z^2)
  Reduces O ((x-px z r)/η) (ax n t w L₀ J) ∧ Reduces O ((y-py z r)/η) (ay n t w L₀ J) ∧
    Reduces O (r^3/η) 0 ∧ Reduces O (d^3/η) 0

theorem cut {d : K} (co : ConstantsIn O) (g : Tangent69 h O η)
    (mx : x∈intrinsic h) (my : y∈intrinsic h) (md : d∈intrinsic h) (mz : z∈intrinsic h)
    (sx : Reduces O x 0) (sy : Reduces O y 0) (sd : Reduces O d 0)
    (rz : Reduces O z n) (nn : n≠0) (dz : Pair74 h O η 1 n (n*(2-n)))
    (dx : η*δ x=y) (de : η*δ d=(2-z)*(d+4*z)-4*(η*δ z))

    (dt : Pair74 h O η 1 t (4*t)) (dw : Pair74 h O η 1 w 0)
    (dl : Pair74 h O η 1 L₀ (-8*L₀)) (dj : Pair74 h O η 1 J 0)
    (pe : Pair74 h O η η⁻¹ 1 2)
    (hm : Reduces O (eqM2g (x-2) z (d+4*z) (η*δ z)/η) (mu n t w L₀))
    (hq : Reduces O (eqQ2g (x-2) z (d+4*z) y (η*δ y)/η) (qu n t))
    (hl : Reduces O (eqB2g (x-2) z (d+4*z) y/η) (bu n t w L₀ J))
    (est : Estimate O η z d x y) : Lift O η z d x y n t w L₀ J := by
  letI : CharZero (ResidueField O) := co.characteristic
  let r := d/(4*z^2)
  let a := x-px z r
  let b := y-py z r
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have den := four.mul (rz.pow 2)
  have nz : 4*n^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nn)
  have dr : 4*z^2*r=d := mul_div_cancel₀ _ (den.nonzero nz)
  have rr : Reduces O r 0 := by simpa only [zero_div] using sd.div den nz
  have mr : r∈intrinsic h := div_mem md (mul_mem (ofNat_mem _ 4) (pow_mem mz _))
  have ma : a∈intrinsic h := sub_mem mx
    (add_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 6)) mz) mr)
      (mul_mem (mul_mem (ofNat_mem _ 24) mz) (pow_mem mr 2)))
  have mb : b∈intrinsic h := sub_mem my
    (sub_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 12)) mz) mr)
      (mul_mem (mul_mem (mul_mem (ofNat_mem _ 24) mz)
        (sub_mem mz (ofNat_mem _ 2))) (pow_mem mr 2)))
  have ra : Reduces O a 0 := by
    simpa [a,px] using sx.sub (((((num O 6).neg).mul rz).mul rr).add
      (((num O 24).mul rz).mul (rr.pow 2)))
  have rb : Reduces O b 0 := by
    simpa [b,py] using sy.sub (((((num O 12).neg).mul rz).mul rr).sub
      ((((num O 24).mul rz).mul (rz.sub (num O 2))).mul (rr.pow 2)))

  have eq : Reduces O (η⁻¹*obs z r a b) (bu n t w L₀ J) := by
    have ax : px z r+a=x := by dsimp only [a];ring
    have by' : py z r+b=y := by dsimp only [b];ring
    unfold obs rowL
    rw [ax,by',dr,←div_eq_inv_mul]
    exact hl
  rw [div_eq_inv_mul] at hm hq
  have eqM : Reduces O (η⁻¹*eqM2g (x-2) z (4*z^2*r+4*z) (η*δ z)) (mu n t w L₀) := by
    rwa [dr]
  obtain ⟨p,q⟩ := reduce co rz nn rr (by rw [dr];exact de) eqM
  obtain ⟨ha,hb,hc⟩ := defects co rz rr p q dx (Q:=qu n t) (by rw [dr];exact hq)
  obtain ⟨ia,ib,ic,_⟩ := est
  rw [div_eq_inv_mul] at ia ib ic
  have sa := Reduces.self (⟨η⁻¹*a,ia⟩:O)
  have sb := Reduces.self (⟨η⁻¹*b,ib⟩:O)
  have sc := Reduces.self (⟨η⁻¹*r^3,ic⟩:O)
  obtain ⟨qa,qb,qc⟩ := lift co g rz nn dz dt dw dl dj pe rr ra rb ma mb mr ha hb hc eq sa sb sc
  rw [qa] at sa
  rw [qb] at sb
  rw [qc] at sc
  refine ⟨by rw [div_eq_inv_mul];exact sa,by rw [div_eq_inv_mul];exact sb,by rw [div_eq_inv_mul];exact sc,?_⟩
  have d3 := sc.mul (den.pow 3)
  change Reduces O (η⁻¹*r^3*(4*z^2)^3) _ at d3
  rw [mul_assoc,←mul_pow,mul_comm r _,dr,zero_mul,←div_eq_inv_mul] at d3
  exact d3
end QSR.Integration.Ord.AxisField.Lower.ShiftedAH
