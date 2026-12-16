import ReadCubicI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CubicI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 200000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

variable {a b r z x y N : K} {A U C : ResidueField O}

def Estimate (O : ValuationSubring K) (η z d x y : K) : Prop :=
  let r := d/(4*z^2)
  (x-px z r)/η∈O ∧ (y-py z r)/η∈O ∧ r^3/η∈O ∧ d^3/η∈O

theorem cubic {d : K} (co : ConstantsIn O) (g : Tangent69 h O η)
    (mx : x∈intrinsic h) (my : y∈intrinsic h) (md : d∈intrinsic h) (mz : z∈intrinsic h)
    (sx : Reduces O x 0) (sy : Reduces O y 0) (sd : Reduces O d 0)
    (rz : Reduces O z n) (nn : n≠0) (dz : Pair74 h O η 1 n (n*(2-n)))
    (dx : η*δ x=y) (de : η*δ d=(2-z)*(d+4*z)-4*(η*δ z))
    (hm : eqM2g (x-2) z (d+4*z) (η*δ z)/η∈O)
    (hq : eqQ2g (x-2) z (d+4*z) y (η*δ y)/η∈O)
    (hl : eqB2g (x-2) z (d+4*z) y/η∈O) : Estimate O η z d x y := by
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
  have eq : obs z r a b/η∈O := by
    have ax : px z r+a=x := by dsimp only [a];ring
    have by' : py z r+b=y := by dsimp only [b];ring
    unfold obs rowL
    rw [ax,by',dr]
    exact hl
  have eqM : eqM2g (x-2) z (4*z^2*r+4*z) (η*δ z)/η∈O := by rwa [dr]
  obtain ⟨p,q⟩ := flow co g.ne rz nn rr (by rw [dr];exact de) eqM
  obtain ⟨ha,hb,hc⟩ := track g.ne (as_member rz) (as_member rr) p q dx (by rw [dr];exact hq)
  have rc : Reduces O (r^3) 0 := by simpa using rr.pow 3
  obtain ⟨ρ,A,U,C,E,nρ,_,sa,sb,sc,se,ne⟩ := dominant2j g ra rb rc
  have e : E≠0 := by
    rintro rfl
    obtain ⟨qa,qb,qc⟩ := read co g rz nn dz rr ra rb ma mb mr ha hb hc eq se sa sb sc
    exact ne ⟨qa,qb,qc,rfl⟩
  have t := extract nρ se e sc
  refine ⟨extract nρ se e sa,extract nρ se e sb,t,?_⟩
  have d3 := O.toSubring.mul_mem (O.toSubring.pow_mem (as_member den) 3) t
  rwa [←mul_div_assoc,←mul_pow,dr] at d3

end QSR.Integration.Ord.AxisField.Lower.CubicI
