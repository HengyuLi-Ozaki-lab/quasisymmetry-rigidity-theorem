import DriftAC
import CriticalAC
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace SmallAC
open FaceZ




variable {c H w y : ResidueField O}

theorem transfer [CharZero (ResidueField O)] (r : Remaining) (rows : FieldRows h r)
    (v : Tags m r) (nt : torque h≠0) (sk : Reduces O (k h)⁻¹ 0)
    (sm : Reduces O (torque h/k h) 0) (st : Reduces O (torque h)⁻¹ 0)
    (g : Box O (torque h/k h) (torque h)⁻¹ 0 (symbolW0q h r))
    (nw : w≠0) (rc : Reduces O (q68 h) c) (rh : Reduces O (hub m r) H)
    (rw : Reduces O (W h) w) (rg : Reduces O (gap h r) 0)
    (rx : Reduces O (X h) (H*w)) (rd : Reduces O (δ (X h)) (H*(-c-w^2)))
    (ry : Reduces O (speed h) y) (rf : Reduces O (δ (speed h)) (gradY c H w y)) :
    ∃ z, DiffPair68 (intrinsic h) δ O z (gradZ c H w y z) ∧ w*z=corr c H w y := by
  have i := num O
  have rR : Reduces O (extraR (q68 h) (W h) (X h) (speed h) (δ (speed h)))
      (loss c H w y) := by
    have a := ((rc.sub ((i 2).mul (rw.pow 2))).add (((i 2).mul rw).mul rx)).add
      ((((i 10).mul rw).sub ((i 8).mul rx)).mul ry)
    have b := (a.add ((i 4).mul (rf.add (ry.pow 2)))).add ((i 4).mul (ry.pow 2))
    simp only [Nat.cast_ofNat] at b
    unfold extraR loss
    convert b using 1
    unfold gradY
    ring
  have rJ : Reduces O (extraJ (q68 h) (hub m r) (W h) (X h) (δ (X h)) (speed h) (δ (speed h)))
      (corr c H w y) := by
    have a := ((((((i 4).neg.mul rc).mul rh).sub ((i 6).mul rc)).sub ((i 12).mul rd)).add
      (((i 14).mul rh).mul (rw.pow 2))).add ((i 7).mul (rw.pow 2))
    have b := (a.sub (((i 38).mul rw).mul rx)).add ((i 4).mul (rx.pow 2))
    have d := (((((i 24).neg.mul rh).mul rw).add ((i 5).mul rw)).add ((i 10).mul rx)).mul ry
    have f := (b.add d).add (rf.add (ry.pow 2))
    simp only [Nat.cast_ofNat] at f
    unfold extraJ corr
    convert f using 1
    unfold gradY
    ring
  obtain ⟨p,q⟩ := raw r rows v nt g
  have u := p.sub rR
  have a := q.sub rJ
  rw [add_sub_cancel_right,zero_sub] at u a
  have d := ((i 3).mul rg).sub rw
  simp only [Nat.cast_ofNat,mul_zero,zero_sub] at d
  have z := a.div d (neg_ne_zero.mpr nw)
  rw [mul_div_cancel_right₀ _ (d.nonzero (neg_ne_zero.mpr nw)),neg_div_neg_eq] at z
  refine ⟨_,⟨_,coefMem h r v,z,?_⟩,mul_div_cancel₀ _ nw⟩
  rw [derivCoef nt v]
  have p := ((((((i 2).mul (rx.sub ry)).sub ((i 3).mul rw)).mul z).add u).sub
    ((tail g.co sk sm st nt).mul rh))
  simp only [Nat.cast_ofNat,zero_mul,sub_zero,←sub_eq_add_neg] at p
  exact p

end SmallAC
end QSR.Integration.Ord.AxisField.Lower
