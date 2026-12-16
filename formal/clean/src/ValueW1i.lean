import TailW1i
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

theorem valueW1i (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (hw : W h∈O)
    (te : Reduces O η 0) (p : η*X h=1) (dw : Reduces O (η*δ (W h)) 0)
    {γ : K} {z B1 D R Y : ResidueField O}
    (mz : Reduces O (γ*V76 h) z) (mb : Reduces O (γ*k h) B1) (md : Reduces O (γ*X h) D)
    (d : Reduces O (η^2*δ (X h)) R) (f : Reduces O (η^3*δ (δ (X h))) (2*R^2))
    (t : Reduces O (γ*η*δ (V76 h)) (Y*z))
    (q : Reduces O (γ*η^2*δ (δ (V76 h))) ((Y+R)*Y*z)) :
    let a := putConstant co (m.a:ℂ)
    z^2*Y*(2*Y+R-2)+4*D^2*a^2*R*(3*R-2)+a^2*R*B1^2=0 := by
  intro a
  letI : CharZero (ResidueField O) := co.characteristic
  have me : η∈O := as_member te
  have ec : γ * X h * η = γ := by rw [mul_assoc,mul_comm (X h),p,mul_one]
  have mg : γ∈O := ec ▸ O.toSubring.mul_mem (as_member md) me
  have mq : q68 h∈O := O.toSubring.mul_mem (co _) (co _)
  have mh : Reduces O (η*X h) 1 := by rw [p]; exact Reduces.one O
  have mm : η*V76 h*((k h)⁻¹)^2∈O := by
    rw [V76,inv_pow,show η*(k h^2*S74 h)*(k h^2)⁻¹=η*S74 h*(k h^2*(k h^2)⁻¹) by ring,
      mul_inv_cancel₀ (pow_ne_zero 2 (show k h ≠ 0 from inc_ne (curvature_nonzero h))),mul_one,
      S74,mul_add]
    exact O.toSubring.add_mem (O.toSubring.mul_mem me (O.toSubring.add_mem mq (O.pow_mem hw 2))) (as_member dw)
  have van := normPW1i (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
      (k h) (k h)⁻¹ (X h) (δ (X h)) (δ (δ (X h))) (V76 h) (δ (V76 h)) (δ (δ (V76 h))) η (γ*X h)
  dsimp only at van
  rw [exactW1i h r rows,mul_zero,ec] at van
  have real (s : ℝ) : realInclusion s∈O := co (s:ℂ)
  have err := smulW1f te (tailMemW1i (real m.a) mq (real m.lam) hw (real r.K₀)
    (real (r.p₂ 0)) (real (r.p₂ 1)) (real (r.p₂ 2)) (as_member st) me mg (as_member md)
    (as_member mb) (as_member mz) (as_member d) (as_member f) (as_member mh)
    (as_member t) (as_member q) mm)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have eight : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have six : Reduces O 16 16 := by simpa only [map_ofNat] using co.specialize (16:ℂ)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have ra : Reduces O (realInclusion m.a) a := co.specialize (m.a:ℂ)
  have l := ((four.mul (t.pow 2)).sub (((eight.mul t).mul mz).mul mh)).add ((four.mul q).mul mz)
  have y := ((d.pow 2).sub ((two.mul d).mul (mh.pow 2))).add (f.mul mh)
  have v := ((l.add (((six.mul (md.pow 2)).mul (ra.pow 2)).mul y)).add
    (((four.mul (ra.pow 2)).mul d).mul (mb.pow 2))).add err
  rw [←van] at v
  have eq := v.unique (Reduces.zero O)
  linear_combination eq/4

end QSR.Integration.Ord.AxisField.Lower
