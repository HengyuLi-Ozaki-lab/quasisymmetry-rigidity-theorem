import FaceW1i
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

theorem polarW1i (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (hw : W h∈O)
    (te : Reduces O η 0) (dw : η*δ (W h) ∈ O)
    {H R F T Q : ResidueField O}
    (mz : Reduces O (((k h)⁻¹)^2*η*V76 h) (-2)) (mh : Reduces O (η*X h) H)
    (d : Reduces O (η^2*δ (X h)) R) (f : Reduces O (η^3*δ (δ (X h))) F)
    (t : Reduces O (((k h)⁻¹)^2*η*η*δ (V76 h)) T)
    (q : Reduces O (((k h)⁻¹)^2*η*η^2*δ (δ (V76 h))) Q) :
    T^2+4*H*T-2*Q=0 := by
  let a := putConstant co (m.a:ℂ)
  letI : CharZero (ResidueField O) := co.characteristic
  have me : η∈O := as_member te
  let γ := ((k h)⁻¹)^2*η
  have md : Reduces O (((k h)⁻¹)^2) 0 := by simpa only [zero_pow (by decide : 2≠0)] using st.pow 2
  have mb : Reduces O (γ*k h) 0 := by
    have m := smulW1f st me
    have nk : k h≠0 := inc_ne (curvature_nonzero h)
    rw [show γ*k h=(k h)⁻¹*η by dsimp [γ];field_simp <;> ring]
    exact m
  have mg : γ∈O := O.toSubring.mul_mem (as_member md) me
  have mq : q68 h∈O := O.toSubring.mul_mem (co _) (co _)
  have mm : η*V76 h*((k h)⁻¹)^2∈O := by
    rw [V76,inv_pow,show η*(k h^2*S74 h)*(k h^2)⁻¹=η*S74 h*(k h^2*(k h^2)⁻¹) by ring,
      mul_inv_cancel₀ (pow_ne_zero 2 (show k h ≠ 0 from inc_ne (curvature_nonzero h))),mul_one,
      S74,mul_add]
    exact O.toSubring.add_mem (O.toSubring.mul_mem me (O.toSubring.add_mem mq (O.pow_mem hw 2))) dw
  have van := normPW1i (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
      (k h) (k h)⁻¹ (X h) (δ (X h)) (δ (δ (X h))) (V76 h) (δ (V76 h)) (δ (δ (V76 h))) η ((k h)⁻¹^2)
  dsimp only at van
  rw [exactW1i h r rows,mul_zero] at van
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
