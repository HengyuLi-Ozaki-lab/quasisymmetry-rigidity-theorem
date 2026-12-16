import Read0v
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace Equal0v
open FaceZ




open SmallAB

variable {w x d t f j : ResidueField O}

theorem initial (r : Remaining) (rows : FieldRows h r) (g : TangentT1 h O)
    (co : ConstantsIn O) (mw : W h∈O) (sk : Reduces O (k h)⁻¹ 0)
    (mt : torque h / k h∈O) :
    Reduces O (label h r + readW0q h r codeR) 0 ∧
    Reduces O (readW0q h r codeH) 0 ∧
    Reduces O (expr h r + readW0q h r codeJ) 0 := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have z : (k h)⁻¹*1*k h=1 := by rw [mul_one,inv_mul_cancel₀ nk]
  have b := SmallAB.physical r g co mw sk O.one_mem z (q:=1)
    (by rw [pow_one,mul_one,←div_eq_inv_mul];exact mt)
  have pr := (runCode_spec h r rawR).plus (correctLower r rows).neg
  have ph := (runCode_spec h r rawH).plus (correctShift r rows 3).neg
  have pj := (runCode_spec h r rawJ).plus (sweep_correct r rows).neg
  rw [neg_zero,add_zero] at pr ph pj
  have rr := b.transfer pr testR
  have rh := b.transfer ph testH
  have rj := b.transfer pj testJ
  rw [one_pow,mul_one] at rr rh rj
  change Reduces O ((k h)⁻¹^2*(readW0q h r downR + k h^2 * readW0q h r codeR)) 0 at rr
  change Reduces O ((k h)⁻¹^3*(k h^3 * readW0q h r codeH)) 0 at rh
  change Reduces O ((k h)⁻¹^2*(readW0q h r topAB + k h^2 * readW0q h r codeJ)) 0 at rj
  rw [downRRead,←mul_add,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ nk)] at rr
  rw [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ nk)] at rh
  rw [topRead,←mul_add,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ nk)] at rj
  exact ⟨rr,rh,rj⟩

noncomputable def radial0v (m : Mark Ω B Ψ) (r : Remaining) (co : ConstantsIn O)
    (w x d t f j : ResidueField O) : ResidueField O :=
  radial (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ))
    (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) x d w +
  corrR (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) w x t f j

noncomputable def higher0v (m : Mark Ω B Ψ) (r : Remaining) (co : ConstantsIn O)
    (w x d t f j : ResidueField O) : ResidueField O :=
  residual (putConstant co (co0 m r)) (putConstant co (co1 m r)) (putConstant co (co2 m r))
    (putConstant co (co3 m r)) (putConstant co (co4 m r)) (putConstant co (co5 m r))
    (putConstant co (co6 m r)) x w +
  corrJ (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ))
    (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) w x d t f j

theorem shared0v (r : Remaining) (rows : FieldRows h r) (g : TangentT1 h O)
    (co : ConstantsIn O) (sk : Reduces O (k h)⁻¹ 0)
    (rw : Reduces O (W h) w)
    (rx : Reduces O (X h) x)
    (rd : Reduces O (δ (X h)) d)
    (rt : Reduces O (torque h/k h) t)
    (rf : Reduces O (δ (torque h)/k h) f)
    (rj : Reduces O (δ (δ (torque h))/k h) j) :
    radial0v m r co w x d t f j = 0 ∧
    corrH (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) w x d t f j = 0 ∧
    higher0v m r co w x d t f j = 0 := by
  obtain ⟨hr,hh,hj⟩ := initial r rows g co (as_member rw) sk (as_member rt)
  have a := co.specialize (m.a:ℂ)
  have b := co.specialize (m.b:ℂ)
  have l := co.specialize (m.lam:ℂ)
  have p := co.specialize (r.p₂ 0:ℂ)
  have q := co.specialize (r.p₂ 1:ℂ)
  have s := co.specialize (r.p₂ 2:ℂ)
  have rad := (((((((((((((num O 12).mul a).mul rw).mul rx).sub
    (((num O 4).mul a).mul (rw.pow 2))).sub (((num O 4).mul (a.pow 2)).mul b)).add
    (((num O 4).mul a).mul rd)).sub ((((num O 4).mul a).mul (b.pow 2)).mul s)).add
    ((((num O 2).mul (a.pow 2)).mul b).mul p)).sub
    (((((num O 6).mul a).mul b).mul q).mul rw)).add (((a.pow 2).mul (b.pow 2)).mul l)).add
    (((a.mul b).mul l).mul (rw.pow 2))).sub ((((num O 4).mul a).mul p).mul (rw.pow 2))).add
    ((((num O 2).mul b).mul s).mul (rw.pow 2))
  simp only [Nat.cast_ofNat] at rad
  exact ⟨(rad.add (redR r co rw rx rt rf rj)).unique hr,
    (redH r co rw rx rd rt rf rj).unique hh,
    ((exprRed r co rx rw).add (redJ r co rw rx rd rt rf rj)).unique hj⟩

end Equal0v
end QSR.Integration.Ord.AxisField.Lower
