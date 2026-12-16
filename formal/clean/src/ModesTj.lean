import FirstTj
import FinalGz
import LeadTj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FractionTj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {r : Remaining} {w t : ℂ}
open ReadingTi
variable {D : Derivation ℂ K K} {z : K} {A : ℂ} {co : ConstantsIn O}

theorem firstHigh (g : FreeTb h r O w t) (rows : FieldRows h r)
    (ts : t^2= -1/4) (c₀ : Normal0as.Clock (intrinsic h) O (k h)⁻¹ D)
    (mw : D (W h)∈O) (mx : D (X h)∈O) (mt : D (torque h/k h)∈O) :
    Reduces O (D (W h)) (putConstant g.co (-2*(m.a:ℂ)*t/w)) ∧
    Reduces O (D (X h)) (putConstant g.co (-7*(m.a:ℂ)*t/(6*w))) ∧
    Reduces O (D (torque h/k h)) (putConstant g.co ((m.lam:ℂ)/2+5*(m.a:ℂ)/(24*w^2))) := by
  have sm := g.control rows
  obtain ⟨f,e,v,d,M⟩ := g.tangent.full g.shear (one_mul _).symm sm
  have u := leadR g rows f e v d M
  have i := g.riccati f M sm
  rw [ts] at u i
  have nw := g.nw
  have a : f.U= -7*(m.a:ℂ)*t/(6*w) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) nw)]
    linear_combination -8*u
  have b : f.T=(m.lam:ℂ)/2+5*(m.a:ℂ)/(24*w^2) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 nw)
    have j : 5*(m.a:ℂ)/(24*w^2)*w^2=5*(m.a:ℂ)/24 := by field_simp;ring
    rw [add_mul,j]
    linear_combination i/2+4*t/3*u+(7/6)*(m.a:ℂ)*ts
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  rw [←v,←a,←b]
  exact ⟨align g c₀ (l (first_coords h).2.1) g.st.base.shear mw f.sw M,
    align g c₀ (l (first_coords h).2.2.2) g.st.rx mx f.vx M,
    align g c₀ (div_mem (torsion_mem h) (intrinsic_jets h 0).1) g.st.rt mt f.vt M⟩

theorem lo (g : FreeTb h r O w t) (rows : FieldRows h r) (o : OneTc m r)
    (hq : r.p₂ 1=0) (te : t^2=(tcE m r:ℂ)) (ts : t^2= -1)
    (na : A≠0) (hd : ∀ z∈intrinsic h, δ z= -(X h)*((k h)⁻¹*D z))
    (p : Normal0as.Probe (intrinsic h) O (k h)⁻¹ D 1 z (putConstant co (3/5)))
    (W₀ : Normal0as.Marked (intrinsic h) O D 1 z (W h) (putConstant co w) (putConstant co 0))
    (X₀ : Normal0as.Marked (intrinsic h) O D 1 z (X h) (putConstant co w) (putConstant co (w*A)))
    (T₀ : Normal0as.Marked (intrinsic h) O D 1 z (torque h/k h) (putConstant co t)
      (putConstant co (-5*t*A/6))) : False := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨f⟩ := oneReader p (by simp only [map_div₀,map_ofNat])
  let a := A/(3/5)
  have n : a≠0 := div_ne_zero na (by norm_num)
  refine FractionGz.rejectLo rows o hq g.nw g.sq te ts n hd f
    (approxOne p W₀ f ?_) (approxOne p X₀ f ?_) (approxOne p T₀ f ?_)
  all_goals
    rw [←map_mul]
    apply congrArg (putConstant co)
    try unfold a
    ring

theorem hi (g : FreeTb h r O w t) (rows : FieldRows h r) (o : OneTc m r)
    (hq : r.p₂ 1=0) (te : t^2=(tcE m r:ℂ)) (ts : t^2= -1/4)
    (na : A≠0) (hd : ∀ z∈intrinsic h, δ z= -(X h)*((k h)⁻¹*D z))
    (p : Normal0as.Probe (intrinsic h) O (k h)⁻¹ D 2 z (putConstant co (3/2)))
    (W₀ : Normal0as.Marked (intrinsic h) O D 2 z (W h) (putConstant co w) (putConstant co 0))
    (X₀ : Normal0as.Marked (intrinsic h) O D 2 z (X h) (putConstant co w) (putConstant co (w*A)))
    (T₀ : Normal0as.Marked (intrinsic h) O D 2 z (torque h/k h) (putConstant co t)
      (putConstant co (-2*t*A))) : False := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨f⟩ := twoReader p (by simp only [map_div₀,map_ofNat])
  obtain ⟨dw,dx,dt⟩ := firstHigh g rows ts p.toClock (W₀.reg 1 (by decide))
    (X₀.reg 1 (by decide)) (T₀.reg 1 (by decide))
  let a := A/((3/2)*(3/2-1))
  have n : a≠0 := div_ne_zero na (by norm_num)
  refine FractionGz.rejectHi rows o hq g.nw g.sq te ts n hd f
    (approxTwo p W₀ dw f ?_) (approxTwo p X₀ dx f ?_) (approxTwo p T₀ dt f ?_)
  all_goals
    rw [←map_mul,←map_one (putConstant co),←map_sub,←map_mul]
    apply congrArg (putConstant co)
    try unfold a
    ring

end QSR.Integration.Ord.AxisField.Lower.FractionTj
