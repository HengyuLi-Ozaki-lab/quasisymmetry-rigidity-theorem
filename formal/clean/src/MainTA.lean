import ReadRTA
import ReadHTA
import RatesTA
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
namespace CommonTA
open FaceZ





variable {η γ s t v : K} {q : Bool} {R z y A B' : ResidueField O}

def Heads {F : Type} [Field F] (a b l p r R A B z y : F) : Prop :=
  topR a b l p r A B (-R) 1 R (2*R^2) z (y*z) ((y+R)*y*z)=0 ∧
  topH A B (-R) 1 R (2*R^2) (6*R^3) z (y*z) ((y+R)*y*z) ((y+2*R)*(y+R)*y*z)=0

noncomputable def Values (m : Mark Ω B Ψ) (r : Remaining) (co : ConstantsIn O)
    (R A B z y : ResidueField O) :=
  Heads (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ))
    (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 2:ℂ)) R A B z y

theorem faces (r : Remaining) (rows : FieldRows h r) (g : ClockW0j h O η R)
    (sm : Reduces O s 0) (tm : t∈O) (nt : t≠0)
    (dk : s*t^center q*k h=1) (de : s*t^grad q=η)
    (gs : s*t=γ) (mg : γ∈intrinsic h) (ng : γ≠0)
    (dg : Reduces O (η*δ γ/γ) (-y))
    (eq : γ=η*v) (rv : Reduces O v B')
    (rk : Reduces O (γ*k h) A) (rt : Reduces O (γ*torque h) z)
    (rw : Reduces O (η*W h) (-R)) :
    Values m r g.co R A B' z y := by
  have b := physical r g (as_member rw) sm tm nt dk de (by rw [gs];exact as_member rt)
  have r0 := (runCode_spec h r codeR).plus (correctLower r rows).neg
  have h0 := (runCode_spec h r codeH).plus (correctShift r rows 3).neg
  rw [neg_zero,add_zero] at r0 h0
  have p := b.transfer r0 (checkR q)
  have u := b.transfer h0 (checkH q)
  have er : s^4*t^(2+2*grad q)=η^2*γ^2 := by rw [←de,←gs,pow_add,mul_comm 2 (grad q),pow_mul];ring
  have eh : s^5*t^(3+2*grad q)=η^2*γ^3 := by rw [←de,←gs,pow_add,mul_comm 2 (grad q),pow_mul];ring
  rw [er] at p
  rw [eh] at u
  obtain ⟨rx,rd,re,rg⟩ := dx g
  obtain ⟨rf,rj,ro⟩ := bundle g mg ng (torsion_mem h) dg rt
  exact ⟨(redR r g.co eq rk rv rw rx rd re rt rf rj).unique p,
    (redH r g.co eq rk rv rw rx rd re rg rt rf rj ro).unique u⟩

theorem up (r : Remaining) (rows : FieldRows h r) (g : ClockW0j h O η R)
    (bd : OrderW0k h O)
    (rw : Reduces O (η*W h) (-R)) (rz : Reduces O (η*k h) z) :
    ∃ u, Reduces O (η*torque h) u ∧ Values m r g.co R z 1 u R := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have x : η*X h∈O := by rw [g.one];exact O.one_mem
  obtain ⟨u,rt⟩ := EqualAD.datum _ (orderTorque g bd g.ne (as_member g.te) (as_member rz) x)
  refine ⟨u,rt,faces (q:=false) r rows g g.st (as_member rz) (mul_ne_zero g.ne nk)
    ?_ ?_ ?_ g.me g.ne ?_ (mul_one _).symm (Reduces.one O) rz rt rw⟩
  · simp only [center,Bool.false_eq_true,if_false,pow_zero,mul_one];exact inv_mul_cancel₀ nk
  · simp only [grad,Bool.false_eq_true,if_false,pow_one];field_simp
  · field_simp
  · rw [mul_div_cancel_left₀ _ g.ne];exact g.de

theorem down (r : Remaining) (rows : FieldRows h r) (g : ClockW0j h O η R)
    (bd : OrderW0k h O)
    (rw : Reduces O (η*W h) (-R)) (rz : Reduces O ((k h)⁻¹*X h) z) :
    ∃ u, Reduces O ((k h)⁻¹*torque h) u ∧ Values m r g.co R 1 z u 1 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nz := mul_ne_zero (inv_ne_zero nk) (right_ne_zero_of_mul_eq_one g.one)
  have x : Reduces O ((k h)⁻¹*k h) 1 := by rw [inv_mul_cancel₀ nk];exact Reduces.one O
  have d : η*((k h)⁻¹*X h)=(k h)⁻¹ := by rw [mul_left_comm,g.one,mul_one]
  obtain ⟨u,rt⟩ := EqualAD.datum _
    (orderTorque g bd (inv_ne_zero nk) (as_member g.st) (as_member x) (as_member rz))
  refine ⟨u,rt,faces (q:=true) r rows g g.te (as_member rz) nz ?_ ?_ d
    (inv_mem (intrinsic_jets h 0).1) (inv_ne_zero nk) (logK g) d.symm rz x rt rw⟩
  · change η*((k h)⁻¹*X h)^1*k h=1
    rw [pow_one,d,inv_mul_cancel₀ nk]
  · change η*((k h)⁻¹*X h)^0=η
    rw [pow_zero,mul_one]

end CommonTA
end QSR.Integration.Ord.AxisField.Lower
