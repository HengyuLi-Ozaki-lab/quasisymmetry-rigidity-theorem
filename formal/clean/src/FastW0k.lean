import ControlW0k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 340000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
variable {x y b R : ResidueField O}
variable {η : K}

structure FastW0k (h : Ready u m) (O : ValuationSubring K) (η s : K)
    (R Y : ResidueField O) : Prop where
  inputs : InputsW0j h O η R 1 R (-R)
  pos : PosIW1i R
  rising : PosIW1i Y
  smallK : Reduces O (s*k h) 0
  smallX : Reduces O (s*X h) 0
  rep : s=η*(s*X h)
  unit : Reduces O (s*V76 h) 1
  ms : s∈intrinsic h
  ns : s≠0
  der : Reduces O (η*δ s/s) (-Y)

theorem fastW0k (r : Remaining) (rows : FieldRows h r) (g : ClockW0j h O η R)
    (out : W h∉O) (fail : ¬OrderW0k h O) :
    ∃ Y, FastW0k h O η (V76 h)⁻¹ R Y := by
  unfold OrderW0k at fail
  push_neg at fail
  obtain ⟨γ,ng,mk,mx,pole⟩ := fail
  obtain ⟨e,one,_,s⟩ := pole_inverse pole
  have sm : Reduces O (γ*V76 h)⁻¹ 0 := ⟨e,eq_inv_of_mul_eq_one_left one,s⟩
  have small (v : K) (mv : γ*v ∈ O) : Reduces O ((V76 h)⁻¹*v) 0 := by
    have b := smulW1f sm mv
    rwa [mul_inv,mul_mul_mul_comm,inv_mul_cancel₀ ng,one_mul] at b
  have nv : V76 h≠0 := by intro z;rw [z,mul_zero] at pole;exact pole O.zero_mem
  have mv : (V76 h)⁻¹∈intrinsic h := inv_mem (vmemW1i (h:=h))
  obtain ⟨y,dt⟩ : ∃ y, Reduces O (η*δ (V76 h)⁻¹/(V76 h)⁻¹) y :=
    ⟨_,Reduces.self (⟨_,g.log _ mv⟩:O)⟩
  have dv : Reduces O (η*δ (V76 h)⁻¹/(V76 h)⁻¹) (- -y) := by rwa [neg_neg]
  have unit : Reduces O ((V76 h)⁻¹*V76 h) 1 := by rw [inv_mul_cancel₀ nv];exact Reduces.one O
  have eq : (V76 h)⁻¹ = η*((V76 h)⁻¹*X h) := by rw [mul_left_comm,g.one,mul_one]
  have tiny : Reduces O (V76 h)⁻¹ 0 := by
    have t := smulW1f g.te (as_member (small _ mx))
    rwa [←eq] at t
  obtain ⟨hw,slope,_⟩ := poleW0j r rows g out
  have hx : Reduces O (η*X h) 1 := by rw [g.one];exact Reduces.one O
  exact ⟨-y,⟨g.co,g.st,out,g.te,g.ne,g.me,g.still,g.de,hx,hw,slope⟩,g.pos,
    g.strict _ mv (inv_ne_zero nv) tiny y dt,small _ mk,small _ mx,eq,unit,mv,inv_ne_zero nv,dv⟩

end QSR.Integration.Ord.AxisField.Lower
