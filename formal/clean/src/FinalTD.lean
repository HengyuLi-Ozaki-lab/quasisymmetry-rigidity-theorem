import CasesTD
import LawTC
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
namespace CommonTD
open FaceZ





open Bound0y
theorem xcoef (m : Mark Ω B Ψ) (r : Remaining) :
    m.a*tag m r-4*m.a*r.p₂ 0+2*m.b*r.p₂ 2+m.a*m.b*m.lam=0 := by
  unfold tag
  linear_combination -(mul_div_cancel₀ (2*m.b*r.p₂ 2) m.a_ne)

theorem hcoef (m : Mark Ω B Ψ) (r : Remaining) :
    height m.a m.b m.lam r.K₀ (r.p₂ 0) (r.p₂ 1) (r.p₂ 2)
      (r.m₂ 0) (r.m₂ 2) (r.f₃ 0) (r.f₃ 2) (tag m r)=2*m.a^2*H2 m r := by
  unfold height H2
  dsimp only
  have na := m.a_ne
  field_simp
  ring

theorem read (m : Mark Ω B Ψ) (r : Remaining) (co : ConstantsIn O)
    {R Z T : ResidueField O}
    (hr : PosIW1i R) (p : Front R Z T (putConstant co (tag m r:ℂ)))
    (l : CommonTC.level m r co R Z (-2*putConstant co (m.a:ℂ)*T)=0) :
    Cases R Z T (putConstant co (tag m r:ℂ)) (putConstant co (H2 m r:ℂ)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  let φ := (putConstant co).comp Complex.ofRealHom
  have a := congrArg φ (xcoef m r)
  have b := congrArg φ (hcoef m r)
  simp only [height,map_zero,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat] at a b
  unfold CommonTC.level at l
  rw [collapse] at l
  have n := nonzeroIW1i hr
  apply resolve p n
  refine relation ((map_ne_zero φ).mpr m.a_ne) n a ?_ l (pr p hr)
  exact b

theorem actual (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (kout : k h∉O) (wout : W h∉O) (ix : X h/k h∈O) :
    forceW0m m r=0 ∧ ∃ R Z T : ResidueField O,
      ClockW0j h O (X h)⁻¹ R ∧ Reduces O ((X h)⁻¹*W h) (-R) ∧
      Reduces O (X h/k h) Z ∧ Reduces O ((k h)⁻¹*torque h) T ∧
      Cases R Z T (putConstant co (tag m r:ℂ)) (putConstant co (H2 m r:ℂ)) := by
  obtain ⟨f,R,Z,T,g,rw,rz,rt,c,l⟩ := CommonTC.Law r rows ends co kout wout ix
  exact ⟨f,R,Z,T,g,rw,rz,rt,read m r co g.pos (front r g rz rt c) l⟩

end CommonTD
end QSR.Integration.Ord.AxisField.Lower
