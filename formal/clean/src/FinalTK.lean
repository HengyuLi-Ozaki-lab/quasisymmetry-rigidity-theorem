import ReadTK
import AtomsTK
import CasesTK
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
namespace CommonTK
open FaceZ





open Bound0y
variable {η : K} {R Z T : ResidueField O}

theorem necessary (r : Remaining) (rows : FieldRows h r) (g : ClockW0j h O η R)
    (rw : Reduces O (η*W h) (-R)) (rz : Reduces O (X h/k h) Z)
    (rt : Reduces O ((k h)⁻¹*torque h) T)
    (fr : CommonTD.Front R Z T (putConstant g.co (tag m r:ℂ))) :
    reduced R Z (T^2)=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  let φ := (putConstant g.co).comp Complex.ofRealHom
  have a := congrArg φ (CommonTD.xcoef m r)
  simp only [map_zero,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat] at a
  have v := project r (atoms r g rw rz rt) head
  rw [head_order] at v
  have z := (v rfl).unique (read_low r rows g rw rz rt)
  exact slice ((map_ne_zero φ).mpr m.a_ne) a (CommonTD.pr fr g.pos) z

theorem actual (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (kout : k h∉O) (wout : W h∉O) (ix : X h/k h∈O) :
    forceW0m m r=0 ∧ ∃ R Z T : ResidueField O,
      ClockW0j h O (X h)⁻¹ R ∧ Reduces O ((X h)⁻¹*W h) (-R) ∧
      Reduces O (X h/k h) Z ∧ Reduces O ((k h)⁻¹*torque h) T ∧ Choice R Z T ∧
      CommonTD.Cases R Z T (putConstant co (tag m r:ℂ))
        (putConstant co (CommonTD.H2 m r:ℂ)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨f,R,Z,T,g,rw,rz,rt,c,l⟩ := CommonTC.Law r rows ends co kout wout ix
  have fr := CommonTD.front r g rz rt c
  have red := necessary r rows g rw rz rt fr
  exact ⟨f,R,Z,T,g,rw,rz,rt,restrict g.pos red fr,CommonTD.read m r co g.pos fr l⟩

def Labels (m : Mark Ω B Ψ) (r : Remaining) : Prop := Trio (tag m r) (CommonTD.H2 m r)

theorem labels (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (kout : k h∉O) (wout : W h∉O) (ix : X h/k h∈O) :
    forceW0m m r=0 ∧ Labels m r := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨f,R,Z,T,_,_,_,_,ch,c⟩ := actual r rows ends co kout wout ix
  exact ⟨f,pull ((putConstant co).comp Complex.ofRealHom) (x:=tag m r)
    (y:=CommonTD.H2 m r) (trio ch c)⟩

end CommonTK
end QSR.Integration.Ord.AxisField.Lower
