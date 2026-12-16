import TailTB
import LiftTB
import AlgebraTB
import ResponseRTB
import ResponseHTB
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
namespace CommonTB
open FaceZ




variable {η γ ρ : K} {R D Y Q : ResidueField O} {i : ℂ}

theorem derive (r : Remaining) (rows : FieldRows h r)
    (p : Hyp h O η R i γ ρ D Y Q) :
    Conditions R (putConstant p.g.co i) (putConstant p.g.co (CommonTA.labelTA m r)) D Y Q := by
  letI : CharZero (ResidueField O) := p.g.co.characteristic
  have na := (map_ne_zero (putConstant p.g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have u := p.datum r
  obtain ⟨rr,rh⟩ := tail r rows p.g p.bnd p.rw (as_member (u.rt.value p.bnd))
  have pr := responseR p.bnd u rr
  have ph := responseH p.bnd u na rh
  refine ⟨?_,ph⟩
  unfold CommonTA.labelTA CommonTA.xiF
  simp only [map_sub,map_mul,map_ofNat,map_div₀]
  apply mul_left_cancel₀ na
  linear_combination pr+R^2*Q*(mul_div_cancel₀
    (2*putConstant p.g.co (m.b:ℂ)*putConstant p.g.co (r.p₂ 2:ℂ)) na)

end CommonTB
end QSR.Integration.Ord.AxisField.Lower
