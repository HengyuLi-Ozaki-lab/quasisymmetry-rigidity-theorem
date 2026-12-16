import TraceW0r
import EstimateW0r
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
open EndW0r

def EndpointW0r (h : Ready u m) (r : Remaining) (O : ValuationSubring K) : Prop :=
  profile m r ∧ mass h∉O ∧ δ (mass h) ≠ 0 ∧
  (∀ w : ResidueField O, Reduces O (W h) w → Reduces O ((X h)⁻¹*traceTerm h) (-2*w)) ∧
  ∀ co : ConstantsIn O,
    Reduces O (traceTerm h-2*mass h*δ (traceTerm h)/δ (mass h))
      (-(putConstant co ((m.a:ℂ)*(m.b:ℂ))))

theorem endpointW0r (h : Ready u m) (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    {O : ValuationSubring K} (co : ConstantsIn O) (out : k h∉O) (bad : X h∉O)
    (mw : W h∈O) (gains : GainsN1s h O) {w : ResidueField O}
    (hw : Reduces O (W h) w) (head : 2*w^2+putConstant co ((m.a:ℂ)*(m.b:ℂ))=0) :
    EndpointW0r h r O := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨_,R,g,t⟩ := (ends O co out).resolve_left (fun p => bad p.1)
  have mv : MovingW0j h O (X h)⁻¹ R := ⟨g,mw⟩
  have ok : X h/k h∈O := (t.resolve_right (fun q => q.1 mw)).2.1
  obtain ⟨iv,eq,d,md,sq⟩ := boundedN1p r rows mv ok
  subst R
  obtain ⟨w',v,hw',rb,_,heq⟩ := fixedN1r r rows mv ok co
  have zv := (mul_eq_zero.mp (rb.unique gains.1)).resolve_left (by norm_num : (16:ResidueField O)≠0)
  subst v
  have ew : w'=w := hw'.unique hw
  subst w'
  have hp := EndW0r.extract r co head heq
  obtain ⟨nw,rc,dc,rx,dw,ddw⟩ := EndW0r.needed mv iv md sq gains hw head
  obtain ⟨rm,ny,rz,rt⟩ := EndW0r.compute mv hw nw rc dc rx dw ddw
  refine ⟨hp,rm,ny,?_,?_⟩
  · intro w' hw'
    rw [hw'.unique hw]
    exact rz
  · intro co'
    rw [eq_neg_of_add_eq_zero_left head] at rt
    exact rt

end QSR.Integration.Ord.AxisField.Lower
