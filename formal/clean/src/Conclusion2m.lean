import Rates2m
import Match2m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {h : Ready u m} {O : ValuationSubring K} {η : K}
  {A t w d j v L R : ResidueField O}

theorem conclude2m (co : ConstantsIn O) (g : Tangent69 h O η) (de : Reduces O (δ η) 0)
    (hA : Pair74 h O η 1 A (-4*A)) (ht : Pair74 h O η 1 t (2*t))
    (hw : Pair74 h O η 1 w 0) (hd : Pair74 h O η 1 d 0) (hj : Pair74 h O η 1 j 0)
    (hv : Pair74 h O η 1 v 0) (hL : Pair74 h O η 1 L 0) (hR : Pair74 h O η 1 R (-2*R))
    (input : Projection2l h O η η⁻¹ 0 t w A j (-d-t+5*w) (8*A+d/2+t/8-5*w/2) (16*A+4*d+3*t/2-20*w) (A*t-w^2-v)
      (fixedP2m A t w d j v L R) (fixedH2m A t w d j v L R) (fixedG2m A t w d j v L R)) :
    d^2-(2*j+5*w)*d+12*j*w+12*w^2+2*L=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨dP,dO,dS,hp,ho,hs,e⟩ := input
  have ep := compare2m g de hp (rateP2m_spec co hA ht hw hd hj hv hL hR)
  rw [ep,matchX2m] at ho hs e
  rw [matchO2m] at ho e
  have eo := compare2m g de ho (rateO2m_spec co hA ht hw hd hj hv hL hR)
  rw [eo,matchS2m] at hs e
  have es := compare2m g de hs (rateS2m_spec co hA ht hw hd hj hv hL hR)
  rw [es,matchT2m] at e
  exact matchF2m A t w d j v L R e

end QSR.Integration.Ord.AxisField.Lower
