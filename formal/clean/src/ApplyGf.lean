import AlgebraGf
import FixedGf
import TwoFracRGf
import TwoFracHGf
import TwoJ0JGf
import TwoUnitRGf
import TwoUnitHGf
import TwoUnitGGf
import SevenFracRGf
import SevenFracHGf
import SevenJ0JGf
import SevenUnitRGf
import SevenUnitHGf
import SevenUnitJGf
import SevenUnitGGf

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGf
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}
variable {r : Remaining}

theorem two_stop (s : Two h r O w x t) (rows : FieldRows h r) : False := by
  have b := s.st.base
  have mt := as_member s.st.rt
  have a := rowR_small r rows b mt
  have d := rowH_small r rows b mt
  have j := rowJ_small r rows b mt
  have f := rowG_small r rows b mt
  have sm : short h O (X h-c x) ∧ short h O (torque h/k h-c t) := by
    by_contra no
    obtain ⟨g,q,l,k,v,p,z,n⟩ := s.tangent.broken no _ s.scale
    have ok := fixTwofrac s g l k
    exact frac_two q v p z (readTwoFracR r g s.nw ok s.e a)
      (readTwoFracH r g s.nw ok s.e d) (s.nonzero g n)
  obtain ⟨g,e,z,v,_⟩ := s.tangent.full s.shear s.scale sm
  have ok := fixTwounit s g e v z
  exact impossible s.constraint (readTwoJ0J r g s.nw ok s.e j)
    (readTwoUnitR r g s.nw ok s.e a) (readTwoUnitH r g s.nw ok s.e d)
    (readTwoUnitG r g s.nw ok s.e f)

def Chosen (m : Mark Ω B Ψ) (r : Remaining) : Prop :=
    mark m r=24363/4096 ∧ Label0z.M m r=582425/12288 ∧
    m.b*m.lam= -4800853970461/242185917600 ∧
    m.b*r.K₀= -11579447152388107/184061297376000

theorem seven_lock (s : Seven h r O w x t) (rows : FieldRows h r) :
    Chosen m r ∧ short h O (X h-c x) ∧ short h O (torque h/k h-c t) := by
  have b := s.st.base
  have mt := as_member s.st.rt
  have a := rowR_small r rows b mt
  have d := rowH_small r rows b mt
  have j := rowJ_small r rows b mt
  have f := rowG_small r rows b mt
  have sm : short h O (X h-c x) ∧ short h O (torque h/k h-c t) := by
    by_contra no
    obtain ⟨g,q,l,k,v,p,z,n⟩ := s.tangent.broken no _ s.scale
    have ok := fixSevenfrac s g l k
    exact frac_seven q v p z (readSevenFracR r g s.nw ok s.e a)
      (readSevenFracH r g s.nw ok s.e d) (s.nonzero g n)
  obtain ⟨g,e,z,v,_⟩ := s.tangent.full s.shear s.scale sm
  have ok := fixSevenunit s g e v z
  have st := unique s.constraint (readSevenJ0J r g s.nw ok s.e j)
    (readSevenUnitR r g s.nw ok s.e a) (readSevenUnitH r g s.nw ok s.e d)
    (readSevenUnitJ r g s.nw ok s.e j) (readSevenUnitG r g s.nw ok s.e f)
  obtain ⟨f0,m0,b0,l0⟩ := s.norms
  rw [f0,m0,l0,b0] at st
  refine ⟨?_,sm⟩
  unfold Chosen
  refine ⟨?_,?_,?_,?_⟩ <;> apply Complex.ofReal_injective <;> push_cast
  · exact st.1
  · exact st.2.1
  · exact st.2.2.1
  · exact st.2.2.2

end QSR.Integration.Ord.AxisField.Lower.FastGf
