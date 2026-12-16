import FixedTc
import AlgebraGf
import TwoFracRTc
import TwoFracHTc
import TwoJ0JTc
import TwoUnitRTc
import TwoUnitHTc
import TwoUnitGTc
import SevenFracRTc
import SevenFracHTc
import SevenJ0JTc
import SevenUnitRTc
import SevenUnitHTc
import SevenUnitGTc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastTc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}
variable {r : Remaining}


variable {ρ E ξ : ℂ}

theorem Site.realPart (s : Site h r O w x t ρ E ξ) (v : ℝ)
    (z : cf m r w-(v:ℂ)=6*cd m r w) :
    Label0z.D m r=0 ∧ tcF m r=v := by
  rw [s.norms.1,s.extra.2] at z
  have q : w^2= -Complex.ofRealHom (m.a*m.b) := by
    rw [s.sq,neg_mul];exact congrArg Neg.neg (Complex.ofReal_mul ..).symm
  have j : ((tcF m r-v:ℝ):ℂ)=w*((6*(Label0z.D m r/m.a):ℝ):ℂ) := by
    simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
    rw [z];ring
  have f := BoundedGn.imaginary Complex.ofRealHom m.laws.elliptic q _ j
  rw [f,Complex.ofReal_zero,mul_zero] at j
  exact ⟨(div_eq_zero_iff.mp ((mul_eq_zero.mp f).resolve_left (by norm_num))).resolve_right m.a_ne,
    sub_eq_zero.mp (Complex.ofReal_eq_zero.mp j)⟩

def TwoLabels (m : Mark Ω B Ψ) (r : Remaining) : Prop :=
  Bound0y.diff m r= -2 ∧ Label0z.D m r=0 ∧ tcF m r= -6 ∧ Label0z.M m r=4-2*tbB m r

def SevenLabels (m : Mark Ω B Ψ) (r : Remaining) : Prop :=
  Bound0y.diff m r=59/64 ∧ Label0z.D m r=0 ∧ tcF m r=24363/4096 ∧
  120405913600*Label0z.M m r= -(179400564320*tbB m r+161457278400*(m.b*m.lam)+117318987029)

theorem two_labels (s : Two h r O w x t) (rows : FieldRows h r) :
    TwoLabels m r ∧ short h O (X h-c x) ∧ short h O (torque h/k h-c t) := by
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
    exact FastGf.frac_two q v p z (readTwoFracR r g s.nw ok s.e a)
      (readTwoFracH r g s.nw ok s.e d) (s.nonzero g n)
  obtain ⟨g,e,z,v,_⟩ := s.tangent.full s.shear s.scale sm
  have ok := fixTwounit s g e v z
  have J := readTwoJ0J r g s.nw ok s.e j
  have R := readTwoUnitR r g s.nw ok s.e a
  have H := readTwoUnitH r g s.nw ok s.e d
  have G := readTwoUnitG r g s.nw ok s.e f
  obtain ⟨dz,fz⟩ := s.realPart (-6) (by push_cast;linear_combination -J/48)
  have ez : cm m r w=4-2*cb m r w := by
    linear_combination J/48+(18*cb m r w-23*cl m w-200)*R/9+(9*cb m r w+7*cl m w-63)*H/18+G/48
  rw [s.norms.2.1,s.extra.1] at ez
  have d0 := s.dif
  exact ⟨⟨by apply Complex.ofReal_injective;push_cast;exact d0,dz,fz,by exact_mod_cast ez⟩,sm⟩

theorem seven_labels (s : Seven h r O w x t) (rows : FieldRows h r) :
    SevenLabels m r ∧ short h O (X h-c x) ∧ short h O (torque h/k h-c t) := by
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
    exact FastGf.frac_seven q v p z (readSevenFracR r g s.nw ok s.e a)
      (readSevenFracH r g s.nw ok s.e d) (s.nonzero g n)
  obtain ⟨g,e,z,v,_⟩ := s.tangent.full s.shear s.scale sm
  have ok := fixSevenunit s g e v z
  have J := readSevenJ0J r g s.nw ok s.e j
  have R := readSevenUnitR r g s.nw ok s.e a
  have H := readSevenUnitH r g s.nw ok s.e d
  have G := readSevenUnitG r g s.nw ok s.e f
  obtain ⟨dz,fz⟩ := s.realPart (24363/4096) (by push_cast;linear_combination -J/48)
  have ez : 120405913600*cm m r w= -(179400564320*cb m r w+161457278400*cl m w+117318987029) := by
    linear_combination 120405913600*(J/48+5*(6888*cb m r w-5945*cl m w+113653)*R/1175839+(640*cb m r w-205*cl m w+27959)*H/57358-1280*G/86037)
  rw [s.norms.2.1,s.extra.1,s.norms.2.2.2] at ez
  have d0 := s.dif
  exact ⟨⟨by apply Complex.ofReal_injective;push_cast;exact d0,dz,fz,by exact_mod_cast ez⟩,sm⟩

end QSR.Integration.Ord.AxisField.Lower.FastTc
