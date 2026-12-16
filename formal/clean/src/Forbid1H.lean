import Propagate1H
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1

noncomputable def firstBlock (a b c l d t : ℂ) : Block :=
  let F := linF c l d t
  let i := j1 a b l t+3*t^4
  ⟨eConst c (j0 a b l t), eOne c a t (a*(l-2*t)) i (r0 a b l t) (h0 a b l t) F,
   eTwo c t i (j2 t) (r1 a b l t) (h1 a t) F, eThree c (j2 t),0⟩

theorem mapFirst {E : Type} [_root_.Field E] (ι : ℂ →+* E) (a b c l d t : ℂ) (z : E) :
    (firstBlock a b c l d t).ev ι z=eData (ι a) (ι b) (ι c) (ι l) (ι d) (ι t) z := by
  simp only [firstBlock,Block.ev,eData,eConst,eOne,eTwo,eThree,linF,cubic,mapJ0,mapJ1,mapJ2,
    mapH0,mapH1,mapR0,mapR1,map_mul,map_add,map_sub,map_ofNat,map_pow,map_neg,map_zero,zero_mul,add_zero]

def Forbidden (P : Block) (C L R S H I : ℂ) : Prop :=
  P.e=0 ∧ L*I+R*I+4*P.d=0 ∧
    12*C^2*(4*C*L*I+3*C*R*I+24*C*P.d+8*L*H+6*R*H+3*S*I+12*P.b)=0

theorem reject (a b c l d t : ℂ) (na : a≠0) (nb : b≠0) (nc : c≠0) (cab : c=a*b)
    (bal : a*d=c*(2*c*t^2-c*t*l-2*a*t+2*a*l))
    (bad : Forbidden (firstBlock a b c l d t) c (rowL a c l d (c*t)) (gradB a c l d (c*t))
       (gradC c l d (c*t)) (h0 a b l t) (h1 a t)) : False := by
  obtain ⟨x,y,v⟩ := bad
  change 4*c*(-33*t^2)=0 at x
  have tt : t=0 := by
    by_contra n
    exact mul_ne_zero (mul_ne_zero (by norm_num) nc)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ n)) x
  subst t
  have dd : d=2*c*l := by
    apply mul_left_cancel₀ na
    linear_combination bal
  subst d
  have s := spectrum a b l (mul_ne_zero na nb)
  have q : (firstBlock a b c l (2*c*l) 0).d= -8*c*a*l := by
    simp only [firstBlock,eTwo,linF,h1,j2,s.1,s.2.1]
    ring
  rw [q] at y
  have ll : l=0 := by
    have obs : 24*c*a*l=0 := by
      unfold rowL gradB h1 at y
      linear_combination y
    exact (mul_eq_zero.mp obs).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) nc) na)
  subst l
  have i : h0 a b 0 0= -3*c*a := by
    unfold h0
    rw [div_eq_iff (mul_ne_zero (by norm_num) nb)]
    unfold polyrhsH
    rw [cab]
    ring
  have z : (firstBlock a b c 0 (2*c*0) 0).b=2*c*a^2 := by
    simp only [firstBlock,eOne,linF,i,s.2.1,s.2.2]
    ring
  rw [q,z,i] at v
  unfold gradB gradC rowL h1 at v
  have final : -48*c^3*a^2=0 := by linear_combination v
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nc)) (pow_ne_zero _ na) final

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
