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

variable {η c z a b d e : K} {w : ResidueField O}

theorem necessary (co : ConstantsIn O) (C L R S H I : ℂ) (P : Block)
    (pf : P.f=0)
    (tr : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
          Transcendental ℂ w)
    (q : Stage h O η c z a b d e (putConstant co C) (w^2)
      (putConstant co H+putConstant co I*w^2) (putConstant co L) (putConstant co R) (putConstant co S))
    (g : LogW1e h O η) (rate : Reduces O (2*η*X h) (-(2*w^2)))
    (dz : Pair74 h O η 1 (w^2) (2*w^2*(w^2+putConstant co C)))
    (s : Reduces O (k h^2*row0 c z a b d e) (P.ev (putConstant co) (w^2))) :
    P.e=0 ∧ L*I+R*I+4*P.d=0 ∧
    12*C^2*(4*C*L*I+3*C*R*I+24*C*P.d+8*L*H+6*R*H+3*S*I+12*P.b)=0 := by
  let M := P.rI C L R S H I
  let N := M.rII C L R H I
  let U := N.rIII C L H I
  let ι := putConstant co
  have v := q.shiftAll co g rate s (P.differential co dz) (dz.times (M.differential co dz))
    ((square dz).times (N.differential co dz)) ((square dz).times (U.differential co dz))
    (P.pass1 ι _ C L R S H I pf) (M.pass2 ι _ C L R H I rfl) (N.pass3 ι _ C L H I rfl)
    (U.pass4 ι _ C)
  let J := P.result C L R S H I
  obtain ⟨a0,a1,a2⟩ := J.topThree co tr v
  obtain ⟨f0,f1,f2⟩ := P.consequences C L R S H I
  change J.f=_ at f0
  change J.e=_ at f1
  change J.a=_ at f2
  rw [a0] at f0
  have e := (mul_eq_zero.mp f0.symm).resolve_left (by norm_num)
  rw [a1,e,mul_zero,zero_add] at f1
  rw [e,mul_zero,zero_add] at f2
  exact ⟨e,(mul_eq_zero.mp f1.symm).resolve_left (by norm_num),f2.symm.trans a2⟩

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
