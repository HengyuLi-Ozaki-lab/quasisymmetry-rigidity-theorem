import InitialAF
import SourceRAF
import SourceJAF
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
namespace LastAF
open FaceZ





open SmallAB Equal0v EqualAD ConstAE
variable {co : ConstantsIn O} {r : Remaining} {w x d t : ResidueField O}

theorem source (g : TangentT1 h O)
    (h0 : ConstantEnd h r co w x d t (-1)) (p : Outcome m r co w x d (-1) (2/3)) :
    let a := putConstant co (m.a:ℂ)
    let b := putConstant co (m.b:ℂ)
    let l := putConstant co (m.lam:ℂ)
    Reduces O ((torque h/k h)*readW0q h r tailR) (4*a*(10*a-a*b*l/3+4*l/9*w^2)) ∧
    ∃ u0 u1 u2 v0 v1 v2 : ℂ,
      Reduces O (readW0q h r tailH) (putConstant co u0+putConstant co u1*w+putConstant co u2*w^2) ∧
      Reduces O ((torque h/k h)*readW0q h r tailJ)
        (16*a^2*(putConstant co v0+putConstant co v1*w+putConstant co v2*w^2)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have l := labels p
  have hp := congrArg (putConstant co) l.hp
  have hq := congrArg (putConstant co) l.hq
  have hr := congrArg (putConstant co) l.hr
  have hx := p.hx
  have hd := p.hd
  have hz := h0.rel
  simp only [show cst m=(m.a:ℂ)*(m.b:ℂ) from rfl,map_mul,map_sub,map_ofNat,map_zero,map_neg,map_one,map_div₀] at hp hq hr hx hd hz
  have h2 : t^2 = -1 := by linear_combination -hz
  obtain ⟨_,rf,rj,_⟩ := torqueJets g h0 p
  have e := h0.rt.mul (reduceTailR r co h0.rw h0.rx h0.rt rf rj)
  have u := reduceTailH r co h0.rw h0.rx h0.dx h0.rt rf rj
  have v := h0.rt.mul (reduceTailJ r co h0.rw h0.rx h0.dx h0.rt rf rj)
  rw [sourceR h2 hx hd hp hq hr] at e
  rw [sourceH h2 hx hd na] at u
  rw [sourceJ h2 hx hd na] at v
  refine ⟨e,H0 (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) (r.p₂ 0:ℂ) (r.p₂ 1:ℂ) (r.p₂ 2:ℂ) (r.K₀:ℂ) (r.m₂ 0:ℂ) (r.m₂ 1:ℂ) (r.m₂ 2:ℂ) (r.f₃ 0:ℂ) (r.f₃ 1:ℂ) (r.f₃ 2:ℂ) (r.f₃ 3:ℂ),
    H1 (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) (r.p₂ 0:ℂ) (r.p₂ 1:ℂ) (r.p₂ 2:ℂ) (r.K₀:ℂ) (r.m₂ 0:ℂ) (r.m₂ 1:ℂ) (r.m₂ 2:ℂ) (r.f₃ 0:ℂ) (r.f₃ 1:ℂ) (r.f₃ 2:ℂ) (r.f₃ 3:ℂ),
    H2 (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) (r.p₂ 0:ℂ) (r.p₂ 1:ℂ) (r.p₂ 2:ℂ) (r.K₀:ℂ) (r.m₂ 0:ℂ) (r.m₂ 1:ℂ) (r.m₂ 2:ℂ) (r.f₃ 0:ℂ) (r.f₃ 1:ℂ) (r.f₃ 2:ℂ) (r.f₃ 3:ℂ),
    J0 (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) (r.p₂ 0:ℂ) (r.p₂ 1:ℂ) (r.p₂ 2:ℂ) (r.K₀:ℂ) (r.m₂ 0:ℂ) (r.m₂ 1:ℂ) (r.m₂ 2:ℂ) (r.f₃ 0:ℂ) (r.f₃ 1:ℂ) (r.f₃ 2:ℂ) (r.f₃ 3:ℂ),
    J1 (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) (r.p₂ 0:ℂ) (r.p₂ 1:ℂ) (r.p₂ 2:ℂ) (r.K₀:ℂ) (r.m₂ 0:ℂ) (r.m₂ 1:ℂ) (r.m₂ 2:ℂ) (r.f₃ 0:ℂ) (r.f₃ 1:ℂ) (r.f₃ 2:ℂ) (r.f₃ 3:ℂ),
    J2 (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) (r.p₂ 0:ℂ) (r.p₂ 1:ℂ) (r.p₂ 2:ℂ) (r.K₀:ℂ) (r.m₂ 0:ℂ) (r.m₂ 1:ℂ) (r.m₂ 2:ℂ) (r.f₃ 0:ℂ) (r.f₃ 1:ℂ) (r.f₃ 2:ℂ) (r.f₃ 3:ℂ),?_,?_⟩
  · simpa only [H0,H1,H2,map_mul,map_sub,map_neg,map_add,map_pow,map_ofNat,map_div₀] using u
  · simpa only [J0,J1,J2,map_mul,map_sub,map_neg,map_add,map_pow,map_ofNat,map_div₀] using v

end LastAF
end QSR.Integration.Ord.AxisField.Lower
