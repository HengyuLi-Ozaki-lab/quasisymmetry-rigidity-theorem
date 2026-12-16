import MainTA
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
namespace CommonTA
open FaceZ





variable {F : Type} [Field F] [CharZero F] {a b l p r R z u α : F}
noncomputable def xiF {F : Type} [Field F] (a b l p r : F) := 4*p-2*b*r/a-b*l

theorem weakTop (na : a≠0) (nr : R≠0) (head : Heads a b l p r R z 1 u R) :
    40*(u^2+(R+1)^2)+z^2*(R*(xiF a b l p r+4)+8)=0 ∧
    u*(-36*u^2*R^2+20*u^2*R-36*R^4-52*R^3+4*R^2+20*R+z^2*(5*R^2+16*R+8))=0 := by
  obtain ⟨f,g⟩ := head
  unfold topR at f
  unfold topH at g
  constructor
  · unfold xiF
    apply mul_left_cancel₀ (mul_ne_zero na nr)
    linear_combination -f-z^2*R^2*(mul_div_cancel₀ (2*b*r) na)
  linear_combination g

theorem strongTop (na : a≠0) (nr : R≠0) (head : Heads a b l p r R 1 0 u 1) :
    (8*R+32)*u^2+R*(xiF a b l p r+4)+8=0 ∧
    u*((6*R^2+10*R)*u^2-(6*R^2+14*R+9))=0 := by
  obtain ⟨f,g⟩ := head
  unfold topR at f
  unfold topH at g
  constructor
  · unfold xiF
    apply mul_left_cancel₀ (mul_ne_zero na nr)
    linear_combination -f-R^2*(mul_div_cancel₀ (2*b*r) na)
  linear_combination -g

theorem middle (nz : z≠0) (e : 40*(u^2+(1+1)^2)+z^2*(1*(α+4)+8)=0)
    (f : u*(-36*u^2*1^2+20*u^2*1-36*1^4-52*1^3+4*1^2+20*1+z^2*(5*1^2+16*1+8))=0) :
    (u=0 ∧ (α+12)*z^2= -160) ∨ (u≠0 ∧ 16*u^2=29*z^2-64 ∧ 2*α= -169) := by
  by_cases n : u=0
  · left
    subst u
    exact ⟨rfl,by linear_combination e⟩
  have g := (mul_eq_zero.mp f).resolve_left n
  exact .inr ⟨n,by linear_combination -g,by
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    linear_combination 2*e+5*g⟩

theorem bounded (e : 40*(u^2+(R+1)^2)+(0:F)^2*(R*(α+4)+8)=0) :
    u^2= -(R+1)^2 := by linear_combination e/40

theorem higher (e : (8*R+32)*u^2+R*(α+4)+8=0)
    (f : u*((6*R^2+10*R)*u^2-(6*R^2+14*R+9))=0) :
    (u=0 ∧ R*(α+4)+8=0) ∨
    (u≠0 ∧ (6*R^2+10*R)*u^2=6*R^2+14*R+9 ∧
      R^2*(5+3*R)*α= -4*(36+75*R+49*R^2+9*R^3)) := by
  by_cases n : u=0
  · left
    subst u
    exact ⟨rfl,by linear_combination e⟩
  have g := (mul_eq_zero.mp f).resolve_left n
  exact .inr ⟨n,by linear_combination g,by
    linear_combination R*(5+3*R)*e - (4*R+16)*g⟩

end CommonTA
end QSR.Integration.Ord.AxisField.Lower
