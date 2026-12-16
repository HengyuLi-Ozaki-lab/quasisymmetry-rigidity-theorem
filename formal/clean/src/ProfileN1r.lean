import TransN1r
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {e : K}

def SpecialN1r (m : Mark Ω B Ψ) (r : Remaining) : Prop :=
    4*(r.p₂ 0:ℂ)-2*(m.b:ℂ)*(r.p₂ 2:ℂ)/(m.a:ℂ)-(m.b:ℂ)*(m.lam:ℂ)=12 ∧
    r.p₂ 1=0 ∧ 2*(r.p₂ 0:ℂ)-4*(m.b:ℂ)*(r.p₂ 2:ℂ)/(m.a:ℂ)+(m.b:ℂ)*(m.lam:ℂ)-5=0

theorem profileN1r (r : Remaining) (co : ConstantsIn O) (tw : Transcendental ℂ (W h))
    (base : ∀ z ∈ FW1g h, z∈O) {w : ResidueField O} (hw : Reduces O (W h) w)
    (f : ((12:ResidueField O) - (4*putConstant co (r.p₂ 0:ℂ) -
      2*putConstant co (m.b:ℂ)*putConstant co (r.p₂ 2:ℂ)/putConstant co (m.a:ℂ) -
      putConstant co (m.b:ℂ)*putConstant co (m.lam:ℂ)))*w^2 -
      6*putConstant co (m.b:ℂ)*putConstant co (r.p₂ 1:ℂ)*w+
      putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ)*(2*putConstant co (r.p₂ 0:ℂ)-
        4*putConstant co (m.b:ℂ)*putConstant co (r.p₂ 2:ℂ)/putConstant co (m.a:ℂ)+
        putConstant co (m.b:ℂ)*putConstant co (m.lam:ℂ)-5)=0) : SpecialN1r m r := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  let a := (m.a:ℂ)
  let b := (m.b:ℂ)
  let p := (r.p₂ 0:ℂ)
  let q := (r.p₂ 1:ℂ)
  let s := (r.p₂ 2:ℂ)
  let l := (m.lam:ℂ)
  have ha : a≠0 := Complex.ofReal_ne_zero.mpr m.a_ne
  have hb : b≠0 := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  have tr : Transcendental ℂ w := transN1r co tw base hw
  have rel : putConstant co (12-(4*p-2*b*s/a-b*l))*w^2+
      putConstant co (-(6*b*q))*w+putConstant co (a*b*(2*p-4*b*s/a+b*l-5))=0 := by
    simp only [map_add,map_sub,map_div₀,map_mul,map_neg,map_ofNat,neg_mul,←sub_eq_add_neg]
    exact f
  obtain ⟨c₁,c₂,c₃⟩ := quadTransN1r (A:=12-(4*p-2*b*s/a-b*l)) (B:=-(6*b*q))
    (C₀:=a*b*(2*p-4*b*s/a+b*l-5)) tr rel
  exact ⟨(sub_eq_zero.mp c₁).symm,Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp (neg_eq_zero.mp c₂)).resolve_left (mul_ne_zero (by norm_num : (6:ℂ)≠0) hb)),
    (mul_eq_zero.mp c₃).resolve_left (mul_ne_zero ha hb)⟩

end QSR.Integration.Ord.AxisField.Lower
