import FlowW2
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

def ConditionW2 (O : ValuationSubring K) (co : ConstantsIn O)
    (v t p c q e : ResidueField O) : Prop :=
  let a := putConstant co (m.a:ℂ)
  let z := t*v
  let H := a^2*p+z^2*c
  FaceW2 h O co v t p c q e ∧
  v*z*(c-2) ≠ 0 ∧ Pair74 h O (X h)⁻¹ 1 H ((2-3*p)*H) ∧
  (a^2+z^2 ≠ 0 → c=p → e=q ∧ q=(2-3*p)*p) ∧
  (a^2+z^2 ≠ 0 → q=0 → e=0 →
    (p=0 ∧ (c=0 ∨ c=1)) ∨ (3*p=2 ∧ (c=0 ∨ 3*c=2)))

def MeasuredW2 : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v t p c q e : ResidueField O),
    Tangent69 h O (X h)⁻¹ ∧ Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧
    Reduces O (U h) v ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ ConditionW2 h O co v t p c q e

theorem measuredW2 (r : Remaining) (rows : FieldRows h r) (sel : Selected80 h 2) :
    MeasuredW2 h := by
  rcases sel with ⟨e,_⟩|⟨e,_⟩|⟨_,O,co,w,v,η,st,hw,hu,ctrl,ind,g,_,_,_,bd,nx,b,y,ny,hy,rest⟩
  · exact False.elim ((by decide : (2 : Fin 7) ≠ 0) e)
  · exact False.elim ((by decide : (2 : Fin 7) ≠ 1) e)
  rcases rest with ⟨_,ns⟩|⟨_,fast⟩
  · obtain ⟨tan,t,s,nt,ns',ht,hs⟩ := clockW2 h ctrl g nx b bd ns ny hy
    obtain ⟨p,c,q,e,f⟩ := faceW2 h r rows co st nx tan hw hu ht hs nt ns'
    exact ⟨O,co,w,v,t,p,c,q,e,tan,st,hw,hu,ind,f,
      mul_ne_zero (mul_ne_zero f.nv (mul_ne_zero f.nt f.nv)) (sub_ne_zero.mpr f.moving),
      radialW2 h f,straightW2 h tan f,staticW2 h tan f⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mode⟩ := fast
  rcases mode with ⟨i,_⟩|⟨i,_⟩|⟨i,_⟩|⟨i,_⟩
  · exact False.elim ((by decide : (2 : Fin 7) ≠ 3) i)
  · exact False.elim ((by decide : (2 : Fin 7) ≠ 4) i)
  · exact False.elim ((by decide : (2 : Fin 7) ≠ 5) i)
  · exact False.elim ((by decide : (2 : Fin 7) ≠ 6) i)

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_flowW2 (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ MeasuredW2 h := by
  obtain ⟨Ω,B,p,ψ,u,dom,eq,qs,m,r,h,sec,rows,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sel⟩ := w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,measuredW2 h r rows sel⟩

end QSR.Integration
