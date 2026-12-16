import Top83
import Slope83
import Speed83
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

theorem measured_scale83 (sel : Selected80 h 3) :
    ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η τ : K),
      Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧
      (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
       AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Vertical71 h O η ∧
      X h ≠ 0 ∧ Reduces O (η/(k h)⁻¹^2) 0 ∧ Fast80 h O co η v 3 ∧
      Speed83 h O η τ := by
  rcases sel with ⟨e,_⟩|⟨e,_⟩|⟨_,O,co,w,v,η,st,hw,hu,_,ind,g,_,fast,_,_,nx,_,_,_,_,rest⟩
  · exfalso; exact (by decide : (3 : Fin 7) ≠ 0) e
  · exfalso; exact (by decide : (3 : Fin 7) ≠ 1) e
  rcases rest with ⟨e,_⟩|⟨sm,mode⟩
  · exfalso; exact (by decide : (3 : Fin 7) ≠ 2) e
  have old := mode
  obtain ⟨b,d,f,z,q,t,l,su,hb,hd,_,_,_,_,hp,_,_,_,_,_,_,_,_,_,_,_,_,m0⟩ := old
  rcases m0 with ⟨_,eb,ed,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  · subst b d
    obtain ⟨τ,gg⟩ := choose_speed83 h co st nx g.ne su hb hd hp
    exact ⟨O,co,w,v,η,τ,st,hw,hu,ind,g,(fast sm).1,nx,sm,mode,gg⟩
  · exfalso; exact (by decide : (3 : Fin 7) ≠ 4) e
  · exfalso; exact (by decide : (3 : Fin 7) ≠ 5) e
  · exfalso; exact (by decide : (3 : Fin 7) ≠ 6) e

end QSR.Integration.Ord.AxisField.Lower
