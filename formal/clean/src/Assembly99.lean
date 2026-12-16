import Alternatives99
import Flow99
import Rates99
import Scale99
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def Choices99 (O : ValuationSubring K) (η : K) (a d u₁ z₂ γ : ResidueField O) :=
  let t := u₁/d
  let v := z₂/d^2
  let G := a*γ/(2*d)
  let B := v+t+G
  let P := v-1
  Pair74 h O η 1 t (d*(-(1+t)*B+t*G)) ∧
  Pair74 h O η 1 B (d*(-(1+t+2*P)*B)) ∧
  Pair74 h O η 1 G (d*(-(P+t)*G)) ∧
  P*(2*B+G*t+2*t*(t+1))=0 ∧ G*P*(B+t)=0 ∧
  ((B=0 ∧ t= -1-G ∧ P=0) ∨ (B=0 ∧ t=0 ∧ P= -1-G) ∨
    (B= -t ∧ G= -2*t ∧ G ≠ 0 ∧ P= -1))

theorem fixed99 (co : ConstantsIn O) (g : Tangent69 h O η)
    {w v : ResidueField O} (hw : Reduces O (W h) w)
    (fast : Fast80 h O co η v 4) : Pair74 h O η 1 w 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hs,ds,hp,hq,_,_,_,_,_,_,_,_,hl,_⟩ := fast
  have cw : q68 h + W h ^ 2 ∈ O :=
    O.add_mem _ _ (O.mul_mem _ _ (co (m.a:ℂ)) (co (m.b:ℂ))) (pow_mem (as_member hw) 2)
  have mw := O.sub_mem (as_member hs) cw
  rw [S74,add_sub_cancel_left] at mw
  exact (wrates79 h g hw mw hs ds hp hq hl).1

theorem choices99 (rank : Algebra.trdeg ℂ (intrinsic h) = 3)
    {w v b d u₁ z₂ u₂ γ z₃ u₃ : ResidueField O}
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : Reduces O (W h) w)
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
           AlgebraicIndependent ℂ ![w,v])
    (vert : Vertical71 h O η) (fast : Fast80 h O co η v 4) {i : ℂ}
    (chart : Chart95 h r O co v η i b d) (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (pZ : Reduces O (η^3*δ^[3] (big95 h i)/big95 h i) z₃)
    (pJ : Reduces O (η^3*δ^[3] (little95 h i)/little95 h i) u₃)
    (sys : System98 (putConstant co (m.a:ℂ)) d u₁ z₂ u₂ γ z₃ u₃) :
    Choices99 h O η (putConstant co (m.a:ℂ)) d u₁ z₂ γ := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have hi : AlgebraicIndependent ℂ ![w,v] := ind
  have tw : Transcendental ℂ w := hi.transcendental 0
  have dw := fixed99 h co g hw fast
  obtain ⟨l,_,rd,re,rz,ru,rg⟩ := rates99 h r g vert.1 chart pt pZ pJ
  obtain ⟨_,_,_,nx,nd,_,_,_,_,_,_,_,_,_,_,_,_,_,dx⟩ := chart
  obtain ⟨dt,dv,du,dg,p,q,f⟩ :=
    scale99 h nd (Pair74.cst co (m.a:ℂ)) rd re rz ru rg sys
  obtain ⟨t',b',e₁,e₂⟩ := flow99 h co g nd dt dv du dg p q f
  exact ⟨t',b',dg,e₁,e₂,alternatives99 h rank co st g tw dw dx
    (mul_ne_zero two_ne_zero nx) nd t' b' dg (by ring) e₁ e₂⟩

theorem measured_choices99 (rows : FieldRows h r) (sel : Selected80 h 4) :
    ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K)
      (i : ℂ) (b d u₁ z₂ u₂ γ z₃ u₃ : ResidueField O),
      Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧
      (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
       AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Vertical71 h O η ∧
      X h ≠ 0 ∧ Reduces O (η/(k h)⁻¹^2) 0 ∧ Fast80 h O co η v 4 ∧
      Size94 h r O η ∧ Chart95 h r O co v η i b d ∧ Points96 h O η i u₁ z₂ u₂ γ ∧
      Reduces O (η^3*δ^[3] (big95 h i)/big95 h i) z₃ ∧
      Reduces O (η^3*δ^[3] (little95 h i)/little95 h i) u₃ ∧
      System98 (putConstant co (m.a:ℂ)) d u₁ z₂ u₂ γ z₃ u₃ ∧
      Choices99 h O η (putConstant co (m.a:ℂ)) d u₁ z₂ γ := by
  have rank : Algebra.trdeg ℂ (intrinsic h) = 3 := by
    rcases sel with ⟨e,_⟩|⟨e,_⟩|⟨rank,_⟩
    · exact False.elim ((by decide : (4 : Fin 7) ≠ 0) e)
    · exact False.elim ((by decide : (4 : Fin 7) ≠ 1) e)
    exact rank
  obtain ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys⟩ := measured_system98 h r rows sel
  exact ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,choices99 h r rank co st g hw ind vert fast chart pt pZ pJ sys⟩

end QSR.Integration.Ord.AxisField.Lower
