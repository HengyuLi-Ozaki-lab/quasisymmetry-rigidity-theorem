import OriginAG
import WeightAG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAG
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


noncomputable def Projection (h : Ready u m) (O : ValuationSubring K) (s : ℂ) : Prop :=
  let x := originX h
  let y := originY h
  let H := shift h s
  let A := originA h s
  let E := originE h s
  let η := (X h)⁻¹
  ∀ R : K, A/R∈O → H/R∈O → x^3/R∈O → x*E/R∈O →
    y/R∈O ∧ Tiny134 O R (4*y+6*H+x*E+4*x^3) ∧
    Tiny134 O R (η*δ y-4*y+2*x^3) ∧ Tiny134 O R (η*δ H-4*H)

theorem project (co : ConstantsIn O) (g : Chart h O s) : Projection h O s := by
  unfold Projection
  intro x y H A E η R wA wH w3 wE
  have px : x-2=P h := by dsimp only [x,originX];ring
  have nH : (E-H)/4=centre h s := by change (E-(E-4*centre h s))/4=centre h s;ring
  have q : y+2*x = η*δ (P h) := by dsimp only [y,originY,η,x];ring
  have t : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have t4 : δ (4:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
  have dq : η*δ y+2*(y+2*x) = η*δ (η*δ (P h)) := by
    rw [q]
    change η*δ (η*δ (P h)-2*(P h+2)) + _ = _
    rw [map_sub,Derivation.leibniz _ (2:K),map_add,t,smul_eq_mul,smul_eq_mul]
    ring
  have dH : η*δ H=(2-centre h s)*E-4*(η*δ (centre h s)) := by
    change η*δ (E-4*centre h s)=_
    have de : η*δ E=(2-centre h s)*E := g.dE
    rw [map_sub,Derivation.leibniz _ (4:K),t4,smul_eq_mul,smul_eq_mul]
    linear_combination de
  obtain ⟨u,v⟩ := bound co g.redH g.redX g.redE g.redY wH w3 wE (by
    change Tiny134 O R (eqB2g (x-2) ((E-H)/4) E (y+2*x))
    rw [px,nH,q]
    exact rescale g.nzA wA g.redB)
  refine ⟨u,v,?_,?_⟩
  · apply slopeQ co g.redH g.redX g.redE wH wE u
    change Tiny134 O R (eqQ2g (x-2) ((E-H)/4) E (y+2*x) (η*δ y + 2*(y+2*x)))
    rw [px,nH,dq,q]
    exact rescale g.nzA wA g.redQ
  · rw [dH]
    have j := slopeH co g.redH g.redX g.redE wH (M:=η*δ (centre h s)) (by
      change Tiny134 O R (eqM2g (x-2) ((E-H)/4) E (η*δ (centre h s)))
      rw [px,nH]
      exact rescale g.nzA wA g.redM)
    change Tiny134 O R ((2-(E-H)/4)*E-4*(η*δ (centre h s))-4*H) at j
    rwa [nH] at j

end QSR.Integration.Ord.AxisField.Lower.OriginAG
