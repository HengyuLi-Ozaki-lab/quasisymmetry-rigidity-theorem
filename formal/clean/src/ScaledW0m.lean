import FormsGW0m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3800000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {R : ResidueField O}

structure ScaledW0m (h : Ready u m) (O : ValuationSubring K) (η : K) : Prop where
  co : ConstantsIn O
  te : Reduces O η 0
  st : Reduces O (k h)⁻¹ 0
  sk : Reduces O (η*k h) 0
  mB : η*(W h)∈O
  mX : η*(X h)∈O
  mE : η^2*(δ (X h))∈O
  mF : η^3*(δ (δ (X h)))∈O
  mG : η^4*(δ (δ (δ (X h))))∈O
  mZ : η*(V76 h)∈O
  mM : η^2*(δ (V76 h))∈O
  mJ : η^3*(δ (δ (V76 h)))∈O
  mN : η^4*(δ (δ (δ (V76 h))))∈O

theorem scaledW0m (g : PeakDataW0l h O η R) : ScaledW0m h O η := by
  obtain ⟨z,dZ⟩ : ∃ z, Reduces O (η*V76 h) z := ⟨_,Reduces.self (⟨_,g.mv⟩:O)⟩
  have dX : Reduces O (η*X h) 1 := by rw [g.one];exact Reduces.one O
  obtain ⟨dE,dF⟩ := xjetsW1i h g.still g.me g.ne g.one g.de
  have dG := xthirdW0l g.toClockW0j
  have dp : Reduces O (η*δ η/η) (-R) := by rw [mul_div_cancel_left₀ _ g.ne];exact g.de
  obtain ⟨dM,dJ,dN⟩ := jetThirdW0l g.toClockW0j g.me g.ne vmemW1i dp dZ
  rw [←sq] at dM
  rw [←pow_succ'] at dJ dN
  exact ⟨g.co,g.te,g.st,g.sk,as_member g.bw,as_member dX,as_member dE,as_member dF,as_member dG,
    as_member dZ,as_member dM,as_member dJ,as_member dN⟩

end QSR.Integration.Ord.AxisField.Lower
