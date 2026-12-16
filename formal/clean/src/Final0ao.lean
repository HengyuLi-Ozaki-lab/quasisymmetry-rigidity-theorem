import Final0an
import Rates0ao
import Limit0ao
import Obstruct0ao
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Finite0ao
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}

variable {α β γ r N η θ : ℝ} {z : K}

theorem Balance.exact (g : Balance h O z r α N η) : Exact h z r := by
  obtain ⟨he,hn,hx⟩ := g.rates
  refine ⟨g.pn,hx,g.dz,?_⟩
  rw [g.dy,he,hn,map_one,map_div₀,map_ofNat,map_ofNat]
  ring

theorem regular (r : Remaining) (rows : FieldRows h r)
    (closed : intrinsic h=L h 3) (rank : Algebra.trdeg ℂ (intrinsic h)≤1)
    (co : ConstantsIn O) (mk : k h∈O) (mp : P h∈O) (df : δ (U₀ h)∈O)
    (pd : P h^2-realInclusion α*U₀ h-realInclusion β*P h=realInclusion γ)
    (dy : δ (mass h) = -2*realInclusion N*q68 h*U₀ h+realInclusion η*P h+realInclusion θ)
    (na : α≠0) : δ (P h)∈O := by
  by_contra out
  obtain ⟨sk,dx,dg,_,ny⟩ := Finite0an.center_of_pole r rows closed rank co mk mp df out
  have g := centered co mk mp df out sk dx dg ny pd dy na
  exact g.finish m.lam r.K₀ (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (g.exact.obstruct r rows)

end QSR.Integration.Ord.AxisField.Lower.Finite0ao
