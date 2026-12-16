import Obstruction130
import Chart130
import Rates130
import Field130
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 56000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem graph130 {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ : ResidueField O} {i : ℂ}
    (rows : FieldRows h r) (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (drive : Drive100 h r O η i b d u₁)
    (drifts : Drifts101 h O i d u₁ z₂ u₂)
    (sol : InChart102 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ)
    (v0 : z₂/d^2=0) (t0 : u₁/d=0) (g0 : putConstant co (m.a:ℂ)*γ/(2*d)=0) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let G := a*ρ/(2*A*J)
    ∀ (t μ : ResidueField O), G ≠ 0 → Reduces O (T/G) t → Reduces O (E/G) 0 →
      Reduces O (G^2/E) μ → μ ≠ 0 →
      let v₁ := (ρ^2*δ^[2] Z/Z)/G
      let H := defect129 G Z (test126 G (T/G) (G^2/E) (E/G^2)) (T/G) (E/G^2)
        (correct129 h r i (T/G) (E/G^2))
      ∀ β R : K, β ∈ intrinsic h → R ∈ O →
        Error130 O G ((2+G*R)*(v₁-β)) →
        Error130 O G (4*(ρ*δ (v₁-β))-G^2*H) → False := by
  intro a A Z J ρ E T G t μ ng st1 se tiny nμ v₁ H β R mb ir piv eq
  obtain ⟨_,_,_,_,sg,_⟩ := lifts102 h r chart pt
  rw [g0] at sg
  have hs := Error130.pivot co piv sg ir
  obtain ⟨_,_,_,mv,_,mg⟩ := memory102 h r chart
  have ms : v₁-β ∈ intrinsic h := sub_mem (div_mem mv mg) mb
  have four : (4:K) ∈ O := natCast_mem O.toSubring 4
  apply obstruction130 h r rows st tan hw hu nx sm chart pt drive drifts sol
    v0 t0 g0 t μ ng st1 se tiny nμ (v₁-β) 4 1 1 ms hs four (Reduces.one O) one_ne_zero
  rw [one_mul]
  exact eq

end QSR.Integration.Ord.AxisField.Lower

