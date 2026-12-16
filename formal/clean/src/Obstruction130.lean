import Error130
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 56000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem obstruction130 {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ : ResidueField O} {i : ℂ}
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
      let H := defect129 G Z (test126 G (T/G) (G^2/E) (E/G^2)) (T/G) (E/G^2)
        (correct129 h r i (T/G) (E/G^2))
      ∀ (s e q : K) (c : ResidueField O), s ∈ intrinsic h → Error130 O G s →
        e ∈ O → Reduces O q c → c ≠ 0 →
        Error130 O G (e*(ρ*δ s)-q*(G^2*H)) → False := by
  intro a A Z J ρ E T G t μ ng st1 se tiny nμ H s e q c ms hs ie uq nc eq
  have deny := (physical129 h r rows st tan hw hu nx sm chart pt drive drifts sol
    v0 t0 g0 t μ ng st1 se tiny nμ).2
  obtain ⟨_,_,_,_,nd,_,_,_,_,_,_,_,_,_,_,rate,_⟩ := chart
  have scale : Reduces O (η/ρ) d := by
    unfold ρ
    rw [div_div_eq_mul_div]
    exact rate
  exact deny (balance130 h tan nd scale ng ms hs ie uq nc eq)

end QSR.Integration.Ord.AxisField.Lower

