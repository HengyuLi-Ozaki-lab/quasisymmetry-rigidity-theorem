import Assembly119
import Residual120
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem observed120 {co : ConstantsIn O} {v b d w t μ : ResidueField O} {i : ℂ}
    (rows : FieldRows h r) (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := a*ρ/(2*A*J)
    let c := algebraMap ℂ K i*a^2*A/Z
    let n := a^2/(A*Z^2)
    let C := 2*ρ*X h/E
    let N := 1+J/Z-a*W h/Z+c
    let I := algebraMap ℂ K i
    Seed110 O ρ E T V U F L G G 0 t 1 → G ≠ 0 → Reduces O (G^2/E) μ →
    Reduces O C 1 →
    N ∈ intrinsic h ∧ C ∈ intrinsic h ∧ Reduces O N 1 ∧
    Reduces O ((ρ*δ N+N-1)/E) 0 ∧ Reduces O ((ρ*δ C+C-1)/E) 0 ∧
    Reduces O ((V+2*T+G)/E) ((1-μ*t*(1+2*t))/2) ∧
    ∃ p₀ p₁ h₀, Shift114 h O ρ E G 0 p₀ ∧ Shift114 h O ρ E G 1 p₁ ∧
      Shift114 h O ρ E G 0 h₀ ∧
      Reduces O (((V+2*T+U+G)/E-(N+T+p₀+p₁))/E) 0 ∧
      Reduces O (((F-L+V*T-U+G*V)/E-(-1+3*T+4*G+h₀))/E) (μ*t*(1+2*t)) ∧
      Reduces O (((T*F+2*V*U+L)/E-(-8*T-4*G+3*E))/E) (-5*μ*t*(1+2*t)) := by
  intro a A Z J ρ E T V U F L G c n C N I s ng tiny rc
  obtain ⟨mn,mc,rn,dn,dc,jy,a1,a2,a3,a4,a5,top⟩ :=
    observed119 h r rows st tan hw hu nx sm chart s ng tiny rc
  exact ⟨mn,mc,rn,dn,dc,
    residual120 h r st tan hw hu nx sm chart s ng tiny rc jy a1 a2 a3 a4 a5 top⟩

end QSR.Integration.Ord.AxisField.Lower

