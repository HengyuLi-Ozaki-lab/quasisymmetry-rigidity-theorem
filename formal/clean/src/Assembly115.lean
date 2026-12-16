import Assembly114
import Modes115
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem observed115 {co : ConstantsIn O} {v b d w t : ResidueField O} {i : ℂ}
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
    Seed110 O ρ E T V U F L G G 0 t 1 → G ≠ 0 → Reduces O (G^2/E) 0 →
    Reduces O C 1 →
    N ∈ intrinsic h ∧ C ∈ intrinsic h ∧ Reduces O N 1 ∧
    Reduces O ((ρ*δ N+N-1)/E) 0 ∧ Reduces O ((ρ*δ C+C-1)/E) 0 ∧
    Reduces O ((J/Z)*G/E) 0 ∧
    Mode114 h O ρ E G 1 c ∧ Mode114 h O ρ E G 2 n ∧
    Mode114 h O ρ E G 1 (a*W h/Z) ∧
    Mode114 h O ρ E G 1 (I*a/Z*read55 h r part101H2) ∧
    Mode114 h O ρ E G 1 (a/Z*read55 h r part101H5) ∧
    Top114 h O ρ E G Z (disc94 h r) a I (read55 h r topP106) (read55 h r topH106)
      (read55 h r topG106) := by
  intro a A Z J ρ E T V U F L G c n C N I s ng tiny rc
  obtain ⟨mn,mc,rn,dn,dc,jy,a1,a2,a3,a4,a5⟩ :=
    modes115 h r st tan hw hu nx sm chart s ng tiny rc
  exact ⟨mn,mc,rn,dn,dc,jy,a1,a2,a3,a4,a5,
    top114 h r rows st tan hw hu nx sm chart s ng tiny jy⟩

end QSR.Integration.Ord.AxisField.Lower

