import CheckG114
import CheckH114
import CheckP114
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem combine114 {co : ConstantsIn O} {v b d w : ResidueField O} {i : ℂ}
    (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let G := a*ρ/(2*A*J)
    let D := disc94 h r
    let I := algebraMap ℂ K i;
    E ≠ 0 → Reduces O E 0 → Reduces O G 0 →
    Reduces O (ρ*δ J/J) 0 → Reduces O (ρ^2*δ^[2] Z/Z) 0 → Reduces O (ρ^2*δ^[2] J/J) 0 →
    Small106 h r O η E 1 (read55 h r topP106+read55 h r lowP109+read55 h r linP114) →
    Small106 h r O η E 2 (read55 h r topH106+read55 h r lowH109+read55 h r linH114) →
    Small106 h r O η E 3 (read55 h r topG106+read55 h r lowG109+read55 h r linG114) →
    (∃ p₀ p₁ h₀, Shift114 h O ρ E G 0 p₀ ∧ Shift114 h O ρ E G 1 p₁ ∧
      Shift114 h O ρ E G 0 h₀ ∧
      Reduces O ((2*a*(ρ^1*read55 h r linP114/D/Z)+(p₀+p₁))/E) 0 ∧
      Reduces O ((-2*I*a*(ρ^2*read55 h r linH114/D/Z)+h₀)/E) 0 ∧
      Reduces O (2*a*(ρ^3*read55 h r linG114/D/Z)/E) 0) →
    Top114 h O ρ E G Z D a I (read55 h r topP106) (read55 h r topH106)
      (read55 h r topG106) := by
  intro a A Z J ρ E G D I ne re _ rt rv ru sp sh sg shifts
  obtain ⟨p₀,p₁,h₀,ps₀,ps₁,hs₀,pl,hl,gl⟩ := shifts
  obtain ⟨lp,lh⟩ := extraPH109 h r st tan hw hu nx sm chart ne re rt rv ru
  have lg := extraG109 h r st tan hw hu nx sm chart ne re rt rv ru
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have ri : Reduces O I (putConstant co i) := co.specialize _
  have p := (two.mul ra).mul (normal106 h r chart 1 _ sp)
  have q := ((two.neg.mul ri).mul ra).mul (normal106 h r chart 2 _ sh)
  have y := (two.mul ra).mul (normal106 h r chart 3 _ sg)
  -- The shift is added to the linear part, hence subtracted from the top.
  refine ⟨p₀,p₁,h₀,ps₀,ps₁,hs₀,?_,?_,?_⟩
  · convert (p.sub lp).sub pl using 1 <;> ring
  · convert (q.sub lh).sub hl using 1 <;> ring
  · convert (y.sub lg).sub gl using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
