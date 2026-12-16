import All109
import Denominator109
import Offset109
import Subtract109
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 42000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem full109 {co : ConstantsIn O} {v b d w e g : ResidueField O} {i : ℂ} {σ : K}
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
    let G := a*ρ/(2*A*J)
    let D := disc94 h r
    let I := algebraMap ℂ K i;
    E ≠ 0 → Reduces O E 0 → Reduces O T 0 → Reduces O V 0 → Reduces O U 0 →
    Reduces O (E/σ) e → Reduces O (G/σ) g →
    Reduces O (2*a*(ρ^1*read55 h r topP106/D/Z)/σ) 0 ∧
    Reduces O (-2*I*a*(ρ^2*read55 h r topH106/D/Z)/σ) (3*e) ∧
    Reduces O (2*a*(ρ^3*read55 h r topG106/D/Z)/σ) e := by
  intro a A Z J ρ E T V U G D I ne re rt rv ru se sg
  have scale : Reduces O (η/ρ) d := by
    unfold ρ
    rw [div_div_eq_mul_div]
    exact chart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have den := denominator109 h r chart scale sg
  obtain ⟨lp,lh,lg⟩ := all109 h r rows st tan hw hu nx sm chart den
  obtain ⟨p,q⟩ := extraPH109 h r st tan hw hu nx sm chart ne re rt rv ru
  have l := extraG109 h r st tan hw hu nx sm chart ne re rt rv ru
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have hp := subtract109 ne se (two.mul ra) (normal106 h r chart 1 _ lp) p
  have hh := subtract109 ne se ((two.neg.mul (co.specialize i)).mul ra)
    (normal106 h r chart 2 _ lh) q
  have hg := subtract109 ne se (two.mul ra) (normal106 h r chart 3 _ lg) l
  rw [zero_mul,neg_zero] at hp
  rw [neg_mul 3 e,neg_neg] at hh
  rw [neg_mul,neg_neg,one_mul] at hg
  exact ⟨hp,hh,hg⟩

end QSR.Integration.Ord.AxisField.Lower

