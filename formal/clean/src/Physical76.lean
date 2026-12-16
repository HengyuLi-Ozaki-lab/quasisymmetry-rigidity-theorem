import Low76
import Lifts76
import CheckP76
import CheckH76

/-! Both truncated rows come from the original field at the very same
valuation. No functional relation among the normalized derivatives has
been imposed in the definitions of the two layers. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem physical76 (h : Ready u m) (r : Remaining) (rows : FieldRows h r)
    {O : ValuationSubring K} {η : K} {w v b : ResidueField O} (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (g : Tangent69 h O η) (hb : Reduces O (η / (k h)⁻¹^2) b) (nb : b ≠ 0) :
    let a := realInclusion m.a
    let w := W h
    let j := (k h)^2
    let x := X h
    let d := δ x
    let f := δ d
    let g₀ := δ f
    let V := V76 h
    let P := δ V
    let Q := δ P
    let R := δ Q
    Reduces O (η^3*(pp76 a x d f V P Q+ps76 a w j x d f V P)) 0 ∧
    Reduces O (η^4*(hh76 a x d f g₀ V P Q R+hs76 a w j x d f V P Q R)) 0 := by
  obtain ⟨rs,rx,rw',_⟩ := readS74 h r
  have rv : read55 h r symV76 = V76 h := by
    change (k h)^2 * read55 h r s73 = (k h)^2 * S74 h
    rw [rs]
  have vanP : read55 h r leftP76 = 0 := by
    change 2*(realInclusion m.a)^3*read55 h r originalP59 = 0
    have p0 : read55 h r originalP59 = 0 := rowP_zero h r rows
    rw [p0,mul_zero]
  have p := low76 h r co st hw hu g hb nb 3 remP76 checkP76
  have q := low76 h r co st hw hu g hb nb 4 remH76 checkH76
  change Reduces O (η^3*(read55 h r leftP76 - (read55 h r sympp76 + read55 h r symps76))) 0 at p
  change Reduces O (η^4*(read55 h r HP74 - (read55 h r symhh76 + read55 h r symhs76))) 0 at q
  rw [vanP,zero_sub,mul_neg] at p
  rw [vanish74 h r rows,zero_sub,mul_neg] at q
  have z := p.neg
  have y := q.neg
  rw [neg_neg,neg_zero] at z y
  dsimp only
  rw [← rv,← rx,← rw']
  exact ⟨z,y⟩

end QSR.Integration.Ord.AxisField.Lower
