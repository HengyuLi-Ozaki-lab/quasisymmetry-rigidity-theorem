import FormsG2l
import CheckG2l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

theorem readG2l (r : Remaining) :
    read55 h r rawG2l = unscaledG2l (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (W h) (k h^2) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) ((x2g h)) (δ (x2g h)) (δ (δ (x2g h))) (δ (δ (δ (x2g h)))) ((y2g h)) (δ (y2g h)) (δ (δ (y2g h))) (δ (δ (δ (y2g h)))) := by
  obtain ⟨cx,cy⟩ := read2g h r
  obtain ⟨_,_,ww,_⟩ := readS74 h r
  rw [← cx,← cy,← ww]
  rfl

theorem tinyG2l (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O) :
    Tiny134 O (η^3) (η^7*unscaledG2l (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (W h) (k h^2) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) ((x2g h)) (δ (x2g h)) (δ (δ (x2g h))) (δ (δ (δ (x2g h)))) ((y2g h)) (δ (y2g h)) (δ (δ (y2g h))) (δ (δ (δ (y2g h))))) := by
  have pp := small2g h r co st g hw hu ht 4 4 remG2l checkG2l
  change Reduces O (η^4*(4*k h^2 * read55 h r comboG2g - read55 h r rawG2l)) 0 at pp
  have van := vanishG2g r rows
  rw [van,mul_zero,zero_sub,mul_neg] at pp
  have a := pp.neg
  rw [neg_neg,neg_zero,readG2l] at a
  unfold Tiny134
  convert a using 1
  have hn := g.ne
  field_simp
  <;> ring

end QSR.Integration.Ord.AxisField.Lower
