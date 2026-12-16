import CheckG2k
import Low2k
import Mask2k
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

theorem boundG2k (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O) :
    (η^7*unscaledG2j (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (W h) (k h^2) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) ((x2g h)) (δ (x2g h)) (δ (δ (x2g h))) (δ (δ (δ (x2g h)))) ((y2g h)) (δ (y2g h)) (δ (δ (y2g h))) (δ (δ (δ (y2g h)))))/η^3∈O := by
  have pp := low2k h r co st g hw hu ht 4 remG2j checkG2k
  change (η^4*(2*k h^2 * read55 h r comboG2g - read55 h r rawG2j)) ∈ O at pp
  have van := vanishG2g r rows
  rw [van,mul_zero,zero_sub,mul_neg] at pp
  have a := O.toSubring.neg_mem pp
  rw [neg_neg,readG2j] at a
  convert a using 1
  have hn := g.ne
  field_simp
  <;> ring

theorem strongG2k (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O)
    {σ : ℕ → K} (hσ : Fits2j h O r η σ) (e : σ 13=η) :
    (firstG2j (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) +
      η*forceG2j (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18))/η^2∈O := by
  have a := boundG2k r rows co st g hw hu ht
  rw [weightG2j] at a
  have q := hσ.side.strong2k (e.trans hσ.at9.symm) gapG2j_checked
  rw [hσ.at9,gapG2j,subHW1j_eval,mul_evalHW1j,
    add_evalHW1j,mul_evalHW1j,atom_evalHW1j,hσ.at9] at q
  have u := strip2k g.ne (l:=(firstFormG2j.eval σ)) (c:=(forceFormG2j.eval σ))
      (q:=(scaledFormG2j.eval σ)) (O:=O) (by
        rw [scaledFormG2j_eval,hσ.a,hσ.b,hσ.lam,hσ.w,hσ.t,hσ.c5,hσ.c6,hσ.c7,hσ.c8,
          hσ.x0,hσ.x1,hσ.x2,hσ.x3,hσ.v0,hσ.v1,hσ.v2,hσ.v3,hσ.at9]
        exact a) q
  rwa [firstFormG2j_eval,forceFormG2j_eval] at u

end QSR.Integration.Ord.AxisField.Lower
