import CheckP2k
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

theorem boundP2k (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O) :
    (η^5*unscaledP2j (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (W h) (k h^2) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) ((x2g h)) (δ (x2g h)) (δ (δ (x2g h))) (δ (δ (δ (x2g h)))) ((y2g h)) (δ (y2g h)) (δ (δ (y2g h))) (δ (δ (δ (y2g h)))))/η^3∈O := by
  have pp := low2k h r co st g hw hu ht 2 remP2j checkP2k
  change (η^2*(2*k h^2 * read55 h r P81 - read55 h r rawP2j)) ∈ O at pp
  have van : read55 h r P81 = 0 := by
    change (realInclusion m.a)^3 * read55 h r originalP59 = 0
    have van : read55 h r originalP59=0 := rowP_zero h r rows
    rw [van,mul_zero]
  rw [van,mul_zero,zero_sub,mul_neg] at pp
  have a := O.toSubring.neg_mem pp
  rw [neg_neg,readP2j] at a
  convert a using 1
  have hn := g.ne
  field_simp
  <;> ring

theorem strongP2k (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O)
    {σ : ℕ → K} (hσ : Fits2j h O r η σ) (e : σ 13=η) :
    (firstP2j (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) +
      η*forceP2j (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18))/η^2∈O := by
  have a := boundP2k r rows co st g hw hu ht
  rw [weightP2j] at a
  have q := hσ.side.strong2k (e.trans hσ.at9.symm) gapP2j_checked
  rw [hσ.at9,gapP2j,subHW1j_eval,mul_evalHW1j,
    add_evalHW1j,mul_evalHW1j,atom_evalHW1j,hσ.at9] at q
  have u := strip2k g.ne (l:=(firstFormP2j.eval σ)) (c:=(forceFormP2j.eval σ))
      (q:=(scaledFormP2j.eval σ)) (O:=O) (by
        rw [scaledFormP2j_eval,hσ.a,hσ.b,hσ.lam,hσ.w,hσ.t,hσ.c5,hσ.c6,hσ.c7,hσ.c8,
          hσ.x0,hσ.x1,hσ.x2,hσ.x3,hσ.v0,hσ.v1,hσ.v2,hσ.v3,hσ.at9]
        exact a) q
  rwa [firstFormP2j_eval,forceFormP2j_eval] at u

end QSR.Integration.Ord.AxisField.Lower
