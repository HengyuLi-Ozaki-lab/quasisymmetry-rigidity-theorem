import Pivot5Y0ay
import Exit0ax
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Series0ax
open PackT Taylor0av First0aw Labels0au
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]

theorem sameEval [CharZero E] {σ : ℕ→E} (f : Fact σ) {r t : Term55}
    (ck : Series0ax.lift PackT.Data.atom r t=true) : ev σ r=ev σ t := by
  have read := run_correct (τ:=σ) f.nz (base σ)
  exact sub_eq_zero.mp (by
    rw [sub_eq_add_neg]
    exact zero_spec ((read r).plus (read t).neg) f.nz ck)

noncomputable def form7 : Term55 := (.add (.sub (.add (.add (.add (.add (.sub (.div (.mul (.atom 4) (.atom 2)) (.lit 8)) (.div (.mul (.pow (.atom 5) 2) (.pow (.atom 2) 2)) (.mul (.lit 36) (.pow (.atom 0) 2)))) (.div (.mul (.mul (.lit 5) (.atom 5)) (.pow (.atom 2) 2)) (.mul (.lit 72) (.pow (.atom 0) 2)))) (.div (.mul (.mul (.atom 5) (.atom 2)) (.atom 13)) (.lit 4))) (.div (.mul (.lit 38) (.pow (.atom 2) 2)) (.mul (.lit 9) (.pow (.atom 0) 2)))) (.div (.mul (.atom 2) (.atom 3)) (.lit 8))) (.div (.mul (.mul (.lit 5) (.atom 2)) (.atom 13)) (.lit 2))) (.mul (.lit 4) (.atom 8)))
theorem proof7 : Series0ax.lift PackT.Data.atom sol7 form7=true := by decide +kernel

noncomputable def form8 : Term55 := (.sub (.add (.add (.sub (.add (.sub (.add (.add (.div (.mul (.mul (.lit 5) (.atom 4)) (.pow (.atom 0) 2)) (.mul (.lit 12) (.atom 2))) (.div (.pow (.atom 5) 2) (.lit 24))) (.div (.atom 5) (.lit 3))) (.div (.mul (.mul (.atom 5) (.atom 13)) (.pow (.atom 0) 2)) (.mul (.lit 3) (.atom 2)))) (.div (.mul (.lit 8) (.atom 6)) (.lit 3))) (.div (.lit 13) (.lit 3))) (.div (.mul (.atom 3) (.pow (.atom 0) 2)) (.mul (.lit 12) (.atom 2)))) (.div (.mul (.mul (.lit 3) (.atom 13)) (.pow (.atom 0) 2)) (.atom 2))) (.div (.mul (.mul (.lit 4) (.atom 8)) (.pow (.atom 0) 2)) (.mul (.lit 3) (.pow (.atom 2) 2))))
theorem proof8 : Series0ax.lift PackT.Data.atom sol8 form8=true := by decide +kernel

noncomputable def form9 : Term55 := (.add (.sub (.add (.add (.add (.sub (.sub (.div (.mul (.neg (.atom 4)) (.pow (.atom 0) 2)) (.atom 2)) (.div (.mul (.lit 7) (.pow (.atom 5) 2)) (.lit 384))) (.div (.mul (.lit 11) (.atom 5)) (.lit 96))) (.div (.mul (.mul (.mul (.lit 5) (.atom 5)) (.atom 13)) (.pow (.atom 0) 2)) (.mul (.lit 16) (.atom 2)))) (.div (.lit 275) (.lit 96))) (.div (.mul (.atom 3) (.pow (.atom 0) 2)) (.atom 2))) (.div (.mul (.mul (.lit 15) (.atom 13)) (.pow (.atom 0) 2)) (.mul (.lit 4) (.atom 2)))) (.div (.mul (.mul (.lit 2) (.atom 8)) (.pow (.atom 0) 2)) (.pow (.atom 2) 2)))
theorem proof9 : Series0ax.lift PackT.Data.atom sol9 form9=true := by decide +kernel

noncomputable def form13 : Term55 := (.add (.add (.sub (.sub (.add (.sub (.add (.mul (.mul (.mul (.neg (.lit 4)) (.atom 4)) (.atom 13)) (.atom 2)) (.mul (.mul (.mul (.lit 5) (.atom 4)) (.atom 2)) (.atom 3))) (.mul (.mul (.lit 120) (.atom 1)) (.atom 2))) (.mul (.mul (.lit 8) (.pow (.atom 13) 2)) (.atom 2))) (.mul (.mul (.mul (.lit 12) (.atom 13)) (.atom 2)) (.atom 3))) (.mul (.mul (.lit 3) (.atom 2)) (.pow (.atom 3) 2))) (.mul (.mul (.mul (.lit 24) (.atom 13)) (.sub (.atom 5) (.lit 12))) (.pow (.atom 0) 4))) (.mul (.mul (.sub (.add (.mul (.neg (.lit 6)) (.pow (.atom 5) 2)) (.mul (.lit 92) (.atom 5))) (.lit 168)) (.atom 2)) (.pow (.atom 0) 2)))
theorem proof13 : Series0ax.lift PackT.Data.atom (.mul (.mul (.lit 2) (.atom 2)) sol13) form13=true := by decide +kernel

theorem strongLabels [CharZero E] {σ : ℕ→E} (f : Fact σ) :
    Strong (σ 2) (-2*(σ 0)^2/σ 2) (σ 3) (σ 4) (σ 5) (σ 9) (σ 10)
      (σ 6) (σ 8) (σ 12) (σ 0) (σ 1) (σ 13) := by
  have na : σ 2≠0 := right_ne_zero_of_mul f.nz
  constructor
  · field_simp
    <;> ring
  · exact (obtain7 f).trans (sameEval f proof7)
  · exact (obtain8 f).trans (sameEval f proof8)
  · exact (obtain9 f).trans (sameEval f proof9)
  · exact (congrArg (fun z => 2*σ 2*z) (obtain13 f)).trans (sameEval f proof13)

theorem strongInput [CharZero E] {l v w t : ℕ→E} {ξ : E} (h : Initial l v w t ξ) :
    Strong (l 2) (l 3) (l 4) (l 5) ξ (l 12) (l 14) (l 9) (l 11) (l 16)
      (w 0) (-2*v 2/3) (t 0) := by
  have b : -2*(w 0)^2/l 2=l 3 := readLabel h 3 (by decide) (by decide)
  rw [← b]
  exact strongLabels (fact h)

end QSR.Integration.Ord.AxisField.Lower.Series0ax
