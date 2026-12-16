import Frame0ad
import SourceH0ad
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGd Faint0ab
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}

noncomputable def mainH2Re : Term55 := (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.sub (.add (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.pow (.atom 43) 2)) (.pow (.atom 0) 10)) (.atom 52)) (.mul (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.atom 43)) (.atom 53)) (.pow (.atom 0) 10)) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.atom 43)) (.atom 53)) (.pow (.atom 0) 10)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.atom 43)) (.atom 54)) (.pow (.atom 0) 10))) (.mul (.mul (.mul (.mul (.mul (.lit 792) (.pow (.atom 2) 2)) (.atom 43)) (.pow (.atom 0) 10)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.mul (.lit 480) (.pow (.atom 2) 2)) (.atom 43)) (.pow (.atom 0) 10)) (.atom 52)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.atom 44)) (.atom 53)) (.pow (.atom 0) 10))) (.mul (.mul (.mul (.mul (.mul (.lit 216) (.pow (.atom 2) 2)) (.atom 44)) (.pow (.atom 0) 10)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.atom 44)) (.pow (.atom 0) 10)) (.atom 52)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 24) (.pow (.atom 2) 2)) (.atom 53)) (.pow (.atom 0) 10)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 2) 2)) (.atom 53)) (.pow (.atom 0) 10)) (.pow (.atom 41) 2)) (.atom 42))) (.mul (.mul (.mul (.mul (.mul (.lit 144) (.pow (.atom 2) 2)) (.atom 53)) (.pow (.atom 0) 10)) (.atom 41)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.atom 45)) (.pow (.atom 0) 10)) (.atom 52))) (.mul (.mul (.mul (.mul (.lit 264) (.pow (.atom 2) 2)) (.atom 54)) (.pow (.atom 0) 10)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 312) (.pow (.atom 2) 2)) (.atom 54)) (.pow (.atom 0) 10)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.atom 54)) (.pow (.atom 0) 10)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 55)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 55)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 1656) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 52)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.mul (.mul (.lit 1152) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 52)) (.pow (.atom 41) 3)) (.atom 42))) (.mul (.mul (.mul (.mul (.mul (.lit 240) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 52)) (.pow (.atom 41) 2)) (.pow (.atom 42) 2)))
noncomputable def mainH2Im : Term55 := (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.add (.sub (.mul (.mul (.mul (.mul (.lit 60) (.pow (.atom 2) 2)) (.atom 43)) (.pow (.atom 0) 12)) (.atom 41)) (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 2) 2)) (.atom 43)) (.pow (.atom 0) 12)) (.atom 42))) (.mul (.mul (.mul (.lit 12) (.pow (.atom 2) 2)) (.atom 44)) (.pow (.atom 0) 12))) (.mul (.mul (.mul (.mul (.lit 24) (.pow (.atom 2) 2)) (.pow (.atom 0) 12)) (.atom 6)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.mul (.lit 24) (.pow (.atom 2) 2)) (.pow (.atom 0) 12)) (.atom 6)) (.pow (.atom 41) 2)) (.atom 42))) (.mul (.mul (.mul (.lit 36) (.pow (.atom 2) 2)) (.pow (.atom 0) 12)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.lit 144) (.pow (.atom 2) 2)) (.pow (.atom 0) 12)) (.pow (.atom 41) 2)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 168) (.pow (.atom 2) 2)) (.pow (.atom 0) 12)) (.atom 41)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.pow (.atom 0) 12)) (.pow (.atom 42) 3))) (.mul (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.atom 3)) (.pow (.atom 0) 12)) (.atom 8)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.atom 3)) (.pow (.atom 0) 12)) (.atom 8)) (.pow (.atom 41) 2)) (.atom 42)))
noncomputable def rowH2 (h : Ready u m) (r : Remaining) (i : K) :=
  pval (shifted h r i) mainH2Re+i*pval (shifted h r i) mainH2Im
noncomputable def chipH2 := (headPair mainH2Re mainH2Im).plus shiftedH.neg

theorem chipH2re : test (bias 2 (wt (-1) 2 (-2-(2:ℕ)))) (wt 0 1 (-1)) (wt 0 0 0) (-6) 3 0 chipH2.re=true :=
  by decide +kernel

theorem chipH2im : test (bias 2 (wt (-1) 2 (-2-(2:ℕ)))) (wt 0 1 (-1)) (wt 0 0 0) (-6) 3 0 chipH2.im=true :=
  by decide +kernel

theorem topH2 (r : Remaining) (rows : FieldRows h r) (f : Weak h O e i ν ι)
    (van : (2:ℕ)≠0 → m.lam=0 ∧ r.p₂ 1=0)
    (mt : Vt h i/(e*k h^2)∈O) :
    Reduces O ((k h)^(-6:ℤ)*(e*(k h)⁻¹^2)^3*rowH2 h r i) 0 := by
  have fr := f.bottom r 2 van mt
  have v := readPair (i:=i) (shifted h r i) (basis_ne h r) mainH2Re mainH2Im
  have z := fr.dual (as_member f.ri) (v.add (useH r rows f).neg) chipH2re chipH2im
  rw [zpow_zero,mul_one,neg_zero,add_zero,
      show (e*(k h)⁻¹^2)^(3:ℤ)=(e*(k h)⁻¹^2)^3 from zpow_natCast _ 3] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
