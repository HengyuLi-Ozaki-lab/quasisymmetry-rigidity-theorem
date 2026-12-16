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

noncomputable def mainH0Re : Term55 := (.add (.sub (.add (.add (.sub (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.sub (.sub (.add (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.pow (.atom 43) 2)) (.pow (.atom 0) 10)) (.atom 52)) (.mul (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.atom 43)) (.atom 53)) (.pow (.atom 0) 10)) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.atom 43)) (.atom 53)) (.pow (.atom 0) 10)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.atom 43)) (.atom 54)) (.pow (.atom 0) 10))) (.mul (.mul (.mul (.mul (.mul (.lit 108) (.pow (.atom 2) 2)) (.atom 43)) (.pow (.atom 0) 10)) (.atom 7)) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 792) (.pow (.atom 2) 2)) (.atom 43)) (.pow (.atom 0) 10)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.mul (.lit 480) (.pow (.atom 2) 2)) (.atom 43)) (.pow (.atom 0) 10)) (.atom 52)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.atom 44)) (.atom 53)) (.pow (.atom 0) 10))) (.mul (.mul (.mul (.mul (.mul (.lit 216) (.pow (.atom 2) 2)) (.atom 44)) (.pow (.atom 0) 10)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.atom 44)) (.pow (.atom 0) 10)) (.atom 52)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 24) (.pow (.atom 2) 2)) (.atom 53)) (.pow (.atom 0) 10)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 2) 2)) (.atom 53)) (.pow (.atom 0) 10)) (.pow (.atom 41) 2)) (.atom 42))) (.mul (.mul (.mul (.mul (.mul (.lit 144) (.pow (.atom 2) 2)) (.atom 53)) (.pow (.atom 0) 10)) (.atom 41)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.atom 45)) (.pow (.atom 0) 10)) (.atom 52))) (.mul (.mul (.mul (.mul (.lit 264) (.pow (.atom 2) 2)) (.atom 54)) (.pow (.atom 0) 10)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 312) (.pow (.atom 2) 2)) (.atom 54)) (.pow (.atom 0) 10)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.atom 54)) (.pow (.atom 0) 10)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 55)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 55)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 288) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 7)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.mul (.lit 180) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 7)) (.pow (.atom 41) 2)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 1656) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 52)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.mul (.mul (.lit 1152) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 52)) (.pow (.atom 41) 3)) (.atom 42))) (.mul (.mul (.mul (.mul (.mul (.lit 240) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 52)) (.pow (.atom 41) 2)) (.pow (.atom 42) 2)))
noncomputable def mainH0Im : Term55 := (.add (.sub (.mul (.mul (.mul (.mul (.mul (.neg (.lit 18)) (.pow (.atom 2) 2)) (.atom 43)) (.pow (.atom 0) 10)) (.pow (.atom 4) 2)) (.atom 41)) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.pow (.atom 4) 2)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.mul (.lit 30) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.pow (.atom 4) 2)) (.pow (.atom 41) 2)) (.atom 42)))
noncomputable def rowH0 (h : Ready u m) (r : Remaining) (i : K) :=
  pval (shifted h r i) mainH0Re+i*pval (shifted h r i) mainH0Im
noncomputable def chipH0 := (headPair mainH0Re mainH0Im).plus shiftedH.neg

theorem chipH0re : test (bias 0 (wt (-1) 2 (-2-(0:ℕ)))) (wt 0 1 (-1)) (wt 0 0 0) (-4) 3 0 chipH0.re=true :=
  by decide +kernel

theorem chipH0im : test (bias 0 (wt (-1) 2 (-2-(0:ℕ)))) (wt 0 1 (-1)) (wt 0 0 0) (-4) 3 0 chipH0.im=true :=
  by decide +kernel

theorem topH0 (r : Remaining) (rows : FieldRows h r) (f : Weak h O e i ν ι)
    (van : (0:ℕ)≠0 → m.lam=0 ∧ r.p₂ 1=0)
    (mt : Vt h i/(e*k h^0)∈O) :
    Reduces O ((k h)^(-4:ℤ)*(e*(k h)⁻¹^2)^3*rowH0 h r i) 0 := by
  have fr := f.bottom r 0 van mt
  have v := readPair (i:=i) (shifted h r i) (basis_ne h r) mainH0Re mainH0Im
  have z := fr.dual (as_member f.ri) (v.add (useH r rows f).neg) chipH0re chipH0im
  rw [zpow_zero,mul_one,neg_zero,add_zero,
      show (e*(k h)⁻¹^2)^(3:ℤ)=(e*(k h)⁻¹^2)^3 from zpow_natCast _ 3] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
