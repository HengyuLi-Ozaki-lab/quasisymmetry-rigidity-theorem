import Frame0ad
import SourceR0ad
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

noncomputable def mainR0Re : Term55 := (.sub (.mul (.mul (.mul (.mul (.lit 2) (.atom 2)) (.pow (.atom 0) 8)) (.pow (.atom 4) 2)) (.pow (.atom 41) 2)) (.mul (.mul (.mul (.mul (.mul (.lit 2) (.atom 2)) (.pow (.atom 0) 8)) (.pow (.atom 4) 2)) (.atom 41)) (.atom 42)))
noncomputable def mainR0Im : Term55 := (.sub (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.add (.sub (.add (.sub (.mul (.mul (.mul (.mul (.neg (.lit 32)) (.atom 2)) (.atom 43)) (.atom 53)) (.pow (.atom 0) 8)) (.mul (.mul (.mul (.mul (.mul (.lit 40) (.atom 2)) (.atom 43)) (.pow (.atom 0) 8)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 32) (.atom 2)) (.atom 43)) (.pow (.atom 0) 8)) (.atom 52)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 44)) (.pow (.atom 0) 8)) (.atom 52))) (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 53)) (.pow (.atom 0) 8)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 72) (.atom 2)) (.atom 53)) (.pow (.atom 0) 8)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 32) (.atom 2)) (.atom 53)) (.pow (.atom 0) 8)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 54)) (.pow (.atom 0) 8)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 54)) (.pow (.atom 0) 8)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.pow (.atom 0) 8)) (.atom 7)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.pow (.atom 0) 8)) (.atom 7)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 24) (.atom 2)) (.pow (.atom 0) 8)) (.atom 52)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.mul (.lit 64) (.atom 2)) (.pow (.atom 0) 8)) (.atom 52)) (.pow (.atom 41) 2)) (.atom 42))) (.mul (.mul (.mul (.mul (.mul (.lit 16) (.atom 2)) (.pow (.atom 0) 8)) (.atom 52)) (.atom 41)) (.pow (.atom 42) 2)))
noncomputable def rowR0 (h : Ready u m) (r : Remaining) (i : K) :=
  pval (shifted h r i) mainR0Re+i*pval (shifted h r i) mainR0Im
noncomputable def chipR0 := (headPair mainR0Re mainR0Im).plus shiftedR.neg

theorem chipR0re : test (bias 0 (wt (-1) 2 (-2-(0:ℕ)))) (wt 0 1 (-1)) (wt 0 0 0) (-4) 2 0 chipR0.re=true :=
  by decide +kernel

theorem chipR0im : test (bias 0 (wt (-1) 2 (-2-(0:ℕ)))) (wt 0 1 (-1)) (wt 0 0 0) (-4) 2 0 chipR0.im=true :=
  by decide +kernel

theorem topR0 (r : Remaining) (rows : FieldRows h r) (f : Weak h O e i ν ι)
    (van : (0:ℕ)≠0 → m.lam=0 ∧ r.p₂ 1=0)
    (mt : Vt h i/(e*k h^0)∈O) :
    Reduces O ((k h)^(-4:ℤ)*(e*(k h)⁻¹^2)^2*rowR0 h r i) 0 := by
  have fr := f.bottom r 0 van mt
  have v := readPair (i:=i) (shifted h r i) (basis_ne h r) mainR0Re mainR0Im
  have z := fr.dual (as_member f.ri) (v.add (useR r rows f).neg) chipR0re chipR0im
  rw [zpow_zero,mul_one,neg_zero,add_zero,
      show (e*(k h)⁻¹^2)^(2:ℤ)=(e*(k h)⁻¹^2)^2 from zpow_natCast _ 2] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
