import Plane0af
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Small0af
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}

noncomputable def branchR : Term55 := (.add (.add (.add (.mul (.mul (.mul (.lit 4) (.atom 2)) (.atom 43)) (.pow (.atom 0) 10)) (.mul (.mul (.mul (.pow (.atom 0) 8) (.atom 41)) (.atom 42)) (.sub (.mul (.mul (.lit 12) (.atom 2)) (.pow (.atom 0) 2)) (.mul (.mul (.lit 2) (.atom 2)) (.pow (.atom 4) 2))))) (.mul (.pow (.atom 0) 6) (.add (.mul (.pow (.atom 2) 2) (.sub (.mul (.atom 2) (.sub (.add (.mul (.mul (.neg (.lit 4)) (.atom 3)) (.atom 4)) (.mul (.lit 16) (.atom 6))) (.lit 12))) (.mul (.mul (.lit 8) (.atom 3)) (.atom 8)))) (.mul (.pow (.atom 0) 2) (.add (.mul (.pow (.atom 2) 2) (.add (.sub (.mul (.neg (.lit 2)) (.atom 5)) (.mul (.atom 3) (.pow (.atom 4) 2))) (.mul (.lit 6) (.atom 4)))) (.mul (.mul (.atom 2) (.pow (.atom 0) 2)) (.sub (.mul (.atom 2) (.sub (.add (.mul (.pow (.atom 3) 2) (.atom 4)) (.mul (.mul (.lit 2) (.atom 3)) (.atom 6))) (.mul (.lit 4) (.atom 3)))) (.mul (.mul (.lit 4) (.pow (.atom 3) 2)) (.atom 8))))))))) (.mul (.atom 41) (.add (.mul (.mul (.pow (.atom 0) 8) (.atom 41)) (.add (.mul (.mul (.lit 2) (.atom 2)) (.pow (.atom 4) 2)) (.mul (.pow (.atom 0) 2) (.add (.mul (.atom 2) (.sub (.sub (.mul (.atom 3) (.atom 4)) (.mul (.lit 4) (.atom 6))) (.lit 4))) (.mul (.mul (.lit 2) (.atom 3)) (.atom 8)))))) (.mul (.pow (.atom 0) 6) (.sub (.mul (.mul (.neg (.lit 12)) (.pow (.atom 2) 2)) (.atom 7)) (.mul (.mul (.mul (.mul (.lit 6) (.atom 2)) (.atom 3)) (.pow (.atom 0) 4)) (.atom 7)))))))
noncomputable def branchI : Term55 := (.add (.add (.mul (.mul (.mul (.mul (.lit 6) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 0) 8)) (.atom 7)) (.mul (.atom 41) (.add (.mul (.mul (.mul (.mul (.neg (.lit 12)) (.atom 2)) (.pow (.atom 0) 8)) (.atom 7)) (.atom 41)) (.mul (.pow (.atom 0) 6) (.add (.mul (.mul (.neg (.lit 2)) (.pow (.atom 2) 2)) (.pow (.atom 4) 2)) (.mul (.mul (.atom 2) (.pow (.atom 0) 2)) (.sub (.mul (.atom 2) (.sub (.add (.mul (.mul (.neg (.lit 6)) (.atom 3)) (.atom 4)) (.mul (.lit 24) (.atom 6))) (.lit 8))) (.mul (.mul (.lit 12) (.atom 3)) (.atom 8))))))))) (.mul (.atom 42) (.add (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.pow (.atom 0) 8)) (.atom 7)) (.atom 41)) (.mul (.mul (.atom 2) (.pow (.atom 0) 8)) (.add (.mul (.atom 2) (.add (.sub (.mul (.mul (.lit 4) (.atom 3)) (.atom 4)) (.mul (.lit 16) (.atom 6))) (.lit 4))) (.mul (.mul (.lit 8) (.atom 3)) (.atom 8)))))))
noncomputable def branch : ShearGd.Dual := ⟨runCode branchR,runCode branchI⟩
theorem rest0re : test (flat 0 (wt (-1) 2 2)) (flat 0 (wt 0 1 1)) (wt 0 0 0)
    (-4) 2 1 branch.re=true := by decide +kernel

theorem rest0im : test (flat 0 (wt (-1) 2 2)) (flat 0 (wt 0 1 1)) (wt 0 0 0)
    (-4) 2 1 branch.im=true := by decide +kernel

theorem rest2re : test (flat 2 (wt (-1) 2 2)) (flat 2 (wt 0 1 1)) (wt 0 0 0)
    (-6) 2 1 branch.re=true := by decide +kernel

theorem rest2im : test (flat 2 (wt (-1) 2 2)) (flat 2 (wt 0 1 1)) (wt 0 0 0)
    (-6) 2 1 branch.im=true := by decide +kernel

theorem slowR (r : Remaining) (f : Weak h O e i ν ι)
    (M : ℕ) (em : M=0 ∨ M=2) (van : M=2 → ShearGd.Z h i∈O)
    (nv : Vt h i≠0) (lo : Reduces O (e*k h^M/Vt h i) 0) :
    Reduces O ((e*(k h)⁻¹^2)^4*(e*Vt h i)⁻¹*
      (pval (shifted h r i) branchR+i*pval (shifted h r i) branchI)) 0 := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have ne := f.ne
  have fr := f.slow r M van nv lo
  have ok : Dual.Valid (shifted h r i) i
      (pval (shifted h r i) branchR+i*pval (shifted h r i) branchI) branch :=
    readPair (i:=i) (shifted h r i) (basis_ne h r) branchR branchI
  rcases em with rfl|rfl
  · have v := fr.dual (as_member f.ri) ok rest0re rest0im
    convert v using 1
    congr 1
    rw [zpow_neg,show k h^(4:ℤ)=k h^4 from zpow_natCast _ 4,
      show (e*(k h)⁻¹^2)^(2:ℤ)=(e*(k h)⁻¹^2)^2 from zpow_natCast _ 2,zpow_one,pow_zero,mul_one]
    field_simp [nk,nv,ne] <;> ring
  have v := fr.dual (as_member f.ri) ok rest2re rest2im
  convert v using 1
  congr 1
  rw [zpow_neg,show k h^(6:ℤ)=k h^6 from zpow_natCast _ 6,
    show (e*(k h)⁻¹^2)^(2:ℤ)=(e*(k h)⁻¹^2)^2 from zpow_natCast _ 2,zpow_one]
  field_simp [nk,nv,ne] <;> ring


end QSR.Integration.Ord.AxisField.Lower.Small0af
