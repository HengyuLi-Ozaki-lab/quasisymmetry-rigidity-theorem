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

theorem rest0re : test (bias 0 (wt (-1) 2 2)) (wt 0 1 1) (wt 0 0 0)
    (-4) 3 1 restH.re=true := by decide +kernel

theorem rest0im : test (bias 0 (wt (-1) 2 2)) (wt 0 1 1) (wt 0 0 0)
    (-4) 3 1 restH.im=true := by decide +kernel

theorem rest2re : test (bias 2 (wt (-1) 2 2)) (wt 0 1 1) (wt 0 0 0)
    (-6) 3 1 restH.re=true := by decide +kernel

theorem rest2im : test (bias 2 (wt (-1) 2 2)) (wt 0 1 1) (wt 0 0 0)
    (-6) 3 1 restH.im=true := by decide +kernel

theorem slowH (r : Remaining) (f : Weak h O e i ν ι)
    (M : ℕ) (em : M=0 ∨ M=2) (van : M≠0 → m.lam=0 ∧ r.p₂ 1=0)
    (nv : Vt h i≠0) (lo : Reduces O (e*k h^M/Vt h i) 0) :
    Reduces O ((e*(k h)⁻¹^2)^5*(e*Vt h i)⁻¹*
      (pval (shifted h r i) restR+i*pval (shifted h r i) restI)) 0 := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have ne := f.ne
  have fr := f.slow r M van nv lo
  have ok : Dual.Valid (shifted h r i) i
      (pval (shifted h r i) restR+i*pval (shifted h r i) restI) restH :=
    readPair (i:=i) (shifted h r i) (basis_ne h r) restR restI
  rcases em with rfl|rfl
  · have v := fr.dual (as_member f.ri) ok rest0re rest0im
    convert v using 1
    congr 1
    rw [zpow_neg,show k h^(4:ℤ)=k h^4 from zpow_natCast _ 4,
      show (e*(k h)⁻¹^2)^(3:ℤ)=(e*(k h)⁻¹^2)^3 from zpow_natCast _ 3,zpow_one,pow_zero,mul_one]
    field_simp [nk,nv,ne] <;> ring
  have v := fr.dual (as_member f.ri) ok rest2re rest2im
  convert v using 1
  congr 1
  rw [zpow_neg,show k h^(6:ℤ)=k h^6 from zpow_natCast _ 6,
    show (e*(k h)⁻¹^2)^(3:ℤ)=(e*(k h)⁻¹^2)^3 from zpow_natCast _ 3,zpow_one]
  field_simp [nk,nv,ne] <;> ring

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
