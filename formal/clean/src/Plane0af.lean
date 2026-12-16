import Pull0af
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

noncomputable def flat (M : ℕ) (p : Weight) (j : ℕ) :=
  if M=2 ∧ j=41 then 0 else p j

theorem flatten {r : Remaining} {p q d : Weight} (M : ℕ)
    (f : Frame O s t z p q d (shifted h r i))
    (vd : d 41=0)
    (van : M=2 → ShearGd.Z h i∈O) :
    Frame O s t z (flat M p) (flat M q) d (shifted h r i) := by
  refine ⟨f.co,f.sm,f.tm,f.um,f.ns,f.nt,f.nu,f.nz,?_,?_⟩
  · simpa only [flat,show ¬(M=2 ∧ (0:ℕ)=41) by omega,show ¬(M=2 ∧ (2:ℕ)=41) by omega,
      if_false] using f.unit
  intro j hj
  by_cases y : M=2 ∧ j=41
  · obtain ⟨m2,rfl⟩ := y
    unfold flat
    rw [if_pos (And.intro m2 rfl),if_pos (And.intro m2 rfl),vd,zpow_zero,zpow_zero,zpow_zero,one_mul,one_mul,one_mul]
    exact van m2
  simp only [flat,if_neg y]
  exact f.bounds j hj

theorem Weak.margin (f : Weak h O e i ν ι) :
    e*(k h)⁻¹^2≠0 ∧ k h^2*(e*(k h)⁻¹^2)=e := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  exact ⟨mul_ne_zero f.ne (pow_ne_zero _ (inv_ne_zero nk)),by field_simp⟩

theorem Weak.fast (r : Remaining) (f : Weak h O e i ν ι)
    (nv : Vt h i≠0) :
    Frame O (k h) (e*(k h)⁻¹^2) (e*Vt h i)
      (wt (-1) 2 2) (wt 0 1 1) (wt 0 0 (-1)) (shifted h r i) := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have ne := f.ne
  obtain ⟨nt,et⟩ := f.margin
  refine frame r f.toPlace f.hk f.se f.vv nk nt (mul_ne_zero ne nv) ?_ ?_
      (as_member f.zz) ?_ f.mv
  · rw [zpow_neg_one,zpow_zero,zpow_zero,mul_one,mul_one,inv_mul_cancel₀ nk]
  · rw [zpow_one,zpow_zero,mul_one,show k h^(2:ℤ)=k h^2 from zpow_natCast _ 2,et]
  · rw [zpow_one,zpow_neg_one,show k h^(2:ℤ)=k h^2 from zpow_natCast _ 2,et,
      show e*(e*Vt h i)⁻¹*Vt h i=1 by field_simp]
    exact O.one_mem

theorem Weak.slow (r : Remaining) (f : Weak h O e i ν ι)
    (M : ℕ) (van : M=2 → ShearGd.Z h i∈O)
    (nv : Vt h i≠0) (lo : Reduces O (e*k h^M/Vt h i) 0) :
    Frame O (k h) (e*(k h)⁻¹^2) (e*k h^M/Vt h i)
      (flat M (wt (-1) 2 2)) (flat M (wt 0 1 1)) (wt 0 0 0) (shifted h r i) := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have ne := f.ne
  obtain ⟨nt,et⟩ := f.margin
  apply flatten M _ rfl van
  refine frame r f.toPlace f.hk f.se lo nk nt
      (div_ne_zero (mul_ne_zero ne (pow_ne_zero M nk)) nv) ?_ ?_ (as_member f.zz) ?_ f.mv
  · rw [zpow_neg_one,zpow_zero,zpow_zero,mul_one,mul_one,inv_mul_cancel₀ nk]
  · rw [zpow_one,zpow_zero,mul_one,show k h^(2:ℤ)=k h^2 from zpow_natCast _ 2,et]
  · rw [zpow_one,zpow_zero,mul_one,show k h^(2:ℤ)=k h^2 from zpow_natCast _ 2,et]
    exact as_member f.vv

theorem Weak.bottom (r : Remaining) (f : Weak h O e i ν ι)
    (M : ℕ) (van : M=2 → ShearGd.Z h i∈O)
    (mt : Vt h i/(e*k h^M)∈O) :
    Frame O (k h) (e*(k h)⁻¹^2) (k h)
      (flat M (wt (-1) 2 (-2-M))) (flat M (wt 0 1 (-1))) (wt 0 0 0) (shifted h r i) := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have ne := f.ne
  obtain ⟨nt,et⟩ := f.margin
  apply flatten M _ rfl van
  refine frame r f.toPlace f.hk f.se f.hk nk nt nk ?_ ?_ (as_member f.zz) ?_ f.mv
  · rw [zpow_neg_one,zpow_zero,zpow_zero,mul_one,mul_one,inv_mul_cancel₀ nk]
  · rw [zpow_one,zpow_zero,mul_one,show k h^(2:ℤ)=k h^2 from zpow_natCast _ 2,et]
  · rw [zpow_neg_one,zpow_zero,mul_one,zpow_sub₀ nk,zpow_natCast,zpow_neg,
      show k h^(2:ℤ)=k h^2 from zpow_natCast _ 2]
    convert mt using 1
    field_simp
    ring


end QSR.Integration.Ord.AxisField.Lower.Small0af
