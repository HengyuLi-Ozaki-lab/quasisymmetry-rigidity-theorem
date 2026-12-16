import Final0ac
import PullGd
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

variable {z : K} {σ : ℕ → K} {p q d : Weight}

noncomputable def bias (M : ℕ) (p : Weight) (j : ℕ) :=
  if M=0 then p j else if j=4 ∨ j=7 then -12 else p j

theorem Frame.scrub {r : Remaining} (M : ℕ)
    (f : Frame O s t z p q d (shifted h r i))
    (van : M≠0 → m.lam=0 ∧ r.p₂ 1=0) :
    Frame O s t z (bias M p) q d (shifted h r i) := by
  by_cases em : M=0
  · simpa only [bias,em,if_true] using f
  obtain ⟨l0,r0⟩ := van em
  refine ⟨f.co,f.sm,f.tm,f.um,f.ns,f.nt,f.nu,f.nz,?_,?_⟩
  · simpa only [bias,if_neg em,show ¬(0=4 ∨ (0:ℕ)=7) by decide,
      show ¬(2=4 ∨ (2:ℕ)=7) by decide,if_false] using f.unit
  intro j hj
  unfold bias
  rw [if_neg em]
  by_cases z0 : j=4 ∨ j=7
  · have v : shifted h r i j=0 := by
      rcases z0 with rfl|rfl
      · change realInclusion m.lam=0
        rw [l0,map_zero]
      change realInclusion (r.p₂ 1)=0
      rw [r0,map_zero]
    rw [v,mul_zero]
    exact O.zero_mem
  rw [if_neg z0]
  exact f.bounds j hj

theorem Frame.dual (g : Frame O s t z p q d σ)
    {a b c : ℤ} {m : ShearGd.Dual} {x : K}
    (mi : i ∈ O) (val : Dual.Valid σ i x m)
    (hr : test p q d a b c m.re=true) (hi : test p q d a b c m.im=true) :
    Reduces O (s^a*t^b*z^c*x) 0 := by
  obtain ⟨u,v,pu,pv,rfl⟩ := val
  convert saddW1f (g.transfer pu hr) (smulW1f (g.transfer pv hi) mi) using 1
  ring

noncomputable def headPair (u v : Term55) : ShearGd.Dual := ⟨runCode u,runCode v⟩

theorem readPair {i : K} (σ : ℕ → K) (nz : basis σ≠0) (u v : Term55) :
    Dual.Valid σ i (pval σ u+i*pval σ v) (headPair u v) :=
  Dual.cast _ (pval_spec σ nz _) (pval_spec σ nz _)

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
    (M : ℕ) (van : M≠0 → m.lam=0 ∧ r.p₂ 1=0)
    (nv : Vt h i≠0) (lo : Reduces O (e*k h^M/Vt h i) 0) :
    Frame O (k h) (e*(k h)⁻¹^2) (e*k h^M/Vt h i)
      (bias M (wt (-1) 2 2)) (wt 0 1 1) (wt 0 0 0) (shifted h r i) := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have ne := f.ne
  obtain ⟨nt,et⟩ := f.margin
  apply Frame.scrub M _ van
  refine frame r f.toPlace f.hk f.se lo nk nt
      (div_ne_zero (mul_ne_zero ne (pow_ne_zero M nk)) nv) ?_ ?_ (as_member f.zz) ?_ f.mv
  · rw [zpow_neg_one,zpow_zero,zpow_zero,mul_one,mul_one,inv_mul_cancel₀ nk]
  · rw [zpow_one,zpow_zero,mul_one,show k h^(2:ℤ)=k h^2 from zpow_natCast _ 2,et]
  · rw [zpow_one,zpow_zero,mul_one,show k h^(2:ℤ)=k h^2 from zpow_natCast _ 2,et]
    exact as_member f.vv

theorem Weak.bottom (r : Remaining) (f : Weak h O e i ν ι)
    (M : ℕ) (van : M≠0 → m.lam=0 ∧ r.p₂ 1=0)
    (mt : Vt h i/(e*k h^M)∈O) :
    Frame O (k h) (e*(k h)⁻¹^2) (k h)
      (bias M (wt (-1) 2 (-2-M))) (wt 0 1 (-1)) (wt 0 0 0) (shifted h r i) := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have ne := f.ne
  obtain ⟨nt,et⟩ := f.margin
  apply Frame.scrub M _ van
  refine frame r f.toPlace f.hk f.se f.hk nk nt nk ?_ ?_ (as_member f.zz) ?_ f.mv
  · rw [zpow_neg_one,zpow_zero,zpow_zero,mul_one,mul_one,inv_mul_cancel₀ nk]
  · rw [zpow_one,zpow_zero,mul_one,show k h^(2:ℤ)=k h^2 from zpow_natCast _ 2,et]
  · rw [zpow_neg_one,zpow_zero,mul_one,zpow_sub₀ nk,zpow_natCast,zpow_neg,
      show k h^(2:ℤ)=k h^2 from zpow_natCast _ 2]
    convert mt using 1
    field_simp
    ring

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
