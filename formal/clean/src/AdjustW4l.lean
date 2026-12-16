import RingW4l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 14000000
set_option maxRecDepth 74000
set_option Elab.async false
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}

open Drift4d
variable {σ : ℕ → K} {R : Subring K}
theorem adjustedAt (ng : σ 1≠0) {j : K}
    (mx : xi.eval σ/j∈R) (mz : zc.eval σ/j∈R) (mp : pc.eval σ/j∈R) (ig : (σ 1)⁻¹∈R) :
    coreX140.eval σ/j ∈ R ∧ coreV140.eval σ/j ∈ R ∧ coreB140.eval σ/j ∈ R := by
  have x : coreX140.eval σ/j∈R := by
    have h := R.mul_mem ig mz
    change (σ 1)⁻¹ * (σ 1 * coreX140.eval σ/j) ∈ R at h
    rwa [mul_div_assoc,inv_mul_cancel_left₀ ng] at h
  refine ⟨x,?_,?_⟩
  · have h := R.sub_mem (R.mul_mem ig mx) x
    change (σ 1)⁻¹ * (σ 1 * (coreX140.eval σ+coreV140.eval σ)/j)-_ ∈ R at h
    rwa [mul_div_assoc,inv_mul_cancel_left₀ ng,add_div,add_sub_cancel_left] at h
  · convert R.sub_mem (R.sub_mem mx mz) mp using 1
    norm_num [xi,zc,pc,coreX140,coreV140,coreP140,coreB140,Form65.eval]
    ring

theorem adjusted (ng : σ 1≠0) :
    let j := σ 9*σ 10
    let S := scaledRing σ
    coreX140.eval σ/j ∈ S ∧ coreV140.eval σ/j ∈ S ∧ coreB140.eval σ/j ∈ S :=
  adjustedAt ng (gen σ 6) (gen σ 7) (gen σ 8) (gen σ 5)

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

