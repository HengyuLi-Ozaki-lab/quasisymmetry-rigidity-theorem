import JointCases155
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {e : K}

theorem growN1s (g : MovingW0j h O e 1) {z : K}
    (mz : z∈intrinsic h) {t : K} (i : t*z∈O) (n : ℕ) :
    t*e^n*δ^[n] z∈O := by
  have next {s : K} {v : K} (mv : v∈intrinsic h) (a : s*v∈O) : s*e*δ v∈O := by
    by_cases n : v=0
    · rw [n,map_zero,mul_zero];exact O.zero_mem
    have b := O.toSubring.mul_mem a (g.log _ mv)
    rw [mul_assoc s v,mul_div_cancel₀ _ n,←mul_assoc] at b
    exact b
  have mm (j : ℕ) : δ^[j] z∈intrinsic h := by
    induction j with
    | zero => exact mz
    | succ j ih => rw [Function.iterate_succ_apply']; exact intrinsic_stable h _ ih
  induction n with
  | zero => rw [pow_zero,mul_one]; exact i
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ,←mul_assoc]
    exact next (mm n) ih

theorem smallKJetsN1s (g : MovingW0j h O e 1) (ok : X h/k h∈O) :
    let t := (k h)⁻¹^2
    t∈O ∧ δ t∈O ∧ δ (δ t)∈O := by
  intro t
  have ne := g.ne
  have mt : t∈intrinsic h := pow_mem (inv_mem (intrinsic_jets h 0).1) 2
  have i : (e^2)⁻¹*t∈O := by
    convert O.pow_mem ok 2 using 1
    rw [eq_inv_of_mul_eq_one_left g.one,←inv_pow,inv_inv]
    dsimp only [t]
    rw [div_eq_mul_inv,mul_pow]
  refine ⟨O.pow_mem (as_member g.st) 2,?_,?_⟩
  · have a := growN1s g mt i 1
    rw [pow_one,Function.iterate_one] at a
    convert O.toSubring.mul_mem (as_member g.te) a using 1
    field_simp <;> ring
  · have a := growN1s g mt i 2
    rw [inv_mul_cancel₀ (pow_ne_zero 2 ne),one_mul] at a
    exact a

end QSR.Integration.Ord.AxisField.Lower
