import ReadT1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
namespace PackT

noncomputable def pval (σ : ℕ → K) : Term55 → K :=
  @Term55.rec (fun _ => K) σ (fun n => (n:K))
    (fun _ _ a b => a+b) (fun _ _ a b => a*b) (fun _ a => -a)
    (fun _ a => a⁻¹) (fun _ _ => 0)
    (fun _ _ a b => a-b) (fun _ _ a b => a/b) (fun _ n a => a^n)

noncomputable def isRing : Term55 → Bool :=
  @Term55.rec (fun _ => Bool) (fun _ => true) (fun _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ a => a)
    (fun _ _ => false) (fun _ _ => false)
    (fun _ _ a b => a && b) (fun _ _ _ _ => false) (fun _ _ a => a)

theorem integralT1 {σ : ℕ → K} {O : ValuationSubring K} (b : ∀ n, σ n∈O) (x : Term55)
    (ok : isRing x = true) : pval σ x∈O := by
  induction x with
  | atom n => exact b n
  | lit n => exact natCast_mem O.toSubring n
  | add _ _ u v => exact O.toSubring.add_mem (u (Bool.and_eq_true_iff.mp ok).1) (v (Bool.and_eq_true_iff.mp ok).2)
  | mul _ _ u v => exact O.toSubring.mul_mem (u (Bool.and_eq_true_iff.mp ok).1) (v (Bool.and_eq_true_iff.mp ok).2)
  | sub _ _ u v => exact O.toSubring.sub_mem (u (Bool.and_eq_true_iff.mp ok).1) (v (Bool.and_eq_true_iff.mp ok).2)
  | neg _ u => exact O.toSubring.neg_mem (u ok)
  | pow _ n u => exact O.pow_mem (u ok) n
  | inv | der | div => exact False.elim (Bool.false_ne_true ok)

theorem pval_spec (σ : ℕ → K) (nz : basis σ ≠ 0) (x : Term55) :
    Correct σ (pval σ x) (runCode x) := by
  induction x with
  | atom i => exact Correct.atom _ i
  | lit n => exact Correct.lit _ n
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.mul b
  | neg _ a => exact a.neg
  | inv _ a => exact a.inverse nz
  | der _ a => intro f; contradiction
  | sub x y a b =>
    change Correct _ (pval σ x - pval σ y) _
    rw [sub_eq_add_neg]
    exact a.plus b.neg
  | div x y a b =>
    change Correct _ (pval σ x / pval σ y) _
    rw [div_eq_mul_inv]
    exact a.mul (b.inverse nz)
  | pow x n a => exact a.power n

theorem pval_equal (σ : ℕ → K) (nz : basis σ ≠ 0) (x y : Term55)
    (ok : zeroCheck (runCode (.sub x y)) = true) : pval σ x = pval σ y :=
  sub_eq_zero.mp (zero_spec (pval_spec σ nz (.sub x y)) nz ok)

end PackT
end QSR.Integration.Ord.AxisField.Lower
