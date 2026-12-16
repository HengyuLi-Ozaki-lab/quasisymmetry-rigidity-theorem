import Code0ah
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 840000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}
noncomputable def keep (j : ℕ) : Bool :=
  decide (j=0 ∨ (2≤j ∧ j≤16) ∨ 41≤j)

noncomputable def mask (σ : ℕ → K) (j : ℕ) : K :=
  if keep j then σ j else 0

noncomputable def litOnly : Term55 → Bool :=
  @Term55.rec (fun _ => Bool) keep (fun _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ a => a)
    (fun _ a => a) (fun _ _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ _ a => a)

theorem eval_keep (σ : ℕ → K) (y : Term55) (ok : litOnly y=true) :
    pval (mask σ) y=pval σ y := by
  induction y with
  | atom j => change mask σ j=σ j;exact if_pos ok
  | lit | der => rfl
  | add _ _ u v => exact congrArg₂ HAdd.hAdd (u (Bool.and_eq_true_iff.mp ok).1) (v (Bool.and_eq_true_iff.mp ok).2)
  | sub _ _ u v => exact congrArg₂ HSub.hSub (u (Bool.and_eq_true_iff.mp ok).1) (v (Bool.and_eq_true_iff.mp ok).2)
  | mul _ _ u v => exact congrArg₂ HMul.hMul (u (Bool.and_eq_true_iff.mp ok).1) (v (Bool.and_eq_true_iff.mp ok).2)
  | div _ _ u v => exact congrArg₂ HDiv.hDiv (u (Bool.and_eq_true_iff.mp ok).1) (v (Bool.and_eq_true_iff.mp ok).2)
  | inv _ u => exact congrArg Inv.inv (u ok)
  | neg _ u => exact congrArg Neg.neg (u ok)
  | pow _ j u => exact congrArg (fun x : K => x^j) (u ok)

theorem corr_keep {σ : ℕ → K} (nz : basis σ ≠ 0) {x : K} {y : Term55}
    (ok : litOnly y=true) (h : Correct σ x (runCode y)) :
    Correct (mask σ) x (runCode y) := by
  intro test
  have t := pval_spec σ nz y test
  have u := h test
  have e : x=pval σ y :=
    mul_right_cancel₀ (Nat.cast_ne_zero.mpr u.1)
      (mul_right_cancel₀ (pow_ne_zero _ nz) (u.2.2.symm.trans t.2.2))
  rw [e,←eval_keep σ y ok]
  exact pval_spec (mask σ) nz y test

theorem mask_valid {σ : ℕ → K} {x : K} {p q : Term55} (nz : basis σ≠0)
    (hp : litOnly p=true) (hq : litOnly q=true) (h : Dual.Valid σ i x (headPair p q)) :
    Dual.Valid (mask σ) i x (headPair p q) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  exact ⟨a,b,corr_keep nz hp ha,corr_keep nz hq hb,e⟩

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
