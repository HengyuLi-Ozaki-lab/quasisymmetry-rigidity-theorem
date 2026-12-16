import PullGd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGm
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}

variable {σ : ℕ → K}
noncomputable def goodExpr : Term55 → Bool :=
  @Term55.rec (fun _ => Bool) (fun n => decide (n<58)) (fun _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ a => a)
    (fun _ _ => false) (fun _ _ => false)
    (fun _ _ a b => a && b) (fun _ _ _ _ => false) (fun _ _ a => a)

theorem subst (sq : i^2= -1) {α : ℕ → ShearGd.Dual} (ok : ∀ n, n<58 → ShearGd.Dual.Valid σ i (symbolW0q h r n) (α n))
    (t : Term55) (good : goodExpr t=true) : ShearGd.Dual.Valid σ i (readW0q h r t) (ShearGd.Dual.eval α t) := by
  induction t with
  | atom n => exact ok n (of_decide_eq_true good)
  | lit n => exact ShearGd.Dual.real i (Correct.lit σ n)
  | add _ _ a b =>
    obtain ⟨a₁,b₁⟩ := Bool.and_eq_true_iff.mp good
    exact (a a₁).add (b b₁)
  | mul _ _ a b =>
    obtain ⟨a₁,b₁⟩ := Bool.and_eq_true_iff.mp good
    exact (a a₁).mul sq (b b₁)
  | neg _ a => exact (a good).neg
  | sub t v a b =>
    obtain ⟨a₁,b₁⟩ := Bool.and_eq_true_iff.mp good
    change ShearGd.Dual.Valid _ _ (readW0q h r t - readW0q h r v) _
    rw [sub_eq_add_neg]
    exact (a a₁).add (b b₁).neg
  | pow t n a => exact (a good).pow sq n
  | inv | div | der => exact False.elim (Bool.false_ne_true good)

def corr5 : ShearGd.Dual :=
  ⟨.atom 57,runCode (.sub (.sub (.sub (.sub (.sub (.sub (.sub (.sub (.sub (.sub (.sub (.add (.add (.sub (.sub (.sub (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.add (.add (.add (.sub (.sub (.sub (.sub (.sub (.sub (.sub (.add (.add (.add (.sub (.sub (.sub (.sub (.sub (.add (.add (.sub (.add (.sub (.mul (.mul (.neg (.lit 128)) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 3)) (.pow (.atom 52) 3)) (.mul (.mul (.mul (.lit 192) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.mul (.atom 2) (.atom 3))) (.pow (.atom 52) 2))) (.mul (.mul (.mul (.lit 64) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.atom 43)) (.pow (.atom 52) 2))) (.mul (.mul (.lit 24) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.pow (.atom 53) 2))) (.mul (.mul (.mul (.mul (.lit 208) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.atom 53)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 224) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.atom 53)) (.atom 52)) (.atom 42))) (.mul (.mul (.mul (.lit 32) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.atom 54)) (.atom 52))) (.mul (.mul (.mul (.lit 544) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.pow (.atom 52) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 416) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.pow (.atom 52) 2)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 224) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.pow (.atom 52) 2)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 96) (.div (.atom 2) (.pow (.atom 0) 2))) (.pow (.mul (.atom 2) (.atom 3)) 2)) (.atom 52))) (.mul (.mul (.mul (.mul (.lit 32) (.div (.atom 2) (.pow (.atom 0) 2))) (.mul (.atom 2) (.atom 3))) (.atom 43)) (.atom 52))) (.mul (.mul (.mul (.mul (.lit 104) (.div (.atom 2) (.pow (.atom 0) 2))) (.mul (.atom 2) (.atom 3))) (.atom 53)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 64) (.div (.atom 2) (.pow (.atom 0) 2))) (.mul (.atom 2) (.atom 3))) (.atom 53)) (.atom 42))) (.mul (.mul (.mul (.lit 16) (.div (.atom 2) (.pow (.atom 0) 2))) (.mul (.atom 2) (.atom 3))) (.atom 54))) (.mul (.mul (.mul (.mul (.lit 544) (.div (.atom 2) (.pow (.atom 0) 2))) (.mul (.atom 2) (.atom 3))) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 208) (.div (.atom 2) (.pow (.atom 0) 2))) (.mul (.atom 2) (.atom 3))) (.atom 52)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 64) (.div (.atom 2) (.pow (.atom 0) 2))) (.mul (.atom 2) (.atom 3))) (.atom 52)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 24) (.div (.atom 2) (.pow (.atom 0) 2))) (.pow (.atom 43) 2)) (.atom 52))) (.mul (.mul (.mul (.mul (.lit 24) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 43)) (.atom 53)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 96) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 43)) (.atom 53)) (.atom 42))) (.mul (.mul (.mul (.lit 24) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 43)) (.atom 54))) (.mul (.mul (.mul (.mul (.lit 48) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 43)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 48) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 43)) (.atom 52)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 96) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 43)) (.atom 52)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 16) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 44)) (.atom 53))) (.mul (.mul (.mul (.mul (.lit 8) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 44)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 32) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 44)) (.atom 52)) (.atom 42))) (.mul (.mul (.mul (.lit 120) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.lit 96) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.pow (.atom 41) 2)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 48) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.atom 41)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 64) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.pow (.atom 42) 3))) (.mul (.mul (.mul (.lit 4) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 45)) (.atom 52))) (.mul (.mul (.mul (.lit 24) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 54)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 24) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 54)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 48) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 54)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 4) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 55)) (.atom 41))) (.mul (.mul (.mul (.lit 16) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 55)) (.atom 42))) (.mul (.mul (.mul (.lit 480) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.mul (.lit 240) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.pow (.atom 41) 3)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 96) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.pow (.atom 41) 2)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.mul (.lit 32) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.atom 41)) (.pow (.atom 42) 3))) (.mul (.mul (.mul (.lit 32) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.pow (.atom 42) 4))) (.mul (.mul (.lit 2) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 56))) (.mul (.lit 16) (.pow (.mul (.atom 2) (.atom 3)) 3))) (.mul (.mul (.lit 136) (.pow (.mul (.atom 2) (.atom 3)) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.lit 240) (.mul (.atom 2) (.atom 3))) (.pow (.atom 41) 4))) (.atom 47)) (.mul (.lit 120) (.pow (.atom 41) 6)))⟩

def pull (n : ℕ) : ShearGd.Dual :=
  if n=57 then corr5 else ShearGd.pull n

end QSR.Integration.Ord.AxisField.Lower.ShearGm
