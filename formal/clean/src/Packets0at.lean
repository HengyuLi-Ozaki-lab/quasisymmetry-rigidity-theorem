import Uniform0at
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Scale0at
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Normal0as
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
variable {s : K} {σ : ℕ→K}

abbrev Parts := List (ℕ × Term55)

noncomputable def assemble (g : Parts) : Term55 :=
  g.foldr (fun x a => .add x.2 a) (.lit 0)

noncomputable def whole (g : Parts) : Bool :=
  g.all (fun x => valid x.2 && (grade x.2 == 2*x.1))

noncomputable def square : Term55 := .div (.neg (.lit 4)) (.pow (.atom 0) 2)

noncomputable def compile (g : Parts) : Term55 :=
  g.foldr (fun x a => .add (.mul (.pow square x.1) (erase x.2)) a) (.lit 0)

theorem switch (g : Parts) (ok : whole g=true) (eq : s^2 = -4/(σ 0)^2) :
    pval (grid σ s) (assemble g) = pval σ (compile g) := by
  induction g with
  | nil => rfl
  | cons x xs ih =>
    change (valid x.2 && (grade x.2 == 2*x.1) && whole xs) = true at ok
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at ok
    change pval (grid σ s) x.2 + pval (grid σ s) (assemble xs) =
      pval σ square^x.1*pval σ (erase x.2) + pval σ (compile xs)
    have val : pval σ square = -4/(σ 0)^2 := rfl
    rw [uniform σ s _ ok.1.1,ih ok.2,ok.1.2,pow_mul,eq,val]

theorem zero {g : Parts} {d : PackT.Data} (ok : whole g=true) (eq : s^2 = -4/(σ 0)^2)
    (nz : basis σ≠0) (raw : PackT.Correct σ 0 d)
    (test : zeroCheck ((runCode (compile g)).plus d.neg)=true) :
    pval (grid σ s) (assemble g) = 0 := by
  rw [switch g ok eq]
  have h := (pval_spec σ nz (compile g)).plus raw.neg
  rw [neg_zero,add_zero] at h
  exact zero_spec h nz test

noncomputable def retain (n : ℕ) : Term55 :=
  .pow square n

noncomputable def slope (c a : ℕ) : Term55 :=
  .mul (.lit c) (.pow (.atom 2) a)

noncomputable def package (c a n : ℕ) (d : PackT.Data) : PackT.Data :=
  (runCode (.mul (slope c a) (retain n))).mul d

theorem package_ok {d : PackT.Data} (nz : basis σ≠0)
    (v : PackT.Correct σ 0 d) (c a n : ℕ) : PackT.Correct σ 0 (package c a n d) := by
  have h := (pval_spec σ nz (.mul (slope c a) (retain n))).mul v
  rw [mul_zero] at h
  exact h

end QSR.Integration.Ord.AxisField.Lower.Scale0at
