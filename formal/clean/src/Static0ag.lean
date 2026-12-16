import Run0ag
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Cone0ag
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT Triple0ac
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 165000
attribute [local instance] czW1f

noncomputable def eval {F : Type} [Field F] (ρ : ℕ → F) : Term55 → F :=
  @Term55.rec (fun _ => F) ρ (fun n => (n:F))
    (fun _ _ a b => a+b) (fun _ _ a b => a*b) (fun _ a => -a)
    (fun _ a => a⁻¹) (fun _ _ => 0)
    (fun _ _ a b => a-b) (fun _ _ a b => a/b) (fun _ n a => a^n)

theorem eval_spec {F : Type} [Field F] [CharZero F] (ρ : ℕ → F) (nz : basis ρ≠0)
    (x : Term55) : Correct ρ (eval ρ x) (runCode x) := by
  induction x with
  | atom i => exact Correct.atom _ i
  | lit n => exact Correct.lit _ n
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.mul b
  | neg _ a => exact a.neg
  | inv _ a => exact a.inverse nz
  | der _ a => intro f; contradiction
  | sub x y a b =>
    change Correct _ (eval ρ x - eval ρ y) _
    rw [sub_eq_add_neg]
    exact a.plus b.neg
  | div x y a b =>
    change Correct _ (eval ρ x / eval ρ y) _
    rw [div_eq_mul_inv]
    exact a.mul (b.inverse nz)
  | pow x n a => exact a.power n

noncomputable def wind (f : PackT.Data) : ℕ → PackT.Data :=
  @Nat.rec (fun _ => PackT.Data) f
    (fun j d => (((PackT.Data.lit (j+1)).mul (.atom 6)).neg).mul d)

noncomputable def spin : Term55 := .div (.sub (.sub (.mul (.atom 6) (.atom 7))
  (.pow (.atom 7) 2)) (.pow (.atom 2) 2)) (.mul (.lit 2) (.atom 2))

noncomputable def chart (j : ℕ) : PackT.Data :=
  if j=0 then .lit 1 else if j=2 then .atom 2 else if j=41 then .atom 7 else
    if j<42 then .bad else if j<52 then
      wind (runCode (.div (.atom 6) (.lit 2))) (j-42)
    else wind (runCode spin) (j-52)

noncomputable def vars {F : Type} [Field F] (a f y : F) (j : ℕ) : F :=
  if j=0 then 1 else if j=2 then a else if j=6 then f else if j=7 then y else 0

noncomputable def sWeight := wt (-1) 0 0
noncomputable def tWeight := wt 0 1 1
noncomputable def uWeight := wt 0 0 0

noncomputable def ordTest (m : PackT.Data) : Bool :=
  admitData sWeight tWeight uWeight 0 0 0 m

noncomputable def ordEval (m : PackT.Data) : PackT.Data :=
  result chart (.lit 1) sWeight tWeight uWeight 0 0 0 m

abbrev Normal (O : ValuationSubring K) (z : K) (σ : ℕ → K) (a f y : ResidueField O) :=
  Lens O z (z^2) z sWeight tWeight uWeight σ (vars a f y) chart (.lit 1)

theorem normal {O : ValuationSubring K} {z : K} {σ : ℕ → K} {a f y : ResidueField O}
    {m : PackT.Data} (g : Normal O z σ a f y) (val : Correct σ 0 m) (ok : ordTest m=true)
    (p : Term55) (test : zeroCheck ((runCode p).plus (ordEval m).neg)=true) :
    eval (vars a f y) p=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  exact g.exact val ok (eval_spec _ g.nzρ p) test

end QSR.Integration.Ord.AxisField.Lower.Cone0ag
