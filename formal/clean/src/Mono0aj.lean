import Static0ag
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT Triple0ac Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 165000
attribute [local instance] czW1f

structure Scope (O : ValuationSubring K) (s t u : K) (p q r : Weight) (σ : ℕ → K)
    (ρ : ℕ → ResidueField O) (f : PMap) (α : PackT.Data) (l : ℕ) : Prop extends
    Frame O s t u p q r σ where
  nzρ : basis ρ≠0
  parent : Image O ρ (s^l/t) α
  tip : Reduces O (s/u) 0
  slots : ∀ i, i<62 → ∃ v,
    Reduces O (s^p i*t^q i*u^r i*σ i) v ∧ Correct ρ v (f i)

variable {l : ℕ}
variable {O : ValuationSubring K} {s t u : K} {p q r : Weight} {σ : ℕ → K}
variable {ρ : ℕ → ResidueField O} {f : PMap} {α : PackT.Data}

theorem Scope.mono (g : Scope O s t u p q r σ ρ f α l) (n : ℕ) :
    Image O ρ (s^count p n 62*t^count q n 62*u^count r n 62 * PackT.value σ n) (mon f n 62) := by
  have f0 (j : ℕ) (hj : j ≤ 62) :
      Image O ρ (s^count p n j * t^count q n j * u^count r n j *
        (∏ i ∈ Finset.range j, σ i ^ digit n i)) (mon f n j) := by
    induction j with
    | zero =>
      rw [Finset.range_zero,Finset.prod_empty]
      change Image O ρ (s^(0:ℤ)*t^(0:ℤ)*u^(0:ℤ)*1) (.lit 1)
      rw [zpow_zero,zpow_zero,zpow_zero,one_mul,one_mul,mul_one]
      exact ⟨_,Reduces.one O,by simpa only [Nat.cast_one] using Correct.lit ρ 1⟩
    | succ j ih =>
      rw [Finset.prod_range_succ]
      change Image O ρ (s ^ (count p n j + p j * digit n j) *
        t ^ (count q n j + q j * digit n j) * u ^ (count r n j + r j * digit n j) * _)
        (if digit n j=0 then mon f n j else (mon f n j).mul ((f j).power (digit n j)))
      specialize ih (Nat.le_of_succ_le hj)
      by_cases h0 : digit n j=0
      · simpa only [h0,if_true,Nat.cast_zero,mul_zero,add_zero,pow_zero,mul_one] using ih
      rw [if_neg h0]
      have a := Image.pow (show Image O ρ _ _ from g.slots j hj) (digit n j)
      rw [mul_pow,mul_pow,mul_pow,←zpow_natCast,←zpow_natCast,←zpow_natCast,
        ←zpow_mul,←zpow_mul,←zpow_mul] at a
      rw [zpow_add₀ g.ns,zpow_add₀ g.nt,zpow_add₀ g.nu]
      convert ih.mul a using 1
      ring
  exact f0 62 le_rfl


end QSR.Integration.Ord.AxisField.Lower.Double0aj
