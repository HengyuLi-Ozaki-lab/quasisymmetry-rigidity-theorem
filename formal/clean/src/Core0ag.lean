import Frame0ad
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Cone0ag
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT Triple0ac
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 165000
attribute [local instance] czW1f

abbrev PMap := ℕ → PackT.Data

noncomputable def mon (f : PMap) (n : ℕ) : ℕ → PackT.Data :=
  @Nat.rec (fun _ => PackT.Data) (.lit 1)
    (fun j u => if digit n j=0 then u else u.mul ((f j).power (digit n j)))

noncomputable def integer (d : ℤ) : PackT.Data :=
  if d<0 then (PackT.Data.lit d.natAbs).neg else .lit d.natAbs

structure Lens (O : ValuationSubring K) (s t u : K) (p q r : Weight) (σ : ℕ → K)
    (ρ : ℕ → ResidueField O) (f : PMap) (α : PackT.Data) : Prop extends
    Frame O s t u p q r σ where
  nzρ : basis ρ≠0
  parent : ∃ a, Reduces O (s^2/t) a ∧ Correct ρ a α
  slots : ∀ i, i<62 → ∃ v,
    Reduces O (s^p i*t^q i*u^r i*σ i) v ∧ Correct ρ v (f i)

variable {O : ValuationSubring K} {s t u : K} {p q r : Weight} {σ : ℕ → K}
variable {ρ : ℕ → ResidueField O} {f : PMap} {α : PackT.Data}

def Image (O : ValuationSubring K) (ρ : ℕ → ResidueField O) (x : K) (w : PackT.Data) : Prop :=
  ∃ v, Reduces O x v ∧ Correct ρ v w

theorem Image.add {x y : K} {w z : PackT.Data}
    (a : Image O ρ x w) (b : Image O ρ y z) : Image O ρ (x+y) (w.plus z) := by
  obtain ⟨u,ru,cu⟩ := a
  obtain ⟨v,rv,cv⟩ := b
  exact ⟨_,ru.add rv,cu.plus cv⟩

theorem Image.mul {x y : K} {w z : PackT.Data}
    (a : Image O ρ x w) (b : Image O ρ y z) : Image O ρ (x*y) (w.mul z) := by
  obtain ⟨u,ru,cu⟩ := a
  obtain ⟨v,rv,cv⟩ := b
  exact ⟨_,ru.mul rv,cu.mul cv⟩

theorem Image.neg {x : K} {w : PackT.Data}
    (a : Image O ρ x w) : Image O ρ (-x) w.neg := by
  obtain ⟨u,ru,cu⟩ := a
  exact ⟨_,ru.neg,cu.neg⟩

theorem Image.pow {x : K} {w : PackT.Data}
    (a : Image O ρ x w) (n : ℕ) : Image O ρ (x^n) (w.power n) := by
  obtain ⟨u,ru,cu⟩ := a
  exact ⟨_,ru.pow n,cu.power n⟩

theorem Image.zero {x : K} (hx : Reduces O x 0) :
    Image O ρ x (.lit 0) := ⟨_,hx,by simpa only [Nat.cast_zero] using Correct.lit ρ 0⟩

theorem Image.int (co : ConstantsIn O) (d : ℤ) : Image O ρ (d:K) (integer d) := by
  have h : Reduces O (d:K) (d:ResidueField O) := by simpa only [map_intCast] using co.specialize (d:ℂ)
  refine ⟨_,h,?_⟩
  unfold integer
  split
  · next hn =>
      convert (Correct.lit ρ d.natAbs).neg using 1
      rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_neg hn,Int.cast_neg,neg_neg]
  · next hn =>
      convert Correct.lit ρ d.natAbs using 1
      rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg (not_lt.mp hn)]

theorem Lens.mono (g : Lens O s t u p q r σ ρ f α) (n : ℕ) :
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

end QSR.Integration.Ord.AxisField.Lower.Cone0ag
