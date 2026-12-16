import Cut2u
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
attribute [local instance] czW1f
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 150000
variable {O : ValuationSubring K} {σ : ℕ → K} {x y : K} {p q : Data}

theorem getMem (e : Env O σ) (c : Correct σ x p) (ok : p.ok = true) : x ∈ O := by
  obtain ⟨ns,_,eq⟩ := c ok
  have ms : (p.s:K)⁻¹ ∈ O := by simpa only [map_inv₀,map_natCast] using e.co ((p.s:ℂ)⁻¹)
  have m (r : Raw) : r.meaning σ ∈ O := by
    induction r with
    | nil => exact O.zero_mem
    | node n z q ih =>
      have h : value σ n ∈ O :=
        O.toSubring.prod_mem fun i _ => O.toSubring.pow_mem (e.integral _) _
      exact O.toSubring.add_mem (O.toSubring.mul_mem (intCast_mem O.toSubring _) h) ih
  have p₁ := O.toSubring.mul_mem (O.toSubring.mul_mem (m p.p) (O.toSubring.pow_mem e.unit p.d)) ms
  rwa [eq,inv_pow,mul_inv_cancel_right₀ (pow_ne_zero _ e.nz),mul_inv_cancel_right₀
    (Nat.cast_ne_zero.mpr ns)] at p₁

theorem lift (e : Env O σ) (c : Correct σ x p) : Mod O σ x p := fun h => strict c (getMem e c h) h

noncomputable def intD (c : ℤ) : Data :=
  if c < 0 then (Data.lit c.natAbs).neg else Data.lit c.natAbs

theorem intD_spec (σ : ℕ → K) (c : ℤ) : Correct σ (c:K) (intD c) := by
  have g := Correct.lit σ c.natAbs
  unfold intD
  split
  · rename_i h
    convert g.neg using 1
    rw [show c = -(c.natAbs:ℤ) from by omega, Int.cast_neg, Int.cast_natCast, Int.natAbs_neg,Int.natAbs_natCast]
  · rename_i h
    convert g using 1
    rw [← Int.cast_natCast,show (c.natAbs:ℤ)=c from by omega]

noncomputable def seed (m d n : ℕ) (c : ℤ) : Data :=
  let l := Scale2s.kt d n
  (((Data.atom 3).power (m+5-(Scale2s.wtSum n 62+l))).mul ((Data.atom 0).power l)).mul
    ((((Data.atom 1).mul (.atom 2)).power (Scale2s.atn d n)).mul (intD c))

noncomputable def roll (jet : ℕ → Data) (n : ℕ) (a : Data) : ℕ → Data :=
  @Nat.rec (fun _ => Data) a (fun i p =>
    let k := digit n i
    if k = 0 then p else trim (p.mul ((jet i).power k)))

theorem roll_spec (e : Env O σ) {ρ : ℕ → K} {jet : ℕ → Data}
    (jets : ∀ i, Correct σ (ρ i) (jet i)) (n : ℕ) (a : Mod O σ x p) (k : ℕ) :
    Mod O σ (x * ∏ i ∈ Finset.range k, ρ i ^ digit n i) (roll jet n p k) := by
  induction k with
  | zero => simpa only [Finset.range_zero,Finset.prod_empty,mul_one] using a
  | succ k ih =>
    rw [Finset.prod_range_succ,←mul_assoc]
    change Mod _ _ _ (if digit n k = 0 then roll jet n p k else
      trim ((roll jet n p k).mul ((jet k).power (digit n k))))
    split
    · rename_i h;rw [h,pow_zero,mul_one];exact ih
    · exact (ih.mul (lift e ((jets k).power _)) e).trimmed e

noncomputable def row (jet : ℕ → Data) (m d : ℕ) : Raw → Data :=
  @Raw.rec (fun _ => Data) (.lit 0) (fun n c _ r => (roll jet n (seed m d n c) 62).plus r)

theorem row_spec (e : Env O σ) {ρ : ℕ → K} {jet : ℕ → Data}
    (jets : ∀ i, Correct σ (ρ i) (jet i)) (m d : ℕ) (r : Raw) :
    Mod O σ (Scale2s.sum ρ (σ 3) (σ 0) (σ 1*σ 2) m d r) (row jet m d r) := by
  induction r with
  | nil => exact lift e (by simpa only [Nat.cast_zero] using Correct.lit σ 0)
  | node n c r ih =>
    have h := roll_spec e jets n (lift e ((((Correct.atom σ 3).power
      (m+5-(Scale2s.wtSum n 62+Scale2s.kt d n))).mul ((Correct.atom σ 0).power (Scale2s.kt d n))).mul
      ((((Correct.atom σ 1).mul (Correct.atom σ 2)).power (Scale2s.atn d n)).mul (intD_spec σ c)))) 62
    have g : Mod O σ ((c:K)*Scale2s.block ρ (σ 3) (σ 0) (σ 1*σ 2) m d n)
        (roll jet n (seed m d n c) 62) := by
      unfold Scale2s.block value seed
      convert h using 1
      ring
    exact g.plus ih

end QSR.Integration.Ord.AxisField.Lower.PackT.U2

