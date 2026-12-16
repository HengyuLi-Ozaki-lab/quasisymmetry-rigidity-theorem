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

noncomputable def key (n : ℕ) : ℕ :=
  n%65536+(digit n 1 % 2)*65536 + n/(65536^2)*(65536^2)

theorem keyDigit (n j : ℕ) :
    digit (key n) j = if j = 1 then digit n 1 % 2 else digit n j := by
  have le : n%65536+(digit n 1 % 2)*65536 < 65536^2 := by omega
  match j with
  | 0 => simp [digit,key];omega
  | 1 =>
    simp only [if_true,digit,key,pow_one]
    omega
  | j+2 =>
    rw [if_neg (by omega)]
    unfold digit key
    rw [pow_add, Nat.mul_comm (65536^j), ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 2
    omega

theorem keyValue (e : Env O σ) (n : ℕ) :
    value σ n = (-1:K)^(digit n 1 / 2) * value σ (key n) := by
  unfold value
  rw [← Finset.mul_prod_erase _ _ (show 1 ∈ Finset.range 62 by decide),
      ← Finset.mul_prod_erase (Finset.range 62) (fun j => σ j ^ digit (key n) j)
        (show 1 ∈ Finset.range 62 by decide)]
  rw [←mul_assoc,keyDigit,if_pos rfl,← e.sq,←pow_mul,←pow_add, Nat.div_add_mod]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [keyDigit,if_neg (Finset.mem_erase.mp hj).1]

noncomputable def flat : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun n c _ r =>
    (Raw.node (key n) (c*((-1:ℤ)^(digit n 1 / 2))) .nil).plus r)

theorem flat_spec (e : Env O σ) (r : Raw) (b : ℕ) (h : r.cap b) :
    (flat r).cap b ∧ (flat r).meaning σ = r.meaning σ := by
  induction r with
  | nil => exact ⟨trivial,rfl⟩
  | node n c r ih =>
    obtain ⟨cap,eq⟩ := ih h.2
    have a : Good b (key n) := by
      intro j hj
      rw [keyDigit]
      split
      · subst j
        exact (Nat.mod_le _ _).trans (h.1 1 hj)
      · exact h.1 _ hj
    let p := Raw.node (key n) (c*((-1:ℤ)^(digit n 1 / 2))) .nil
    change (p.plus (flat r)).cap b ∧ _
    refine ⟨Raw.plus_cap ⟨a,trivial⟩ cap,?_⟩
    change (p.plus (flat r)).meaning σ = _
    rw [Raw.plus_spec,eq,Raw.mn _ n c r,keyValue e n]
    unfold p
    rw [Raw.mn,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    change _ + (0:K) + _ = _
    ring

noncomputable def squash (p : Data) : Data := {p with p := flat p.p}

theorem Mod.squash (a : Mod O σ x p) (e : Env O σ) : Mod O σ x (U2.squash p) := by
  intro h
  obtain ⟨mx,y,my,c⟩ := a h
  obtain ⟨ns,cap,eq⟩ := c h
  obtain ⟨d,g⟩ := flat_spec e _ _ cap
  exact ⟨mx,y,my,fun _ => ⟨ns,d,g.trans eq⟩⟩

end QSR.Integration.Ord.AxisField.Lower.PackT.U2

