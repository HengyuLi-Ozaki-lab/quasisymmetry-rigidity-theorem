import Free55
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Left
open QSR.Target QSR.LocalJet Third IsLocalRing Fast QSR.Projection QSR.Projection.Gauged
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)


structure Matches (x : K) (X : Term55) : Prop where
  value : x = read55 h r X

section
variable {h : Ready u m} {r : Remaining} {x y : K} {X Y : Term55}

theorem same (e : x=y) (p : Matches h r y X) : Matches h r x X := e.symm ▸ p

theorem plus (p : Matches h r x X) (q : Matches h r y Y) :
    Matches h r (x+y) (.add X Y) :=
  ⟨congrArg₂ (· + ·) p.value q.value⟩
theorem minus (p : Matches h r x X) (q : Matches h r y Y) :
    Matches h r (x-y) (.sub X Y) :=
  ⟨congrArg₂ (· - ·) p.value q.value⟩
theorem times (p : Matches h r x X) (q : Matches h r y Y) :
    Matches h r (x*y) (.mul X Y) :=
  ⟨congrArg₂ (· * ·) p.value q.value⟩
theorem over (p : Matches h r x X) (q : Matches h r y Y) :
    Matches h r (x/y) (.div X Y) :=
  ⟨congrArg₂ (· / ·) p.value q.value⟩
theorem flipSign (p : Matches h r x X) : Matches h r (-x) (.neg X) :=
  ⟨congrArg (fun a : K => -a) p.value⟩
theorem rate (p : Matches h r x X) : Matches h r (δ x) (.der X) :=
  ⟨congrArg δ p.value⟩
theorem power (p : Matches h r x X) (n : ℕ) : Matches h r (x^n) (.pow X n) :=
  ⟨congrArg (fun a : K => a^n) p.value⟩

theorem zeroValue (p : Matches h r x (.lit 0)) : x = 0 := p.value.trans (show ((0:ℕ):K) = 0 from Nat.cast_zero)
theorem oneValue (p : Matches h r x (.lit 1)) : x = 1 := p.value.trans (show ((1:ℕ):K) = 1 from Nat.cast_one)
theorem add0L (p : Matches h r x (.lit 0)) (q : Matches h r y Y) :
    Matches h r (x+y) Y := same (by rw [zeroValue p,zero_add]) q
theorem add0R (p : Matches h r x X) (q : Matches h r y (.lit 0)) :
    Matches h r (x+y) X := same (by rw [zeroValue q,add_zero]) p
theorem sub0R (p : Matches h r x X) (q : Matches h r y (.lit 0)) :
    Matches h r (x-y) X := same (by rw [zeroValue q,sub_zero]) p
theorem mul0L (p : Matches h r x (.lit 0)) (_q : Matches h r y Y) :
    Matches h r (x*y) (.lit 0) := same (by rw [zeroValue p,zero_mul]) p
theorem mul0R (_p : Matches h r x X) (q : Matches h r y (.lit 0)) :
    Matches h r (x*y) (.lit 0) := same (by rw [zeroValue q,mul_zero]) q
theorem mul1L (p : Matches h r x (.lit 1)) (q : Matches h r y Y) :
    Matches h r (x*y) Y := same (by rw [oneValue p,one_mul]) q
theorem mul1R (p : Matches h r x X) (q : Matches h r y (.lit 1)) :
    Matches h r (x*y) X := same (by rw [oneValue q,mul_one]) p
theorem over1 (p : Matches h r x X) (q : Matches h r y (.lit 1)) :
    Matches h r (x/y) X := same (by rw [oneValue q,div_one]) p
theorem flip0 (p : Matches h r x (.lit 0)) :
    Matches h r (-x) (.lit 0) := same (by rw [zeroValue p,neg_zero]) p
theorem rate0 (p : Matches h r x (.lit 0)) :
    Matches h r (δ x) (.lit 0) := same (by rw [zeroValue p,map_zero]) p

end

theorem natural (n : ℕ) : Matches h r (n:K) (.lit n) := ⟨rfl⟩
theorem zBase : Matches h r 0 (.lit 0) := ⟨(show ((0:ℕ):K) = 0 from Nat.cast_zero).symm⟩
theorem oBase : Matches h r 1 (.lit 1) := ⟨(show ((1:ℕ):K) = 1 from Nat.cast_one).symm⟩
theorem nBase2 : Matches h r 2 (.lit 2) := ⟨rfl⟩
theorem nBase3 : Matches h r 3 (.lit 3) := ⟨rfl⟩
theorem nBase4 : Matches h r 4 (.lit 4) := ⟨rfl⟩
theorem nBase6 : Matches h r 6 (.lit 6) := ⟨rfl⟩
theorem nBase7 : Matches h r 7 (.lit 7) := ⟨rfl⟩
theorem nBase8 : Matches h r 8 (.lit 8) := ⟨rfl⟩
theorem input (n : ℕ) : Matches h r (symbol55 h r n) (.atom n) := ⟨rfl⟩

section
variable {A B C : Type} [AddCommMonoid C] (f : A → B → C) (v : Series A) (w : Series B)
theorem expand00 : conv f v w 0 0 =
    (f (v 0 0) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
theorem expand01 : conv f v w 0 1 =
    (f (v 0 0) (w 0 1) + f (v 0 1) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
theorem expand02 : conv f v w 0 2 =
    (f (v 0 0) (w 0 2) + f (v 0 1) (w 0 1) + f (v 0 2) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
theorem expand03 : conv f v w 0 3 =
    (f (v 0 0) (w 0 3) + f (v 0 1) (w 0 2) + f (v 0 2) (w 0 1) + f (v 0 3) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
theorem expand10 : conv f v w 1 0 =
    (f (v 0 0) (w 1 0)) +
    (f (v 1 0) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
theorem expand11 : conv f v w 1 1 =
    (f (v 0 0) (w 1 1) + f (v 0 1) (w 1 0)) +
    (f (v 1 0) (w 0 1) + f (v 1 1) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
theorem expand12 : conv f v w 1 2 =
    (f (v 0 0) (w 1 2) + f (v 0 1) (w 1 1) + f (v 0 2) (w 1 0)) +
    (f (v 1 0) (w 0 2) + f (v 1 1) (w 0 1) + f (v 1 2) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
theorem expand13 : conv f v w 1 3 =
    (f (v 0 0) (w 1 3) + f (v 0 1) (w 1 2) + f (v 0 2) (w 1 1) + f (v 0 3) (w 1 0)) +
    (f (v 1 0) (w 0 3) + f (v 1 1) (w 0 2) + f (v 1 2) (w 0 1) + f (v 1 3) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
theorem expand20 : conv f v w 2 0 =
    (f (v 0 0) (w 2 0)) +
    (f (v 1 0) (w 1 0)) +
    (f (v 2 0) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
theorem expand21 : conv f v w 2 1 =
    (f (v 0 0) (w 2 1) + f (v 0 1) (w 2 0)) +
    (f (v 1 0) (w 1 1) + f (v 1 1) (w 1 0)) +
    (f (v 2 0) (w 0 1) + f (v 2 1) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
theorem expand22 : conv f v w 2 2 =
    (f (v 0 0) (w 2 2) + f (v 0 1) (w 2 1) + f (v 0 2) (w 2 0)) +
    (f (v 1 0) (w 1 2) + f (v 1 1) (w 1 1) + f (v 1 2) (w 1 0)) +
    (f (v 2 0) (w 0 2) + f (v 2 1) (w 0 1) + f (v 2 2) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
theorem expand23 : conv f v w 2 3 =
    (f (v 0 0) (w 2 3) + f (v 0 1) (w 2 2) + f (v 0 2) (w 2 1) + f (v 0 3) (w 2 0)) +
    (f (v 1 0) (w 1 3) + f (v 1 1) (w 1 2) + f (v 1 2) (w 1 1) + f (v 1 3) (w 1 0)) +
    (f (v 2 0) (w 0 3) + f (v 2 1) (w 0 2) + f (v 2 2) (w 0 1) + f (v 2 3) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
theorem expand30 : conv f v w 3 0 =
    (f (v 0 0) (w 3 0)) +
    (f (v 1 0) (w 2 0)) +
    (f (v 2 0) (w 1 0)) +
    (f (v 3 0) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
theorem expand31 : conv f v w 3 1 =
    (f (v 0 0) (w 3 1) + f (v 0 1) (w 3 0)) +
    (f (v 1 0) (w 2 1) + f (v 1 1) (w 2 0)) +
    (f (v 2 0) (w 1 1) + f (v 2 1) (w 1 0)) +
    (f (v 3 0) (w 0 1) + f (v 3 1) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
theorem expand32 : conv f v w 3 2 =
    (f (v 0 0) (w 3 2) + f (v 0 1) (w 3 1) + f (v 0 2) (w 3 0)) +
    (f (v 1 0) (w 2 2) + f (v 1 1) (w 2 1) + f (v 1 2) (w 2 0)) +
    (f (v 2 0) (w 1 2) + f (v 2 1) (w 1 1) + f (v 2 2) (w 1 0)) +
    (f (v 3 0) (w 0 2) + f (v 3 1) (w 0 1) + f (v 3 2) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
theorem expand33 : conv f v w 3 3 =
    (f (v 0 0) (w 3 3) + f (v 0 1) (w 3 2) + f (v 0 2) (w 3 1) + f (v 0 3) (w 3 0)) +
    (f (v 1 0) (w 2 3) + f (v 1 1) (w 2 2) + f (v 1 2) (w 2 1) + f (v 1 3) (w 2 0)) +
    (f (v 2 0) (w 1 3) + f (v 2 1) (w 1 2) + f (v 2 2) (w 1 1) + f (v 2 3) (w 1 0)) +
    (f (v 3 0) (w 0 3) + f (v 3 1) (w 0 2) + f (v 3 2) (w 0 1) + f (v 3 3) (w 0 0)) := by
  simp [conv, Finset.sum_range_succ]
end

noncomputable def aK : AddCommMonoid K := inferInstance
noncomputable def vK : AddCommMonoid (Vec K) := inferInstance
noncomputable def rK : AddGroup K := inferInstance
noncomputable def sK : Sub (Series K) := inferInstance
noncomputable def tK : Add (Series K) := inferInstance
noncomputable def wK : Field K := inferInstance

end QSR.Integration.Ord.AxisField.Lower.Left

