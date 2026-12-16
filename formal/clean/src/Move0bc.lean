import Clock0bc
import Pull0bc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Slow0bc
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

open Scale0at (Known deriv)
variable {co : ConstantsIn O} {w x t A B₀ P T q : ResidueField O}
variable {j : ℕ} {z v : K}

theorem accel (c : Site h O co w x t) (v : K) :
    δ v = speed h * (time h * deriv (time h) v) := by
  rw [moves h c.toClock.ns c.nx,mul_div_cancel₀ _ c.nx]

theorem move (c : Site h O co w x t)
    (p : Probe (intrinsic h) O (time h) (deriv (time h)) j z q)
    (px : Marked (intrinsic h) O (deriv (time h)) j z (X h) x P)
    (u : Marked (intrinsic h) O (deriv (time h)) j z v A B₀) :
    Marked (intrinsic h) O (deriv (time h)) j z (δ v) 0 (-w*(q*B₀)) := by
  have n := p.num 2
  simp only [Nat.cast_ofNat] at n
  have b := (n.neg.mul px p).mul (u.euler p) p
  simp only [mul_zero,zero_add,neg_mul,c.hx] at b
  rw [accel c]
  simpa only [speed,neg_mul] using b

theorem along (c : Site h O co w x t)
    (p : Probe (intrinsic h) O (time h) (deriv (time h)) j z q)
    (px : Marked (intrinsic h) O (deriv (time h)) j z (X h) x P)
    (u : Known (intrinsic h) O (deriv (time h)) j z v) (n : ℕ) :
    Known (intrinsic h) O (deriv (time h)) j z (δ^[n] v) := by
  induction n with
  | zero => exact u
  | succ n ih =>
    obtain ⟨_,_,b⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨_,_,move c p px b⟩

theorem constEntry (r : Remaining) (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 16) :
    pull (symbolW0q h r) i = algebraMap ℂ K ((Taylor0av.consts m r i):ℂ) := by
  interval_cases i <;> rfl

theorem entryX (r : Remaining) (i : ℕ) (lo : 42 ≤ i) (hi : i<52) :
    pull (symbolW0q h r) i = δ^[i-42] (X h) := by
  interval_cases i <;> rfl

theorem entryT (r : Remaining) (i : ℕ) (lo : 52 ≤ i) (hi : i<62) :
    pull (symbolW0q h r) i = δ^[i-52] (torque h) := by
  interval_cases i <;> rfl

theorem entryZero (i : ℕ) (hz : i≠0) (ha : ¬ (2 ≤ i ∧ i≤16)) (hb : ¬ (41 ≤ i ∧ i<62)) :
    pull σ i=0 := by
  unfold pull entry
  rw [if_neg hz,if_neg (not_or.mpr ⟨ha,hb⟩)]
  exact Nat.cast_zero

theorem markAll (r : Remaining) (c : Site h O co w x t)
    (p : Probe (intrinsic h) O (time h) (deriv (time h)) j z q)
    (pw : Known (intrinsic h) O (deriv (time h)) j z (W h))
    (px : Marked (intrinsic h) O (deriv (time h)) j z (X h) x P)
    (pt : Known (intrinsic h) O (deriv (time h)) j z (torque h)) :
    ∀ i, Known (intrinsic h) O (deriv (time h)) j z (pull (symbolW0q h r) i) := by
  intro i
  by_cases hz : i=0
  · subst i;exact ⟨_,_,p.param⟩
  by_cases ha : 2 ≤ i ∧ i ≤ 16
  · rw [constEntry r i ha.1 ha.2];exact ⟨_,_,p.val _⟩
  by_cases hw : i=41
  · subst i;exact pw
  by_cases hx : 42 ≤ i ∧ i<52
  · rw [entryX r i hx.1 hx.2]
    exact along c p px ⟨_,_,px⟩ _
  by_cases ht : 52 ≤ i ∧ i<62
  · rw [entryT r i ht.1 ht.2]
    exact along c p px pt _
  rw [entryZero i hz ha (by omega)]
  exact ⟨_,_,p.zero⟩

theorem shear (h : Ready u m) :
    δ (W h) + (W h)^2 + (realInclusion m.a*realInclusion m.b) -
      (realInclusion m.a*(realInclusion m.lam-2*torque h))*time h +
      (realInclusion m.a)^2*(time h)^2 = 0 := by
  have v : δ (W h) + realInclusion m.a * realInclusion m.b + (W h)^2 =
       realInclusion m.a*realInclusion m.lam/(k h)^2 - (realInclusion m.a)^2 / (k h)^4 -
       2*(realInclusion m.a*torque h/(k h)^2) := shear_law h
  unfold time Time0t.U₀
  linear_combination v

end QSR.Integration.Ord.AxisField.Lower.Slow0bc
