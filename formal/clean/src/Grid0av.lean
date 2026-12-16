import Series0av
import Slots0at
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Taylor0av
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Normal0as Scale0at
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
variable {s : K} {σ : ℕ→K}
variable {w t : ResidueField O} {x : K} {a v b : ℕ→ResidueField O}

theorem track_jet {k : ℕ} (c : Scene h O s w t)
    (g : Jet O (deriv s) (δ s) v) (u : Jet O (deriv s) (s^k*x) a)
    (mx : x∈intrinsic h) (n : ℕ) :
    Jet O (deriv s) (s^(n+k)*δ^[n] x) (track v k a n) := by
  have m (n : ℕ) : δ^[n] x∈intrinsic h := by
    induction n with
    | zero => exact mx
    | succ n ih => rw [Function.iterate_succ_apply']; exact intrinsic_stable h _ ih
  induction n with
  | zero => rw [zero_add,Function.iterate_zero_apply];exact u
  | succ n ih =>
    rw [Function.iterate_succ_apply',show n+1+k=n+k+1 by omega,
      next_eq (c.rate0.nonzero one_ne_zero)]
    exact g.mul ((ih.euler c.toClock (mul_mem (pow_mem c.ms _) (m n))).sub
      ((natural c.co _).mul ih))

noncomputable def consts (m : Mark Ω B Ψ) (r : Remaining) (i : ℕ) : ℝ :=
  if i=2 then m.a else if i=3 then m.b else if i=4 then m.lam else
  if i=5 then r.K₀ else if i=6 then r.p₂ 0 else if i=7 then r.p₂ 1 else
  if i=8 then r.p₂ 2 else if i=9 then r.m₂ 0 else if i=10 then r.m₂ 1 else
  if i=11 then r.m₂ 2 else if i=12 then r.f₃ 0 else if i=13 then r.f₃ 1 else
  if i=14 then r.f₃ 2 else if i=15 then r.f₃ 3 else if i=16 then r.n₂ else 0

noncomputable def assign {E : Type} [Field E] (labels v W T : ℕ→E) (i : ℕ) : ℕ→E :=
  if i=0 then Taylor0av.shift else if 2 ≤ i ∧ i≤16 then sc (labels i) else
  if i=41 then W else if 42 ≤ i ∧ i<52 then track v 1 (-v) (i-42) else
  if 52 ≤ i ∧ i<62 then track v 0 T (i-52) else 0

theorem grid_jet (r : Remaining) (c : Scene h O s w t)
    (g : Jet O (deriv s) (δ s) v) (rw : Jet O (deriv s) (W h) a)
    (rt : Jet O (deriv s) (torque h) b) (i : ℕ) :
    Jet O (deriv s) (grid (symbolW0q h r) s i)
      (assign (fun j => putConstant c.co ((consts m r j):ℂ)) v a b i) := by
  rw [assign]
  split_ifs with a0 lo wi xi ti
  · subst i;rw [grid0];exact time c.toClock
  · have eq : symbolW0q h r i = algebraMap ℂ K ((consts m r i):ℂ) := by
      obtain ⟨l,q⟩ := lo
      interval_cases i <;> rfl
    rw [grid_le lo.1 lo.2,eq]
    exact constant c.co _
  · subst i;rw [grid_w];exact rw
  · have px : Jet O (deriv s) (s^1*X h) (-v) := by
      rw [pow_one,← neg_eq_iff_eq_neg.mpr c.rate];exact g.neg
    have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    obtain ⟨n,rfl⟩ : ∃ n, i=n+42 := ⟨i-42,by omega⟩
    rw [grid_x r s n (by omega),Nat.add_sub_cancel]
    exact track_jet c g px (l (first_coords h).2.2.2) n
  · have pt : Jet O (deriv s) (s^0*torque h) b := by
      rw [pow_zero,one_mul];exact rt
    obtain ⟨n,rfl⟩ : ∃ n, i=n+52 := ⟨i-52,by omega⟩
    rw [grid_t r s n (by omega),Nat.add_sub_cancel]
    exact track_jet c g pt (torsion_mem h) n
  · rw [grid_skip a0 lo (by omega)]
    exact zero c.co

end QSR.Integration.Ord.AxisField.Lower.Taylor0av
