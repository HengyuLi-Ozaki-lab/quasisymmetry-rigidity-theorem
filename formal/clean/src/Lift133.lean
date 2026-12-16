import Sub133
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

noncomputable def extend133 (σ : ℕ → K) (j : ℕ) : K :=
  if j < 26 then σ j else actual132 h r j

theorem extend_mem133 {O : ValuationSubring K} (co : ConstantsIn O)
    (σ : ℕ → K) (mem : ∀ j, σ j ∈ O) : ∀ j, extend133 h r σ j ∈ O := by
  intro j
  unfold extend133
  split
  · exact mem _
  · by_cases hj : j ≤ 33
    · have hl : 26 ≤ j := by omega
      interval_cases j
      · exact as_member (co.specialize ((r.m₂ 0) : ℂ))
      · exact as_member (co.specialize ((r.m₂ 1) : ℂ))
      · exact as_member (co.specialize ((r.m₂ 2) : ℂ))
      · exact as_member (co.specialize ((r.f₃ 0) : ℂ))
      · exact as_member (co.specialize ((r.f₃ 1) : ℂ))
      · exact as_member (co.specialize ((r.f₃ 2) : ℂ))
      · exact as_member (co.specialize ((r.f₃ 3) : ℂ))
      · exact as_member (co.specialize ((r.n₂) : ℂ))
    · have e : raw132 j = .lit 0 := by
        unfold raw132
        rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      unfold actual132
      rw [e]
      change ((0:ℕ):K) ∈ O
      rw [Nat.cast_zero]
      exact O.zero_mem

noncomputable def smallSlots133 : Form65 → Bool :=
  @Form65.rec (fun _ => Bool) (fun _ => true) (fun i => decide (i < 18))
    (fun _ _ x y => x && y) (fun _ _ x y => x && y)

theorem restrict133 (σ : ℕ → K) (p : Form65) (ok : smallSlots133 p = true) :
    p.eval (extend133 h r σ) = p.eval σ := by
  induction p with
  | lit => rfl
  | atom j =>
    change decide (j < 18) = true at ok
    have := of_decide_eq_true ok
    exact if_pos (by omega : j < 26)
  | add a b x y =>
    change (smallSlots133 a && smallSlots133 b)=true at ok
    obtain ⟨ea,eb⟩ := Bool.and_eq_true_iff.mp ok
    exact congrArg₂ (· + ·) (x ea) (y eb)
  | mul a b x y =>
    change (smallSlots133 a && smallSlots133 b)=true at ok
    obtain ⟨ea,eb⟩ := Bool.and_eq_true_iff.mp ok
    exact congrArg₂ (· * ·) (x ea) (y eb)

theorem valuePow133 (t : Form65) (σ : ℕ → K) (n : ℕ) :
    (fp133 t n).eval σ = t.eval σ ^ n := by
  induction n with
  | zero => change ((1:ℤ):K)=_; simp
  | succ n ih =>
    change (fp133 t n).eval σ * t.eval σ = _
    rw [ih,pow_succ]

theorem lift133 {σ : ℕ → K} (sq : σ 0 ^ 2 = -1) (lhs m full : Form65)
    (law : ∀ j, (L133 j).eval σ=t133.eval σ^hd133 j*actual132 h r j)
    (zero : lhs.eval (actual132 h r)=0)
    (unit : m.eval σ ≠ 0) (ok : exact133 (comp133 lhs m full)=true) :
    full.eval σ=0 := by
  have eq := exact_spec133 sq _ ok
  change (hom133 t133 L133 lhs).2.eval σ + ((-1:ℤ):K)*(m.eval σ*full.eval σ)=0 at eq
  rw [hom_spec133 _ _ _ _ law,zero,mul_zero,zero_add,Int.cast_neg,Int.cast_one,
      neg_one_mul,neg_eq_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left unit

theorem truncate133 {O : ValuationSubring K} (co : ConstantsIn O)
    {σ : ℕ → K} (mem : ∀ j, σ j ∈ O) (sg : Reduces O (σ 1) 0)
    (sa : Reduces O (σ 9) 0) (sq : σ 0 ^ 2 = -1) (p full : Form65)
    (zero : full.eval (extend133 h r σ)=0) (small : smallSlots133 p = true)
    (ok : test131 (.add full (.mul (.lit (-1)) p)) = true) :
    Error130 O (σ 1) (p.eval σ) := by
  have eq := sound131 (extend_mem133 h r co σ mem) sg sa sq _ ok
  change Error130 O (σ 1) (full.eval (extend133 h r σ) +
    ((-1:ℤ):K)*p.eval (extend133 h r σ)) at eq
  rw [zero,zero_add,Int.cast_neg,Int.cast_one,neg_one_mul,restrict133 h r σ p small] at eq
  unfold Error130 at *
  rw [neg_div] at eq
  simpa only [neg_neg,neg_zero] using eq.neg

end QSR.Integration.Ord.AxisField.Lower

