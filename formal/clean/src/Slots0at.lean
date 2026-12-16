import Known0at
import Clock0at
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

variable {j : ℕ} {z x : K} {q a b A w t : ResidueField O}
variable {I : IntermediateField ℂ K}

theorem next_eq (d : δ s≠0) (n : ℕ) (x : K) :
    s^(n+1)*δ x = δ s*(s*deriv s (s^n*x)-n*(s^n*x)) := by
  have d0 (x : K) : δ s*deriv s x=δ x := mul_inv_cancel_left₀ d _
  rw [mul_sub,←mul_assoc,mul_comm (δ s) s,mul_assoc,d0,Derivation.leibniz,smul_eq_mul,
    smul_eq_mul,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ,pow_succ]
    ring

theorem shift (p : Probe I O s (deriv s) j z q)
    (v : Marked I O (deriv s) j z (δ s) 1 A) (n : ℕ)
    (u : Marked I O (deriv s) j z (s^n*x) a b) :
    Marked I O (deriv s) j z (s^(n+1)*δ x) (-(n*a))
      ((q-n)*b-n*a*A) := by
  rw [next_eq (v.rx.nonzero one_ne_zero)]
  convert v.mul ((u.euler p).sub ((p.num n).mul u p)) p using 1 <;> ring

theorem iterate (p : Probe I O s (deriv s) j z q)
    (v : Marked I O (deriv s) j z (δ s) 1 A) (m : ℕ)
    (u : Known I O (deriv s) j z (s^m*x)) (n : ℕ) :
    Known I O (deriv s) j z (s^(n+m)*δ^[n] x) := by
  induction n with
  | zero => rwa [zero_add,Function.iterate_zero_apply]
  | succ n h =>
    obtain ⟨_,_,u⟩ := h
    rw [Function.iterate_succ_apply',show n+1+m=n+m+1 by omega]
    exact ⟨_,_,shift p v (n+m) u⟩

theorem grid0 (σ : ℕ→K) (s : K) : grid σ s 0=s := by
  change s^1*(↑(1:ℕ):K)=s
  rw [pow_one,Nat.cast_one,mul_one]

theorem grid_le {i : ℕ} (n : 2≤ i) (o : i≤16) (σ : ℕ→K) (s : K) : grid σ s i=σ i := by
  have wt0 : wt i=0 := by unfold wt; split_ifs <;> omega
  have lab : label i=.atom i := by unfold label; split_ifs <;> first | rfl | omega
  rw [grid,wt0,lab,pow_zero,one_mul]
  rfl

theorem grid_w (r : Remaining) (s : K) : grid (symbolW0q h r) s 41=W h := by
  change s^0*W h=W h
  rw [pow_zero,one_mul]

theorem grid_x (r : Remaining) (s : K) (n : ℕ) (b : n<10) :
    grid (symbolW0q h r) s (n+42)=s^(n+1)*δ^[n] (X h) := by
  have wt0 : wt (n+42)=n+1 := by rw [wt,if_neg (by omega),if_pos (by omega)]; omega
  have lab : label (n+42)=.atom (n+42) := by rw [label,if_neg (by omega),if_pos (.inr (by omega))]
  rw [grid,wt0,lab]
  change _ * symbolW0q h r (n+42)=_
  rw [symbolW0q,if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]

theorem grid_t (r : Remaining) (s : K) (n : ℕ) (b : n<10) :
    grid (symbolW0q h r) s (n+52)=s^n*δ^[n] (torque h) := by
  have wt0 : wt (n+52)=n := by rw [wt,if_neg (by omega),if_neg (by omega)]; omega
  have lab : label (n+52)=.atom (n+52) := by rw [label,if_neg (by omega),if_pos (.inr (by omega))]
  rw [grid,wt0,lab]
  change _ * symbolW0q h r (n+52)=_
  rw [symbolW0q,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
  rfl

theorem grid_skip {n : ℕ} (k : n≠0) (l : ¬ (2≤n ∧ n≤16)) (o : ¬ (41≤n ∧ n≤61)) :
    grid σ s n=0 := by
  rw [grid,label,if_neg k,if_neg (not_or.mpr ⟨l,o⟩)]
  change _ * (↑(0:ℕ):K)=0
  rw [Nat.cast_zero,mul_zero]

theorem grid_all (r : Remaining) (c : Scene h O s w t)
    (p : Probe (intrinsic h) O s (deriv s) j z q)
    (v : Marked (intrinsic h) O (deriv s) j z (δ s) 1 A)
    (hw : Known (intrinsic h) O (deriv s) j z (W h))
    (ht : Known (intrinsic h) O (deriv s) j z (torque h)) :
    ∀ i, Known (intrinsic h) O (deriv s) j z (grid (symbolW0q h r) s i) := by
  intro i
  by_cases g : i=0
  · subst i;rw [grid0];exact ⟨_,_,p.param⟩
  by_cases e : 2≤ i ∧ i≤16
  · have rel (x : ℝ) : Known (intrinsic h) O (deriv s) j z (realInclusion x) :=
      ⟨_,_,p.val x⟩
    rw [grid_le e.1 e.2]
    obtain ⟨hi,ho⟩ := e
    interval_cases i
    · exact rel m.a
    · exact rel m.b
    · exact rel m.lam
    · exact rel r.K₀
    · exact rel (r.p₂ 0)
    · exact rel (r.p₂ 1)
    · exact rel (r.p₂ 2)
    · exact rel (r.m₂ 0)
    · exact rel (r.m₂ 1)
    · exact rel (r.m₂ 2)
    · exact rel (r.f₃ 0)
    · exact rel (r.f₃ 1)
    · exact rel (r.f₃ 2)
    · exact rel (r.f₃ 3)
    · exact rel r.n₂
  by_cases o : 41≤ i ∧ i≤61
  · by_cases m0 : i=41
    · rw [m0,grid_w];exact hw
    by_cases m1 : i<52
    · have hx : Known (intrinsic h) O (deriv s) j z (s^1*X h) := by
        rw [pow_one,← neg_eq_iff_eq_neg.mpr c.rate]
        exact ⟨_,_,v.neg⟩
      obtain ⟨n,rfl⟩ : ∃ n, i=n+42 := ⟨i-42,by omega⟩
      rw [grid_x _ _ n (by omega)]
      exact iterate p v 1 hx n
    · obtain ⟨n,rfl⟩ : ∃ n, i=n+52 := ⟨i-52,by omega⟩
      rw [grid_t _ _ n (by omega)]
      exact iterate p v 0 (by rwa [pow_zero,one_mul]) n
  rw [grid_skip g e o]
  exact ⟨_,_,p.zero⟩

end QSR.Integration.Ord.AxisField.Lower.Scale0at
