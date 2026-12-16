import State0ax
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Series0ax
open PackT Taylor0av First0aw Labels0au
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]

variable [CharZero E] {σ : ℕ→E} {d : Vec} {r t : Term55}

structure Fact (σ : ℕ→E) : Prop where
  nz : basis σ≠0
  ok : Valid σ PackT.Data.atom

theorem fact {l v w t : ℕ→E} {ξ : E} (h : Initial l v w t ξ) : Fact (center l v w t ξ) :=
  ⟨basis_ne h, readAll h (base _)⟩

noncomputable def compare (x : PackT.Data) (r : Term55) : Bool :=
  zeroCheck (x.plus (run PackT.Data.atom r).neg)

theorem snapshot {x : PackT.Data} (f : Fact σ) (c : PackT.Correct σ 0 x)
    (ck : compare x r=true) : ev σ r=0 := by
  have v := c.plus (run_correct (τ:=σ) f.nz (base σ) r).neg
  have z := zero_spec v f.nz ck
  rw [zero_add,neg_eq_zero] at z
  exact z

noncomputable def update (d : Vec) (i : ℕ) (t : Term55) : Vec :=
  fun n => if n=i then run d t else d n

theorem fresh {i : ℕ} (f : Fact σ) (h : Under σ d) (e : σ i=ev σ t) :
    Under σ (update d i t) := by
  intro n
  rw [update]
  split
  · next z =>
    subst n
    rw [e]
    exact run_correct (τ:=σ) f.nz h t
  · exact h n

noncomputable def lift (d : Vec) (r t : Term55) : Bool :=
  zeroCheck ((run d r).plus (run PackT.Data.atom t).neg)

theorem bridge (f : Fact σ) (h : Under σ d) (e : ev σ r=0)
    (test : lift d r t=true) : ev σ t=0 := by
  have u := run_correct (τ:=σ) f.nz h r
  rw [e] at u
  exact snapshot f u test

noncomputable def weight (n a w : ℕ) : Term55 :=
  .mul (.mul (.lit n) (.pow (.atom 2) a)) (.pow (.atom 0) w)

noncomputable def pair (n a w i : ℕ) (neg : Bool) (t : Term55) : Term55 :=
  let z := Term55.mul (weight n a w) (.sub (.atom i) t)
  if neg then .neg z else z

theorem pivot {n a w i : ℕ} {neg : Bool} (f : Fact σ) (h : Under σ d) (e : ev σ r=0)
    (test : lift d r (pair n a w i neg t)=true) (nn : n≠0) :
    σ i=ev σ t := by
  have eq := bridge f h e test
  have nw := left_ne_zero_of_mul f.nz
  have na := right_ne_zero_of_mul f.nz
  have w0 : ev σ (weight n a w) ≠ 0 := by
    change (if n=0 then (0:E) else if n=1 then 1 else (n:E))*σ 2^a*σ 0^w ≠ 0
    rw [if_neg nn]
    refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ na)) (pow_ne_zero _ nw)
    split
    · exact one_ne_zero
    · exact Nat.cast_ne_zero.mpr nn
  have e0 : ev σ (weight n a w) * (σ i-ev σ t)=0 := by
    unfold pair at eq
    dsimp only at eq
    split at eq
    · exact neg_eq_zero.mp eq
    · exact eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp e0).resolve_left w0)

end QSR.Integration.Ord.AxisField.Lower.Series0ax
