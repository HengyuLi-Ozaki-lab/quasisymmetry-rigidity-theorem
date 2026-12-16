import InterfaceAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}


structure Wave (O : ValuationSubring K) (r x x₀ : K) (a b : ResidueField O) : Prop where
  base : Reduces O x₀ a
  term : Reduces O x a
  slope : Reduces O ((x-x₀)/r) b

variable {x₀ y₀ : K} {u₀ u₁ v₀ v₁ : ResidueField O}

theorem Wave.make (rr : Reduces O r 0) (nr : r ≠ 0)
    (h0 : Reduces O x₀ u₀) (h1 : Reduces O ((x-x₀)/r) u₁) : Wave O r x x₀ u₀ u₁ := by
  have a := (h1.mul rr).add h0
  rw [div_mul_cancel₀ _ nr,sub_add_cancel,mul_zero,zero_add] at a
  exact ⟨h0,a,h1⟩

theorem Wave.zero (r : K) (h : Reduces O x u₀) : Wave O r x x u₀ 0 :=
  ⟨h,h,by rw [sub_self,zero_div];exact Reduces.zero O⟩

theorem Wave.nat (O : ValuationSubring K) (r : K) (j : ℕ) : Wave O r (j:K) j j 0 :=
  Wave.zero r (num O j)

theorem Wave.add (a : Wave O r x x₀ u₀ u₁) (b : Wave O r y y₀ v₀ v₁) :
    Wave O r (x+y) (x₀+y₀) (u₀+v₀) (u₁+v₁) := by
  refine ⟨a.base.add b.base,a.term.add b.term,?_⟩
  convert a.slope.add b.slope using 1
  ring

theorem Wave.neg (a : Wave O r x x₀ u₀ u₁) : Wave O r (-x) (-x₀) (-u₀) (-u₁) := by
  refine ⟨a.base.neg,a.term.neg,?_⟩
  convert a.slope.neg using 1
  ring

theorem Wave.sub (a : Wave O r x x₀ u₀ u₁) (b : Wave O r y y₀ v₀ v₁) :
    Wave O r (x-y) (x₀-y₀) (u₀-v₀) (u₁-v₁) := by
  refine ⟨a.base.sub b.base,a.term.sub b.term,?_⟩
  convert a.slope.sub b.slope using 1
  ring

theorem Wave.mul (a : Wave O r x x₀ u₀ u₁) (b : Wave O r y y₀ v₀ v₁) :
    Wave O r (x*y) (x₀*y₀) (u₀*v₀) (u₁*v₀+u₀*v₁) := by
  refine ⟨a.base.mul b.base,a.term.mul b.term,?_⟩
  convert (a.slope.mul b.base).add (a.term.mul b.slope) using 1
  ring

theorem Wave.pow (a : Wave O r x x₀ u₀ u₁) (j : ℕ) :
    Wave O r (x^j) (x₀^j) (u₀^j) (j*u₀^(j-1)*u₁) := by
  induction j with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact Wave.zero r (Reduces.one O)
  | succ k ih =>
    rw [pow_succ,pow_succ,pow_succ,Nat.succ_sub_one]
    convert ih.mul a using 1
    cases k with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one,pow_succ,Nat.cast_succ]; ring

theorem Wave.solve (a : Wave O r x x₀ u₀ u₁) (h : Reduces O ((x+y)/r) 0) :
    Reduces O ((y- -x₀)/r) (-u₁) := by
  convert h.sub a.slope using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower.MixedAK
