import Assembly90
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {R : ValuationSubring F} {s x x₀ y y₀ : F}
variable {u v d e : ResidueField R}

structure Variation91 (R : ValuationSubring F) (s x x₀ : F) (u d : ResidueField R) : Prop where
  actual : Reduces R x u
  centre : Reduces R x₀ u
  slope : Reduces R ((x-x₀)/s) d

namespace Variation91

theorem fixed (s : F) (h : Reduces R x u) : Variation91 R s x x u 0 :=
  ⟨h,h,by rw [sub_self,zero_div];exact Reduces.zero R⟩

theorem num (R : ValuationSubring F) (s : F) (n : ℕ) : Variation91 R s (n:F) (n:F) n 0 :=
  fixed s ⟨(n:R),map_natCast R.subtype _,map_natCast _ _⟩

theorem neg (a : Variation91 R s x x₀ u d) : Variation91 R s (-x) (-x₀) (-u) (-d) := by
  refine ⟨a.actual.neg,a.centre.neg,?_⟩
  rw [show -x - -x₀ = -(x-x₀) by ring,neg_div]
  exact a.slope.neg

theorem add (a : Variation91 R s x x₀ u d) (b : Variation91 R s y y₀ v e) :
    Variation91 R s (x+y) (x₀+y₀) (u+v) (d+e) := by
  refine ⟨a.actual.add b.actual,a.centre.add b.centre,?_⟩
  rw [show x+y-(x₀+y₀)=(x-x₀)+(y-y₀) by ring,add_div]
  exact a.slope.add b.slope

theorem mul (a : Variation91 R s x x₀ u d) (b : Variation91 R s y y₀ v e) :
    Variation91 R s (x*y) (x₀*y₀) (u*v) (d*v+u*e) := by
  refine ⟨a.actual.mul b.actual,a.centre.mul b.centre,?_⟩
  rw [show x*y-x₀*y₀=(x-x₀)*y+x₀*(y-y₀) by ring,add_div,mul_div_right_comm,mul_div_assoc]
  exact (a.slope.mul b.actual).add (a.centre.mul b.slope)

theorem pow (a : Variation91 R s x x₀ u d) (n : ℕ) :
    Variation91 R s (x^n) (x₀^n) (u^n) ((n:ResidueField R)*u^(n-1)*d) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact fixed s (Reduces.one R)
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ]
    have e := ih.mul a
    rw [show (↑n*u^(n-1)*d)*u+u^n*d=↑(n+1:ℕ)*u^(n+1-1)*d by
      cases n with
      | zero => simp
      | succ k => simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ];ring] at e
    exact e

theorem vanish (a : Variation91 R s x x₀ u d) {ε z : F} {e : ResidueField R} 
    (centre : x₀ = 0) (shift : x = ε*z) (low : Reduces R z 0)
    (rate : Reduces R (ε/s) e) : d=0 := by
  have q := a.slope
  rw [centre,sub_zero,shift,mul_div_right_comm] at q
  have h := q.unique (rate.mul low)
  rwa [mul_zero] at h

end Variation91

end QSR.Integration.Ord.AxisField.Lower
