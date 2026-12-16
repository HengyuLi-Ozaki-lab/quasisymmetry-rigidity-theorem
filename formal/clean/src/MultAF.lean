import WitnessCubicI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAF
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η N : K} {co : ConstantsIn O}

variable {x y r s : K} {v t p c q w A : ResidueField O}

structure Lin (O : ValuationSubring K) (N x r : K) (v p : ResidueField O) : Prop where
  actual : Reduces O x v
  refv : Reduces O r v
  step : Reduces O (N*(x-r)) p

theorem fixed (N : K) (a : Reduces O x v) : Lin O N x x v 0 :=
  ⟨a,a,by rw [sub_self,mul_zero];exact Reduces.zero O⟩

theorem num (O : ValuationSubring K) (N : K) (n : ℕ) : Lin O N (n:K) (n:K) (n:ResidueField O) 0 :=
  fixed N ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩

theorem Lin.add (a : Lin O N x r v p) (b : Lin O N y s t q) :
    Lin O N (x+y) (r+s) (v+t) (p+q) := by
  refine ⟨a.actual.add b.actual,a.refv.add b.refv,?_⟩
  convert a.step.add b.step using 1
  ring

theorem Lin.neg (a : Lin O N x r v p) : Lin O N (-x) (-r) (-v) (-p) := by
  refine ⟨a.actual.neg,a.refv.neg,?_⟩
  convert a.step.neg using 1
  ring

theorem Lin.mul (a : Lin O N x r v p) (b : Lin O N y s t q) :
    Lin O N (x*y) (r*s) (v*t) (v*q+t*p) := by
  refine ⟨a.actual.mul b.actual,a.refv.mul b.refv,?_⟩
  convert (a.actual.mul b.step).add (b.refv.mul a.step) using 1
  ring

theorem Lin.pow (a : Lin O N x r v p) (n : ℕ) :
    Lin O N (x^n) (r^n) (v^n) (n*v^(n-1)*p) := by
  induction n with
  | zero => simpa using fixed N (Reduces.one O)
  | succ n ih =>
    simp only [pow_succ]
    convert ih.mul a using 1
    cases n <;> simp only [Nat.succ_sub_one,pow_succ,pow_zero,Nat.cast_succ,Nat.cast_zero] <;> ring

theorem Lin.kill (a : Lin O N x r v p) (d : Reduces O (N*η) A)
    (e : Reduces O η 0) (ne : η≠0) (z : r=0) (tiny : Tiny134 O (η^2) x) : p=0 := by
  have u := ((d.mul e).mul tiny)
  rw [mul_zero,mul_assoc N,←sq,mul_assoc N,mul_div_cancel₀ _ (pow_ne_zero 2 ne)] at u
  have s := a.step
  rw [z,sub_zero] at s
  exact s.unique u

end QSR.Integration.Ord.AxisField.Lower.CrossAF
