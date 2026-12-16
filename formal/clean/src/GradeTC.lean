import FinalTA
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTC
open FaceZ





structure Zone (O : ValuationSubring K) (η z : K) (c : ResidueField O) : Prop where
  ne : η≠0
  nz : z≠0
  se : Reduces O η 0
  rz : Reduces O z c

def Gr (O : ValuationSubring K) (η z : K) (a b : ℤ) (x : K) (d : ResidueField O) : Prop :=
  Reduces O (η^a*z^b*x) d

namespace Gr
variable {η z x y : K} {a b i j : ℤ} {c v w : ResidueField O}

theorem val (p : Gr O η z a b x v) : Reduces O (η^a*z^b*x) v := p

theorem base (u : Reduces O x v) : Gr O η z 0 0 x v := by
  unfold Gr
  rw [zpow_zero,zpow_zero,one_mul,one_mul]
  exact u

theorem lit (O : ValuationSubring K) (η z : K) (n : ℕ) :
    Gr O η z 0 0 (n:K) n := base (EqualAD.numV O n)

theorem add (p : Gr O η z a b x v) (q : Gr O η z a b y w) :
    Gr O η z a b (x+y) (v+w) := by
  unfold Gr
  rw [mul_add]
  exact p.val.add q.val

theorem sub (p : Gr O η z a b x v) (q : Gr O η z a b y w) :
    Gr O η z a b (x-y) (v-w) := by
  unfold Gr
  rw [mul_sub]
  exact p.val.sub q.val

theorem neg (p : Gr O η z a b x v) : Gr O η z a b (-x) (-v) := by
  unfold Gr
  rw [mul_neg]
  exact p.val.neg

theorem mul (p : Gr O η z a b x v) (s : Zone O η z c) (q : Gr O η z i j y w) :
    Gr O η z (a+i) (b+j) (x*y) (v*w) := by
  unfold Gr
  rw [zpow_add₀ s.ne,zpow_add₀ s.nz]
  convert p.val.mul q.val using 1
  ring

theorem pow (p : Gr O η z a b x v) (n : ℕ) :
    Gr O η z (a*n) (b*n) (x^n) (v^n) := by
  unfold Gr
  rw [zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
  convert p.val.pow n using 1
  simp only [mul_pow]

theorem keep (p : Gr O η z a b x v) (s : Zone O η z c) (n : ℕ) :
    Gr O η z a (b+n) x (v*c^n) := by
  unfold Gr
  rw [zpow_add₀ s.nz,zpow_natCast]
  convert p.val.mul (s.rz.pow n) using 1
  ring

theorem drop (p : Gr O η z a b x v) (s : Zone O η z c) (m n : ℕ) :
    Gr O η z (a+((m:ℤ)+1)) (b+n) x 0 := by
  unfold Gr
  have t := (p.val.mul (s.rz.pow n)).mul ((s.se.pow m).mul s.se)
  rw [mul_zero,mul_zero] at t
  rw [zpow_add₀ s.ne,zpow_add₀ s.ne,zpow_add₀ s.nz,zpow_one,zpow_natCast,zpow_natCast]
  convert t using 1
  ring
end Gr

end CommonTC
end QSR.Integration.Ord.AxisField.Lower
