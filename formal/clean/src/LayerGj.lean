import TestJGi
import FaultGj
import EvalGj

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3700000000
set_option maxRecDepth 260000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open FastGg.Taylor TenJet
variable {s : K} {p : Params}


noncomputable def bump (i : ℕ) : Term55 := .atom (i+3)

theorem rewrite_row (a b : Expr68)
    (ok : zeroCheck (runCode (.sub (a.term bump) (b.term bump)))=true)
    (τ : ℕ → K) : a.read τ=b.read τ := by
  let σ : ℕ → K := fun i=>if i<3 then 1 else τ (i-3)
  have nz : basis σ≠0 := mul_ne_zero one_ne_zero one_ne_zero
  have eq := zero_spec (FastGg.value_spec σ nz (.sub (a.term bump) (b.term bump))) nz ok
  change FastGg.value σ (a.term bump)-FastGg.value σ (b.term bump)=0 at eq
  have f (i : ℕ) : FastGg.value σ (bump i)=τ i := by
    change σ (i+3)=_
    simp [σ]
  rw [FastGg.value_term,FastGg.value_term,funext f] at eq
  exact sub_eq_zero.mp eq

theorem lift5 {n : ℕ} (hn : n≤5) (f : Frame O s (point p s)) {x : K}
    (q : Small O s (5-n) x) : Small O s 5 (s^n*x) := by
  change Reduces O (s^n*x/s^5) 0
  rw [show s^5=s^n*s^(5-n) from by rw [←pow_add,Nat.add_sub_of_le hn],
    mul_div_mul_left _ _ (pow_ne_zero n f.nw)]
  exact q

noncomputable def layer (x0 x1 x2 x3 x4 x5 : Expr68) : Expr68 :=
  .add (.add x0 (.mul (.atom 0) x1))
    (.add (.add (.mul (.pow (.atom 0) 2) x2) (.mul (.pow (.atom 0) 3) x3))
      (.add (.mul (.pow (.atom 0) 4) x4) (.mul (.pow (.atom 0) 5) x5)))

theorem layer_read (x0 x1 x2 x3 x4 x5 : Expr68) (τ : ℕ → K) :
    (layer x0 x1 x2 x3 x4 x5).read τ =
      (x0.read τ+τ 0*x1.read τ)+((τ 0^2*x2.read τ+τ 0^3*x3.read τ)+
        (τ 0^4*x4.read τ+τ 0^5*x5.read τ)) := rfl

end QSR.Integration.Ord.AxisField.Lower.FastGj
