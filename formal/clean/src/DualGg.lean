import DeltaGg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGg
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 870000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

namespace Taylor
open FastGe
variable {s x y x' y' : K} {p : Probe h O} {σ : ℕ → ℂ} {a b : FastGe.Dual}

def View (p : Probe h O) (s : K) (σ : ℕ → ℂ) (x x' : K) (d : FastGe.Dual) : Prop :=
  ∃ a v, Tilt p s x x' a v ∧ Correct σ a d.val ∧ Correct σ v d.rate

namespace View

theorem terms (nz : basis σ≠0) (t u : Term55)
    (g : Tilt p s x x' (FastGe.eval σ t) (FastGe.eval σ u)) :
    View p s σ x x' (.ofTerms t u) := ⟨_,_,g,eval_spec σ nz t,eval_spec σ nz u⟩

theorem natural (p : Probe h O) (s : K) (σ : ℕ → ℂ) (n : ℕ) :
    View p s σ n n (.lit n) := by
  have z : Near O s n (n:ℂ) := by simpa only [c,map_natCast] using Near.fixed O s n
  exact ⟨n,0,Tilt.exactBase p z,Correct.lit σ n,by simpa only [Nat.cast_zero] using Correct.lit σ 0⟩

theorem neg (u : View p s σ x x' a) : View p s σ (-x) (-x') a.neg := by
  obtain ⟨_,_,j,e,v⟩ := u
  exact ⟨_,_,j.neg,e.neg,v.neg⟩

theorem add (u : View p s σ x x' a) (v : View p s σ y y' b) :
    View p s σ (x+y) (x'+y') (a.add b) := by
  obtain ⟨_,_,j,e,w⟩ := u
  obtain ⟨_,_,k,f,t⟩ := v
  exact ⟨_,_,j.add k,e.plus f,w.plus t⟩

theorem mul (u : View p s σ x x' a) (v : View p s σ y y' b) (ms : s∈O) :
    View p s σ (x*y) (x'*y') (a.mul b) := by
  obtain ⟨_,_,j,e,w⟩ := u
  obtain ⟨_,_,k,f,t⟩ := v
  exact ⟨_,_,j.mul k ms,e.mul f,(w.mul f).plus (e.mul t)⟩

theorem pow (u : View p s σ x x' a) (ms : s∈O) (n : ℕ) :
    View p s σ (x^n) (x'^n) (a.power n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    exact (show View p s σ 1 1 (.lit 1) by simpa only [Nat.cast_one] using natural p s σ 1)
  | succ j ih => rw [pow_succ',pow_succ']; exact u.mul ih ms

theorem evaluate (input : ℕ → FastGe.Dual) {τ τ' : ℕ → K} (ms : s∈O)
    (ok : ∀ j, View p s σ (τ j) (τ' j) (input j)) (q : Expr68) :
    View p s σ (q.read τ) (q.read τ') (FastGe.Dual.expand input q) := by
  induction q with
  | atom i => exact ok i
  | lit n => exact natural p s σ n
  | neg _ ih => exact ih.neg
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b ms
  | pow _ n a => exact a.pow ms n

theorem atRate (u : View p s σ x x' a) (nz : basis σ≠0)
    (t : Term55) (z : zeroCheck ((runCode t).plus a.rate.neg)=true) :
    Drift p s (x-x') (FastGe.eval σ t) := by
  obtain ⟨_,v,j,_,e⟩ := u
  have y := zero_spec ((eval_spec σ nz t).plus e.neg) nz z
  rw [←sub_eq_add_neg,sub_eq_zero] at y
  rw [y]
  exact j.drift
end View
end Taylor
end QSR.Integration.Ord.AxisField.Lower.FastGg
