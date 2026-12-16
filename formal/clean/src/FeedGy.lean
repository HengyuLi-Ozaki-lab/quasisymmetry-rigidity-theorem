import ModelGy
import SlotsGy
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ReadingTi.Reader
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 180000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s α : K} {D : Derivation ℂ K K} {q ν b g : ℂ}
variable {p : Reader h O s α D q ν b g}
variable {x y : K} {x₀ x₁ xq xν y₀ y₁ yq yν : ℂ}
open PackT

structure Scheme where
  flag : Bool
  lo : Term55
  hi : Term55
  pars : ℕ → Term55
  shear : Cell
  speed : Cell
  twist : Cell

namespace Scheme
noncomputable def rates (d : Scheme) : ℕ → Cell :=
  @Nat.rec (fun _ => Cell) d.speed
    (fun _ y => d.speed.neg.mul (y.euler d.lo d.hi) d.flag)
noncomputable def twists (d : Scheme) : ℕ → Cell :=
  @Nat.rec (fun _ => Cell) d.twist
    (fun _ y => d.speed.mul (y.add (y.euler d.lo d.hi).neg) d.flag)
noncomputable def supply (d : Scheme) (i : ℕ) : Cell :=
  if i=0 then Cell.terms (.lit 0) (.lit 1) (.lit 0) (.lit 0)
  else if i≤14 then Cell.terms (d.pars i) (.lit 0) (.lit 0) (.lit 0)
  else if i=15 then d.shear else if i≤19 then d.rates (i-16)
  else if i≤22 then d.twists (i-20) else d.twists 3
noncomputable def inspect (d : Scheme) (row : Expr68) : PackT.Data :=
  (Cell.expand d.supply d.flag row).high
end Scheme

structure Chart (p : Reader h O s α D q ν b g) (r : Remaining) (σ : ℕ → ℂ)
    (d : Scheme) : Prop where
  physical : p.Physical
  mode : p.Mode σ d.flag d.lo d.hi
  args : ∀ i : ℕ, 1≤ i → i≤14 → c (FastGe.eval σ (d.pars i))=readW0q h r (coord i)
  shear : p.Valid σ (W h) d.shear
  speed : p.Valid σ (X h) d.speed
  twist : p.Valid σ (torque h/k h) d.twist

namespace Chart
variable {σ : ℕ → ℂ} {r : Remaining} {d : Scheme}

theorem rates (f : p.Chart r σ d) (i : ℕ) : p.Valid σ (δ^[i] (X h)) (d.rates i) := by
  induction i with
  | zero => exact f.speed
  | succ n ih =>
    have m : δ^[n] (X h)∈intrinsic h := by
      obtain ⟨_,_,_,_,j,_⟩ := ih
      exact j.mem
    rw [Function.iterate_succ_apply',f.physical.flow _ m]
    exact f.speed.neg.mul (ih.euler f.mode) f.mode

theorem twists (f : p.Chart r σ d) (i : ℕ) : p.Valid σ (Tj h i) (d.twists i) := by
  induction i with
  | zero => exact f.twist
  | succ n ih =>
    have m : Tj h n∈intrinsic h := by
      obtain ⟨_,_,_,_,j,_⟩ := ih
      exact j.mem
    have id : Tj h (n+1)= X h*(Tj h n+ -(s*D (Tj h n))) := by
      rw [Tstep,f.physical.flow _ m]
      ring
    rw [id]
    exact f.speed.mul (ih.add (ih.euler f.mode).neg) f.mode

theorem feed (f : p.Chart r σ d) (i : ℕ) :
    p.Valid σ (readW0q h r (coord i)) (d.supply i) := by
  by_cases zero : i=0
  · subst i
    change p.Valid σ ((k h)⁻¹) (Cell.terms (.lit 0) (.lit 1) (.lit 0) (.lit 0))
    apply f.mode.terms
    change p.Jet _ ((0:ℕ):ℂ) ((1:ℕ):ℂ) ((0:ℕ):ℂ) ((0:ℕ):ℂ)
    rw [Nat.cast_zero,Nat.cast_one,←f.physical.time]
    exact p.param
  by_cases le : i≤14
  · rw [←f.args i (by omega) le,Scheme.supply,if_neg zero,if_pos le]
    apply f.mode.terms
    change p.Jet _ _ ((0:ℕ):ℂ) ((0:ℕ):ℂ) ((0:ℕ):ℂ)
    rw [Nat.cast_zero]
    exact p.constant _
  by_cases lt : i≤22
  · have ge : 15≤ i := by omega
    interval_cases i
    · exact f.shear
    · exact f.rates 0
    · exact f.rates 1
    · exact f.rates 2
    · exact f.rates 3
    · exact f.twists 0
    · exact f.twists 1
    · exact f.twists 2
  unfold coord Scheme.supply
  split_ifs <;> first | omega | exact f.twists 3

theorem zero (f : p.Chart r σ d) (row : Expr68) (n : ℕ) {v : PackT.Data}
    (test : trial row (n+1) v=true) (val : Correct (symbolW0q h r) 0 v) :
    Correct σ 0 (d.inspect row) :=
  (f.mode.evaluate r d.supply f.feed row).high (f.physical.zero r row n test val)

end Chart
end QSR.Integration.Ord.AxisField.Lower.ReadingTi.Reader
