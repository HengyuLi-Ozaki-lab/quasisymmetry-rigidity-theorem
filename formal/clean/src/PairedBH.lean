import PointBH
import TapeBI
import CompareBF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}
variable {s x y u v c d : K} {p : Form65} {j n : ℕ}

structure Matched (O : ValuationSubring K) (θ s x y : K) : Prop where
  diff : Tiny134 O (θ*s) (x-y)
  ref : Tiny134 O s y

theorem Matched.zero (O : ValuationSubring K) (θ s : K) : Matched O θ s 0 0 :=
  ⟨by rw [sub_self]; exact Tiny134.zero140 _ _,Tiny134.zero140 _ _⟩

theorem Matched.add (a : Matched O θ s x y) (b : Matched O θ s u v) :
    Matched O θ s (x+u) (y+v) :=
  ⟨by rw [add_sub_add_comm]; exact a.diff.add b.diff,a.ref.add b.ref⟩

theorem Matched.sub (a : Matched O θ s x y) (b : Matched O θ s u v) :
    Matched O θ s (x-u) (y-v) :=
  ⟨by rw [sub_sub_sub_comm];exact a.diff.sub b.diff,a.ref.sub b.ref⟩

theorem Matched.mul (a : Matched O θ s x y) (b : Near O θ u v) :
    Matched O θ s (u*x) (v*y) := by
  refine ⟨?_,a.ref.mul b.right⟩
  have t := a.ref.mul b.diff
  unfold Tiny134 at t
  rw [div_mul_eq_mul_div,div_div] at t
  rw [show u*x-v*y=u*(x-y)+(u-v)*y by ring]
  exact (a.diff.mul b.left).add t

theorem Matched.push (a : Matched O θ s (x-u) (y-v)) (b : Matched O θ s x y) :
    Matched O θ s u v := by
  have t := b.sub a
  rwa [sub_sub_cancel,sub_sub_cancel] at t

theorem Matched.pop (a : Matched O θ s (x+u) (y+v)) (b : Matched O θ s u v) :
    Matched O θ s x y := by
  have t := a.sub b
  rwa [add_sub_cancel_right,add_sub_cancel_right] at t

theorem Matched.popLeft (a : Matched O θ s (x+u) (y+v)) (b : Matched O θ s x y) :
    Matched O θ s u v := by
  have t := a.sub b
  rwa [add_sub_cancel_left,add_sub_cancel_left] at t

theorem Matched.unit {z : ResidueField O} (a : Matched O θ s (u*x) (v*y))
    (h : Near O θ u v) (ru : Reduces O u z) (rv : Reduces O v z) (nz : z≠0) :
    Matched O θ s x y := by
  have t := a.ref.cancel rv nz
  have m := t.mul h.diff
  unfold Tiny134 at m
  rw [div_mul_eq_mul_div,div_div] at m
  refine ⟨?_,t⟩
  apply Tiny134.cancel _ ru nz
  rw [show u*(x-y)=(u*x-v*y)-(u-v)*y by ring]
  exact a.diff.sub m

theorem Matched.number {z : ResidueField O} (a : Matched O θ s (u*x) (u*y))
    (ru : Reduces O u z) (nz : z≠0) :
    Matched O θ s x y := a.unit (Near.same (as_member ru)) ru ru nz

structure Coupled (O : ValuationSubring K) (ρ θ : K) (σ τ : ℕ → K) : Prop where
  close : Window O σ τ 1 ρ θ
  image : ∃ ω : ℕ → K, τ=pointAt ω ∧ ω 0^2= -1 ∧ quad.eval ω=0
  slots : ∀ j, Near O θ (σ j) (τ j)

theorem Coupled.bound (a : Coupled O ρ θ σ τ) (p : Form65) : Near O θ (p.eval σ) (p.eval τ) := by
  induction p with
  | lit z => exact Near.same (intCast_mem O.toSubring z)
  | atom i => exact a.slots i
  | mul p q hp hq => exact hp.mul hq
  | add p q hp hq =>
    rw [add_evalHW1j,add_evalHW1j]
    refine ⟨O.toSubring.add_mem hp.left hq.left,O.toSubring.add_mem hp.right hq.right,?_⟩
    rw [add_sub_add_comm,add_div]
    exact O.toSubring.add_mem hp.diff hq.diff

theorem Coupled.zero (a : Coupled O ρ θ σ τ) {E : Form65}
    (e : vanishes p E=true) : p.eval τ=0 := by
  obtain ⟨ω,rfl,i,t⟩ := a.image
  exact vanishesAt e i t

theorem Coupled.frame (a : Coupled O ρ θ σ τ) : Frame O τ dblBB 9 1 ρ := by
  refine ⟨a.close.nr,one_ne_zero,O.one_mem,a.close.sr,a.close.sq',?_⟩
  intro i hi
  rw [one_pow,one_mul,dblBB,Nat.mul_comm,pow_mul,←div_pow]
  exact O.pow_mem (a.close.last.val i hi) _

theorem Coupled.high (a : Coupled O ρ θ σ τ)
    (test : check dblBB 9 0 n p=true) :
    Matched O θ (ρ^n) (p.eval σ) (p.eval τ) := by
  have d := a.close.graded test
  have r := a.frame.sound test
  rw [one_pow,one_mul] at d r
  exact ⟨d,r⟩

theorem Coupled.fromTape (a : Coupled O ρ θ σ τ) {t : CutBB.Tape}
    (test : CutBB.clean n t=true) :
    Matched O θ (ρ^n) (t.exact.eval σ) (t.exact.eval τ) :=
  ⟨a.close.soundTape test,a.close.last.sound test⟩

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
