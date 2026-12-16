import Move0bc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Slow0bc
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

open Scale0at (deriv)
open Taylor0av (Jet sc eul prod labels)
variable {co : ConstantsIn O} {w x t : ResidueField O}
variable {a b d : ℕ→ResidueField O}

structure Table (h : Ready u m) (O : ValuationSubring K) (a b d : ℕ→ResidueField O) : Prop where
  W : Taylor0av.Jet O (deriv (time h)) (W h) a
  X : Taylor0av.Jet O (deriv (time h)) (X h) b
  T : Taylor0av.Jet O (deriv (time h)) (torque h) d

theorem Table.speedJet (g : Table h O a b d) (co : ConstantsIn O) :
    Taylor0av.Jet O (deriv (time h)) (speed h) (rate b) := by
  have c := Taylor0av.constant (D:=deriv (time h)) co (-2)
  simp only [map_neg,map_ofNat] at c
  exact c.mul g.X

theorem Table.run (g : Table h O a b d) (c : Site h O co w x t)
    {v : K} {z : ℕ→ResidueField O} (j : Taylor0av.Jet O (deriv (time h)) v z)
    (mv : v∈intrinsic h) (n : ℕ) : Taylor0av.Jet O (deriv (time h)) (δ^[n] v) (chain b z n) := by
  have m (i : ℕ) : δ^[i] v∈intrinsic h := by
    induction i with
    | zero => exact mv
    | succ i ih => rw [Function.iterate_succ_apply'];exact intrinsic_stable h _ ih
  induction n with
  | zero => exact j
  | succ n ih =>
    rw [Function.iterate_succ_apply',accel c]
    exact (g.speedJet co).mul (ih.euler c.toClock (m n))

theorem Table.shear (g : Table h O a b d) (c : Site h O co w x t) (r : Remaining) :
    riccati (labels m r co) a b d=0 := by
  have ha := Taylor0av.constant (D:=deriv (time h)) co (m.a:ℂ)
  have hl := Taylor0av.constant (D:=deriv (time h)) co (m.lam:ℂ)
  have hab := Taylor0av.constant (D:=deriv (time h)) co ((m.a:ℂ)*(m.b:ℂ))
  rw [map_mul,map_mul] at hab
  have two := Taylor0av.natural (D:=deriv (time h)) co 2
  simp only [Nat.cast_ofNat] at two
  have s := Taylor0av.time c.toClock
  have j := (g.speedJet co).mul (g.W.euler c.toClock (Bound0y.w_mem h))
  rw [← accel c] at j
  have z := ((((j.add (g.W.pow co 2)).add hab).sub
    ((ha.mul (hl.sub (two.mul g.T))).mul s)).add ((ha.pow co 2).mul (s.pow co 2)))
  exact z.null co (Slow0bc.shear h)

theorem Table.grid (g : Table h O a b d) (c : Site h O co w x t)
    (r : Remaining) (i : ℕ) :
    Taylor0av.Jet O (deriv (time h)) (pull (symbolW0q h r) i) (chart (labels m r co) a b d i) := by
  delta chart
  split_ifs with hz hl hw hx ht
  · subst i;exact Taylor0av.time c.toClock
  · rw [constEntry r i hl.1 hl.2];exact Taylor0av.constant co _
  · subst i;exact g.W
  · rw [entryX r i hx.1 hx.2]
    exact g.run c g.X (Bound0y.x_mem h) _
  · rw [entryT r i ht.1 ht.2]
    exact g.run c g.T (torsion_mem h) _
  · rw [entryZero i hz hl (by omega)]
    exact Taylor0av.zero co

end QSR.Integration.Ord.AxisField.Lower.Slow0bc
