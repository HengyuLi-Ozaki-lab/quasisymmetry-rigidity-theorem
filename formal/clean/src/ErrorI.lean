import PolyI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ScaleI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

variable {x y d z r dy dz dd : K}

theorem qerr (co : ConstantsIn O) (ne : η≠0)
    (mx : x∈O) (my : y∈O) (mz : z∈O)
    (rx : x/r∈O) (ry : y/r∈O) (rd : d/r∈O) (nr : r≠0)
    (he : eqQ2g (x-2) z (d+4*z) y dy / η∈O) :
    Span O η (r^2) (dy-slow z x y) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have small : Span O η (r^2) (eqQ2g (x-2) z (d+4*z) y dy - 4*(dy-slow z x y)) := by
    rw [splitQ]
    refine Span.minus (Span.plus (Span.plus ((Span.pair rx rx nr).mul ?_)
      ((Span.pair rx ry nr).mul ?_)) ((Span.pair rd rx nr).mul ?_)) (Span.pair rd ry nr)
    all_goals repeat' first | assumption | exact O.one_mem | exact O.zero_mem |
      (exact ofNat_mem O.toSubring _) | apply O.toSubring.mul_mem | apply O.toSubring.add_mem |
      apply O.toSubring.sub_mem | apply O.toSubring.neg_mem | apply O.toSubring.pow_mem
  have g := (Span.left he ne).minus small
  rw [sub_sub_cancel] at g
  exact g.kill four (by norm_num)

theorem berr (ne : η≠0) (mx : x∈O) (my : y∈O) (mz : z∈O)
    (rx : x/r∈O) (ry : y/r∈O) (rd : d/r∈O) (nr : r≠0)
    (he : eqB2g (x-2) z (d+4*z) y / η∈O) :
    Span O η (r^2) (lin z x y d) := by
  have small : Span O η (r^2) (err z x y d) := by
    rw [splitB]
    refine Span.plus (Span.plus (Span.plus (Span.plus
      ((Span.pair rx rx nr).mul ?_) ((Span.pair rx ry nr).mul ?_))
      ((Span.pair ry ry nr).mul ?_)) ((Span.pair rd rx nr).mul ?_))
      ((Span.pair rd ry nr).mul ?_)
    all_goals repeat' first | assumption | exact O.one_mem | exact O.zero_mem |
      (exact ofNat_mem O.toSubring _) | apply O.toSubring.mul_mem | apply O.toSubring.add_mem |
      apply O.toSubring.sub_mem | apply O.toSubring.neg_mem | apply O.toSubring.pow_mem
  unfold err at small
  have g := (Span.left he ne).minus small
  rwa [sub_sub_cancel] at g

theorem merr (co : ConstantsIn O) (ne : η≠0) (mx : x∈O)
    (rx : x/r∈O) (rd : d/r∈O) (nr : r≠0)
    (he : eqM2g (x-2) z (d+4*z) dz/η ∈ O)
    (de : dd=(2-z)*(d+4*z)-4*dz) :
    Span O η (r^2) (dd-(4-z)*d) ∧
    ∀ v : K, v∈O → v/r∈O → Span O η (r^2) ((dz-(2-z)*z)*v) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have b : Span O η (r^2) (4*(dz-(2-z)*z)-d*(x-2)) := by
    rw [←splitM]
    exact Span.left he ne
  constructor
  · convert (b.plus (Span.pair rd rx nr)).mul (O.toSubring.neg_mem O.one_mem) using 1
    rw [de]
    ring
  intro v mv rv
  have a := (b.mul mv).plus ((Span.pair rd rv nr).mul
    (O.toSubring.sub_mem mx (show (2:K)∈O from ofNat_mem O.toSubring 2)))
  apply Span.kill (x:=4) _ four (by norm_num)
  convert a using 1
  ring

end QSR.Integration.Ord.AxisField.Lower.ScaleI
