import Real57
import Pair56
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

theorem g_limit {F : Type} [Field F] [CharZero F] {z v t x y i3 i4 j4 : F}
    (h0 : 8*i3+2*1*v^2+40*1*z^2=0)
    (h1 : -72*i3*z + 8*i4 + 6*t*v + 20*1*v^2*z - 160*1*z^3 = 0)
    (h2 : -2*i3*v + 2*j4 + 14*t*z + 12*1*v*z^2 = 0)
    (h6 : rowG57 z 1 v t x y i3 i4 j4 = 0) :
    t^2+11*t*v*z+27*v^2*z^2-100*z^4 = 0 := by
  have e0 : i3 = -v^2/4 - 5*z^2 := by linear_combination h0 / 8
  rw [e0] at h1 h2 h6
  have e1 : i4 = -3*t*v/4 - 19*v^2*z/4 - 25*z^3 := by linear_combination h1 / 8
  have e2 : j4 = -7*t*z - v^3/4 - 11*v*z^2 := by linear_combination h2 / 2
  unfold rowG57 at h6
  rw [e1,e2] at h6
  linear_combination h6 / 6

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable (f : Fiber δ (k h) (j h))
variable {O : ValuationSubring K} (place : FastCenter h f O)
    (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h))

theorem finite_center_data (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (p : FastCenter h f O) :
    d.w = 1 ∧
    (residue O d.T)^2 + 11*residue O d.T*residue O c.V*residue O c.e +
    27*(residue O c.V)^2*(residue O c.e)^2 - 100*(residue O c.e)^4 = 0 ∧
    ∃ I A B' : ResidueField O,
      Reduces O (scaledJet h c.e 1 3 (k h)) I ∧
      Reduces O (scaledJet h c.e 1 4 (k h)) A ∧
      Reduces O (scaledJet h c.e 1 4 (j h)) B' := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  obtain ⟨i3,hi,first⟩ := fast_first h r c d f rows mf p
  obtain ⟨i4,j4,a,b,h1,h2⟩ := measured_pair h r f rows mf p c d hi
  have g := measured_g h r f p c d rows mf hi a b
  rcases d.chart with e|⟨inf,top⟩
  · rw [e,map_one] at first h1 h2 g
    rw [e] at hi a b
    exact ⟨e,g_limit first h1 h2 g,i3,i4,j4,hi,a,b⟩
  · exact False.elim (finite_row first g inf (by rw [top,map_one]))

theorem measured_t (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (p : FastCenter h f O) :
    (d.T:K) = (c.e:K)^2 * fastT h := by
  rw [d.scaled,(finite_center_data h r f c d rows mf p).1]
  change (1:K)*_ = _
  rw [one_mul]

theorem fast_monic (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (p : FastCenter h f O) : FastMonic c (fastT h) := by
  obtain ⟨w⟩ := jerk_chart O ((c.e:K)^2*fastT h)
  have ht := measured_t h r f c w rows mf p
  have rel := (finite_center_data h r f c w rows mf p).2.1
  let x : O := 11*c.V*c.e
  let y : O := -(w.T^2)-x*w.T
  refine ⟨x,y,?_,?_,?_⟩
  · rw [← ht]
    change (w.T:K)^2 + (x:K)*(w.T:K) + (-((w.T:K)^2)-(x:K)*(w.T:K)) = 0
    ring
  · simp only [x,map_mul,map_ofNat]
  · simp only [y,x,map_sub,map_neg,map_pow,map_mul,map_ofNat]
    linear_combination -rel

end QSR.Integration.Ord.AxisField.Fast
