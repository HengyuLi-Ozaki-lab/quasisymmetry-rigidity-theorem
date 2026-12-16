import Curl35
import Magnetic35

/-! The longitudinal part of the quadratic position is in the first
layer. Only the normal plane contributes to the leading curl. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third.LowerWeight
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2000000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def thin (a b : Vec K) := δ a.2.1*b.2.1 + δ a.2.2*b.2.2

theorem error_pair (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) :
    f.W 2 (dot (DField h r 2 i) (P h r () 2 j) - thin (P h r () 2 i) (P h r () 2 j)) := by
  have a := quadratic h r f
  have e : ∀ n ≤ 2, (P h r () 2 n).1 ∈ L h 1 := by
    intro n hn
    change atY (q h r).t n () ∈ _
    rw [atY,dif_pos (show n < 2+1 by omega)]
    exact a.t _
  have b := (magnetic_two h r f rows mf i hi).inner (two h r f a j)
  have w := b.add (((f.first_weight _ (e i hi)).right (e j hj)).up (show 1 ≤ 2 by decide))
  convert w using 1
  simp only [DField,dot,diff,thin,Prod.fst_sub,Prod.snd_sub]
  ring

theorem error_alt (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (i : ℕ) (hi : i ≤ 2) :
    f.W 2 (alt h r i -
      (thin (P h r () 2 i) (P h r () 2 2)-thin (P h r () 2 2) (P h r () 2 i))) := by
  rw [alt,sub_sub_sub_comm]
  exact (error_pair h r f rows mf i 2 hi le_rfl).sub (error_pair h r f rows mf 2 i le_rfl hi)

end QSR.Integration.Ord.AxisField.Third.LowerWeight
