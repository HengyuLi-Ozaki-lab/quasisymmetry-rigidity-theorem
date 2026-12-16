import Couple58
import TopP558
import TopH558
import CheckP558
import CheckH558
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} (p : FirstCenter h O)
  (c : FastChart O (fastU h) (fastV h))
open Lower.Left
include p in
theorem step5 (rows : FieldRows h r)
    {v t i a b : ResidueField O} (g : FourData h r c v t i a b)
     :
    ∃ Z L : ResidueField O, Reduces O (seed58 h c 5 (k h)) Z ∧
      Reduces O (seed58 h c 5 (j h)) L ∧
      8*Z+normP5 1 1 0 i a v t b (residue O c.e)=0 ∧
      2*L+normH5 1 1 0 i a v t b (residue O c.e)=0 := by
  have d2 := g.k2
  have u2 := g.j2
  simp only [seed58,show 2-1=1 from rfl,pow_one] at d2 u2
  refine solve_rates h r p c 5 (by decide) (by decide)
    g.size
    (.mul (.pow (.atom 0) 7) (.mul (.atom 2) (.der (.der L376))))
    (.mul (.pow (.atom 0) 7) (.der (hStar56 L376 L1227)))
    formP5 formH5 ?_ ?_ support_P5 support_H5 ?_ ?_
  · change (k h)^7 * (realInclusion m.a * δ^[2] (read55 h r L376)) = 0
    rw [rowP_zero h r rows]
    simp [Function.iterate_succ_apply]
  · change (k h)^7 * δ^[1] (read55 h r (hStar56 L376 L1227)) = 0
    rw [hstar_read h r rows]
    simp [Function.iterate_succ_apply]
  · rw [read_P5,show 5+1=6 from rfl,show 5-1=4 from rfl,scale_P5]
    exact transfer_P5 p.curv g.dk d2 g.k3 g.k4 u2 g.j3 g.j4 (Reduces.self c.e)
  · rw [read_H5,show 5+1=6 from rfl,show 5-1=4 from rfl,scale_H5]
    exact transfer_H5 p.curv g.dk d2 g.k3 g.k4 u2 g.j3 g.j4 (Reduces.self c.e)

end QSR.Integration.Ord.AxisField.Fast
