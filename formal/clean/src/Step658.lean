import Couple58
import TopP658
import TopH658
import CheckP658
import CheckH658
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
theorem step6 (rows : FieldRows h r)
    {v t i a b X Y : ResidueField O} (g : FourData h r c v t i a b)
    (hx : Reduces O (seed58 h c 5 (k h)) X)
    (hy : Reduces O (seed58 h c 5 (j h)) Y) :
    ∃ Z L : ResidueField O, Reduces O (seed58 h c 6 (k h)) Z ∧
      Reduces O (seed58 h c 6 (j h)) L ∧
      8*Z+normP6 1 1 0 i a X v t b Y (residue O c.e)=0 ∧
      2*L+normH6 1 1 0 i a X v t b Y (residue O c.e)=0 := by
  have d2 := g.k2
  have u2 := g.j2
  simp only [seed58,show 2-1=1 from rfl,pow_one] at d2 u2
  refine solve_rates h r p c 6 (by decide) (by decide)
    (fifth_sized h r c g hx hy)
    (.mul (.pow (.atom 0) 7) (.mul (.atom 2) (.der (.der (.der L376)))))
    (.mul (.pow (.atom 0) 7) (.der (.der (hStar56 L376 L1227))))
    formP6 formH6 ?_ ?_ support_P6 support_H6 ?_ ?_
  · change (k h)^7 * (realInclusion m.a * δ^[3] (read55 h r L376)) = 0
    rw [rowP_zero h r rows]
    simp [Function.iterate_succ_apply]
  · change (k h)^7 * δ^[2] (read55 h r (hStar56 L376 L1227)) = 0
    rw [hstar_read h r rows]
    simp [Function.iterate_succ_apply]
  · rw [read_P6,show 6+1=7 from rfl,show 6-1=5 from rfl,scale_P6]
    exact transfer_P6 p.curv g.dk d2 g.k3 g.k4 hx u2 g.j3 g.j4 hy (Reduces.self c.e)
  · rw [read_H6,show 6+1=7 from rfl,show 6-1=5 from rfl,scale_H6]
    exact transfer_H6 p.curv g.dk d2 g.k3 g.k4 hx u2 g.j3 g.j4 hy (Reduces.self c.e)

end QSR.Integration.Ord.AxisField.Fast
