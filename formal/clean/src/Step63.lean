import Pivot63
import Atlas63
import TopP763
import TopH763
import CheckP763
import CheckH763
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h))
open Lower.Left

include p in
theorem seventh_rates (rows : FieldRows h r)
    {v t i a b X Y Z W : ResidueField O} (g : Jets62 h r c v t i a b)
    (kn : KnownSix h c)
    (hx : Reduces O (seed58 h c 5 (k h)) X)
    (hy : Reduces O (seed58 h c 5 (j h)) Y)
    (hz : Reduces O (seed58 h c 6 (k h)) Z)
    (hw : Reduces O (seed58 h c 6 (j h)) W) :
    ∃ U L : ResidueField O, Reduces O (seed58 h c 7 (k h)) U ∧
      Reduces O (seed58 h c 7 (j h)) L ∧
      8*U+normP7 1 1 (residue O c.U) i a X Z v t b Y W (residue O c.e)=0 ∧
      2*L+normH7 1 1 (residue O c.U) i a X Z v t b Y W (residue O c.e)=0 := by
  have d2 := g.k2
  have u2 := g.j2
  simp only [seed58,show 2-1=1 from rfl,pow_one] at d2 u2
  refine solve_rates63 h r p c (final_sized h r p c kn (by decide))
    (.mul (.pow (.atom 0) 8) (.mul (.atom 2) (.der (.der (.der (.der L376))))))
    (.mul (.pow (.atom 0) 8) (.der (.der (.der (hStar56 L376 L1227)))))
    formP7 formH7 ?_ ?_ support_P7 support_H7 ?_ ?_
  · change (k h)^8 * (realInclusion m.a * δ^[4] (read55 h r L376)) = 0
    rw [rowP_zero h r rows]
    simp [Function.iterate_succ_apply]
  · change (k h)^8 * δ^[3] (read55 h r (hStar56 L376 L1227)) = 0
    rw [hstar_read h r rows]
    simp [Function.iterate_succ_apply]
  · rw [read_P7,show 7+1=8 from rfl,show 7-1=6 from rfl,scale_P7]
    exact transfer_P7 p.curv g.dk d2 g.k3 g.k4 hx hz u2 g.j3 g.j4 hy hw (Reduces.self c.e)
  · rw [read_H7,show 7+1=8 from rfl,show 7-1=6 from rfl,scale_H7]
    exact transfer_H7 p.curv g.dk d2 g.k3 g.k4 hx hz u2 g.j3 g.j4 hy hw (Reduces.self c.e)

theorem seven_of_rates (kn : KnownSix h c)
    {U L : ResidueField O}
    (hu : Reduces O (seed58 h c 7 (k h)) U)
    (hl : Reduces O (seed58 h c 7 (j h)) L) : KnownSeven h c := by
  intro n lo le
  by_cases last : n=7
  · subst n
    exact ⟨as_member hu,as_member hl⟩
  exact kn n lo (by omega)

end QSR.Integration.Ord.AxisField.Fast
