import Assembly61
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

structure Jets62 (v t i a b : ResidueField O) : Prop where
  size : Sized56 O ((δ (k h))⁻¹) c.e 1 (symbol55 h r) 4 5
  dk : Reduces O ((δ (k h))⁻¹*δ (k h)) 1
  k2 : Reduces O (seed58 h c 2 (k h)) (residue O c.U)
  k3 : Reduces O (seed58 h c 3 (k h)) i
  k4 : Reduces O (seed58 h c 4 (k h)) a
  j2 : Reduces O (seed58 h c 2 (j h)) v
  j3 : Reduces O (seed58 h c 3 (j h)) t
  j4 : Reduces O (seed58 h c 4 (j h)) b

variable {v t i a b X Y : ResidueField O}
theorem fifth_size62 (g : Jets62 h r c v t i a b)
    (hx : Reduces O (seed58 h c 5 (k h)) X)
    (hy : Reduces O (seed58 h c 5 (j h)) Y) :
    Sized56 O ((δ (k h))⁻¹) c.e 1 (symbol55 h r) 5 6 := by
  intro n ii ci
  by_cases k5 : n = 21
  · subst n
    change ((δ (k h))⁻¹)^5*(c.e:K)^4*(1:K)^2*δ^[5] (k h) ∈ O
    rw [one_pow,mul_one]
    exact as_member hx
  by_cases j5 : n = 27
  · subst n
    change ((δ (k h))⁻¹)^5*(c.e:K)^4*(1:K)^2*δ^[5] (j h) ∈ O
    rw [one_pow,mul_one]
    exact as_member hy
  have eq : order56 5 n = order56 4 n ∧ order56 4 n ≤ 5 := by
    unfold order56 at *
    split_ifs at * <;> omega
  unfold extra56 level56
  rw [eq.1]
  exact g.size n ii eq.2

open Lower.Left
include p in
theorem step5_general (rows : FieldRows h r)
    {v t i a b : ResidueField O} (g : Jets62 h r c v t i a b)
     :
    ∃ Z L : ResidueField O, Reduces O (seed58 h c 5 (k h)) Z ∧
      Reduces O (seed58 h c 5 (j h)) L ∧
      8*Z+normP5 1 1 (residue O c.U) i a v t b (residue O c.e)=0 ∧
      2*L+normH5 1 1 (residue O c.U) i a v t b (residue O c.e)=0 := by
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

include p in
theorem step6_general (rows : FieldRows h r)
    {v t i a b X Y : ResidueField O} (g : Jets62 h r c v t i a b)
    (hx : Reduces O (seed58 h c 5 (k h)) X)
    (hy : Reduces O (seed58 h c 5 (j h)) Y) :
    ∃ Z L : ResidueField O, Reduces O (seed58 h c 6 (k h)) Z ∧
      Reduces O (seed58 h c 6 (j h)) L ∧
      8*Z+normP6 1 1 (residue O c.U) i a X v t b Y (residue O c.e)=0 ∧
      2*L+normH6 1 1 (residue O c.U) i a X v t b Y (residue O c.e)=0 := by
  have d2 := g.k2
  have u2 := g.j2
  simp only [seed58,show 2-1=1 from rfl,pow_one] at d2 u2
  refine solve_rates h r p c 6 (by decide) (by decide)
    (fifth_size62 h r c g hx hy)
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
