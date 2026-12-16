import LowerPos30

/-! Filter the actual lower array entering the cubic solve. In both
degree-three dot products at most one factor has degree ≥ 2. Thus the
weight-two cap suffices. Curl uses the fully divided magnetic field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1600000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

namespace LowerWeight

theorem base_mem {x : Series ℝ} {y : Series K} (a : (realBridge h).CR x y) (n i : ℕ) :
    y n i ∈ L h 1 := by
  have z := (realBridge h).vanish
    ((realBridge h).sub (a n i) ((realBridge h).base (x n i))) (fun _ => sub_self _)
  rw [sub_eq_zero.mp z]
  exact (L h 1).algebraMap_mem (x n i : ℂ)

theorem cap_sum (d : ℕ) (hd : d ≤ 3) : cap d + cap (3-d) ≤ 2 := by
  unfold cap
  split_ifs <;> omega

theorem cap_le (n : ℕ) : cap n ≤ n := by
  unfold cap
  split <;> omega

theorem pos_le (n : ℕ) : min (n-1) 1 ≤ cap n := by
  unfold cap
  split <;> omega

theorem num (cf : Coeff h r) (a : Quad h r f) (ds : f.W 1 (δ f.s)) :
    Tab f cap (numerator (domainParams h r) 3 (P h r) ()) := by
  have cu := base_mem h (domain_data h r).cur
  have x := (velocity h r f cf a ds).scalar cap_mono cu
  have y := ((position h r f cf a).lift pos_le).spin cf
  exact x.add y

theorem field (cf : Coeff h r) (a : Quad h r f) (ds : f.W 1 (δ f.s)) :
    Tab f cap (divided (domainParams h r) 3 (P h r) ()) := by
  have inv := base_mem h (domain_data h r).inv_complete
  exact ((num h r f cf a ds).scalar cap_mono inv).cut 4

end LowerWeight

open LowerWeight

theorem lower_bound (cf : Coeff h r) (a : Quad h r f) (ds : f.W 1 (δ f.s)) :
    LowerBound h r f := by
  have c := domain_data h r
  have N := num h r f cf a ds
  have V := velocity h r f cf a ds
  have F := position h r f cf a
  have D := field h r f cf a ds
  have H := F.dx.wedge F.dy (c:=fun n => n) (by intro n d hd; change min (d+1-1) 1 + min (n-d+1-1) 1 ≤ n; omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact (N.inner (F.rad.lift pos_le) 3 i.val 2 cap_sum).sub
      (.of_mem (base_mem h (c.den.prod c.radial) 3 i.val))
  · intro i
    exact (N.inner V 3 i.val 2 cap_sum).sub (.of_mem (base_mem h (c.den.prod c.strength) 3 i.val))
  · intro i
    exact ((V.lift cap_le).inner H 2 i.val 2 (by intro d hd; omega)).sub
      (.of_mem (base_mem h c.den 2 i.val))
  · intro i
    have dx := (D.lift cap_le).dx.inner F.dy 2 i.val 3 (by intro d hd; omega)
    have dy := (D.lift cap_le).dy.inner F.dx 2 i.val 3 (by intro d hd; omega)
    exact (dx.sub dy).sub (.of_mem (base_mem h c.target 2 i.val))

end QSR.Integration.Ord.AxisField.Third
