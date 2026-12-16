import LongWeight36

/-! The leading part of the four longitudinal slots on the actual axis. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged LowerWeight
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2500000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem longitude_three (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let w := q h r
    let ax := 2*((fr h r).BX ()).2.1
    let bx := 2*((fr h r).BX ()).2.2-(fr h r).b*k h
    let ay := 2*((fr h r).BY ()).2.1+(fr h r).a/k h
    let byv := 2*((fr h r).BY ()).2.2+(fr h r).a*(k h*j h)
    f.W 1 ((g h r).lng 0 () - (δ (w.u 0 ())*ax + δ (w.h ())*bx)) ∧
    f.W 1 ((g h r).lng 1 () - ((δ (w.u 1 ())*ax + δ (w.v 0 ())*bx) +
      (δ (w.u 0 ())*ay + δ (w.h ())*byv))) ∧
    f.W 1 ((g h r).lng 2 () - ((δ (w.u 2 ())*ax + δ (w.v 1 ())*bx) +
      (δ (w.u 1 ())*ay + δ (w.v 0 ())*byv))) ∧
    f.W 1 ((g h r).lng 3 () - (δ (w.u 2 ())*ay + δ (w.v 1 ())*byv)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro w ax bx ay byv
  let c := domainParams h r
  let n := Long.N h r
  let v := Long.Vel h r
  have cf := coeff h r
  have a := quadratic h r f
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have hz : c.D (fun _ => 0) () = 0 := δ.map_zero
  have init : v 0 0 = (1,0,0) := rfl
  have off {d i : ℕ} (hi : d < i) : v d i = 0 := by
    unfold v Long.Vel restrict
    rw [if_neg (by omega)]
  have top (i : ℕ) : v 3 i = 0 := by simp [v,Long.Vel,restrict]
  obtain ⟨e,f3,g3⟩ := Long.off_plane c w ()
  obtain ⟨m0,m1,m2,m3⟩ := Long.split_three n v init (fun _ => off) (fun _ => off)
    (off (by decide)) top e f3 g3
  obtain ⟨xa,xb,ya,yb⟩ := Long.sum_columns c w () cf.hk hz
  have xp (t : ℕ) (ht : t ≤ 2) := Long.middle h r f cf a ds 0 t ht xa xb
  have yp (t : ℕ) (ht : t ≤ 2) := Long.middle h r f cf a ds 1 t ht ya yb
  have tar := base_mem h ((domain_data h r).den.prod (domain_data h r).strength) 3
  have wrap (i : Fin 4) {s t : K} (eq : conv dot n v 3 i.val = s + (n 3 i.val).1)
      (wt : f.W 1 (s-t)) : f.W 1 ((g h r).lng i () - t) := by
    change f.W 1 (conv dot n v 3 i.val -
      conv (· * ·) (density c) (strengthPair c) 3 i.val - t)
    rw [eq,sub_right_comm,add_sub_right_comm]
    exact (wt.add (Long.endpoint h r f cf a ds i.val)).sub (.of_mem (tar i.val))
  have pair {s t u v : K} (w1 : f.W 1 (s-u)) (w2 : f.W 1 (t-v)) :
      f.W 1 (s+t-(u+v)) := by rw [add_sub_add_comm]; exact w1.add w2
  exact ⟨wrap 0 m0 (xp 0 (by decide)),
    wrap 1 m1 (pair (xp 1 (by decide)) (yp 0 (by decide))),
    wrap 2 m2 (pair (xp 2 (by decide)) (yp 1 (by decide))),
    wrap 3 m3 (yp 2 (by decide))⟩

end QSR.Integration.Ord.AxisField.Third
