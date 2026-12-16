import Atlas63
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} (pc : FirstCenter h O)
  (c : FastChart O (fastU h) (fastV h))
open Block59

structure Frame63 : Prop where
  ux : Band O ((δ (k h))⁻¹) c.e 2 1 0 (read55 h r x)
  uy : Band O ((δ (k h))⁻¹) c.e 2 1 0 (read55 h r y)
  vs : Band O ((δ (k h))⁻¹) c.e 2 2 1 (read55 h r s)
  vt : Band O ((δ (k h))⁻¹) c.e 2 2 1 (read55 h r t)
  wp : Band O ((δ (k h))⁻¹) c.e 2 3 2 (read55 h r p)
  wq : Band O ((δ (k h))⁻¹) c.e 2 3 2 (read55 h r q)
  ia : Band O ((δ (k h))⁻¹) c.e 2 0 0 (read55 h r (.inv (.atom 2)))
  ik : Band O ((δ (k h))⁻¹) c.e 2 0 0 (read55 h r (.inv (.atom 0)))

include pc in
theorem frame_seven (z : KnownSeven h c) : Frame63 h r c := by
  let ε := (δ (k h))⁻¹
  have f := basis_seven h r pc c z (l:=4) (q:=2) (by decide) (by decide)
  have k0 : Band O ε c.e 2 0 0 (k h) := f 0 (by decide) (by decide)
  have j0 : Band O ε c.e 2 0 0 (j h) := f 1 (by decide) (by decide)
  have a : Band O ε c.e 2 0 0 (realInclusion m.a) := f 2 (by decide) (by decide)
  have b : Band O ε c.e 2 0 0 (realInclusion m.b) := f 3 (by decide) (by decide)
  have a0 : Reduces O (realInclusion m.a) _ := pc.base.specialize (m.a:ℂ)
  have ia := a.inv (as_member (a0.inv ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))))
  have ik := k0.inv (as_member (pc.curv.inv one_ne_zero))
  have two : Band O ε c.e 2 0 0 2 := by simpa only [map_ofNat] using Band.scalar O ε c.e 2 pc.base 2
  have k1 : Band O ε c.e 2 1 0 (δ (k h)) := f 17 (by decide) (by decide)
  have j1 : Band O ε c.e 2 1 0 (δ (j h)) := f 23 (by decide) (by decide)
  have k2 : Band O ε c.e 2 2 1 (δ^[2] (k h)) := f 18 (by decide) (by decide)
  have j2 : Band O ε c.e 2 2 1 (δ^[2] (j h)) := f 24 (by decide) (by decide)
  have k3 : Band O ε c.e 2 3 2 (δ^[3] (k h)) := f 19 (by decide) (by decide)
  have j3 : Band O ε c.e 2 3 2 (δ^[3] (j h)) := f 25 (by decide) (by decide)
  have kc := k0.pow pc.base 3
  have he := as_member pc.small
  have z1 := ((two.mul a).mul k0).mul j0
  have z2 := j1.add (b.raise he (by decide) (by decide))
  have z3 := z2.add ((a.mul (j0.pow pc.base 2)).raise he (by decide) (by decide))
  have z4 := (a.mul ik).raise he (s:=1) (t:=0) (by decide) (by decide)
  refine ⟨(two.mul k1).sub (z1.raise he (by decide) (by decide)),?_,
    two.mul k2,kc.mul j2,two.mul k3,kc.mul j3,ia,ik⟩
  change Band O ε c.e 2 1 0
    ((k h)^3*(δ (j h)+realInclusion m.b+realInclusion m.a*(j h)^2)-realInclusion m.a/k h)
  rw [div_eq_mul_inv]
  exact (kc.mul z3).sub z4

include pc in
theorem principal_seven (rows : FieldRows h r) (known : KnownSeven h c) :
    Band O ((δ (k h))⁻¹) c.e 4 3 1 (read55 h r principalP59) ∧
    Band O ((δ (k h))⁻¹) c.e 3 4 2 (read55 h r principalH59) ∧
    Band O ((δ (k h))⁻¹) c.e 3 5 3 (read55 h r principalG59) := by
  have f := basis_seven h r pc c known (l:=4) (q:=3) (by decide) (by decide)
  have e := basis_seven h r pc c known (l:=3) (q:=4) (by decide) (by decide)
  have a := (band_code h r pc e _ part_P59 (by decide)).neg
  have b := (band_code h r pc f _ part_H59 (by decide)).neg
  have g := (band_code h r pc f _ part_G59 (by decide)).neg
  have sub (x y : Term55) (eq : read55 h r x = 0) :
      -read55 h r (.sub x y) = read55 h r y := by
    change -(read55 h r x-read55 h r y) = _
    rw [eq,zero_sub,neg_neg]
  have gz : read55 h r originalG59 = 0 := by
    change read55 h r g57 / (3*(realInclusion m.a)^2*(k h)^8) = 0
    rw [g57_vanish h r rows,zero_div]
  rw [sub originalP59 _ (rowP_zero h r rows)] at a
  rw [sub originalH59 _ (hstar_read h r rows)] at b
  rw [sub originalG59 _ gz] at g
  exact ⟨a,b,g⟩

open Block59
include pc in
theorem hidden_seven (rows : FieldRows h r) (known : KnownSeven h c) :
    Band O ((δ (k h))⁻¹) c.e 2 8 4 (read55 h r Bpart) := by
  obtain ⟨u,v,s,t,p,q,ia,ik⟩ := frame_seven h r pc c known
  obtain ⟨P,H,G⟩ := principal_seven h r pc c rows known
  have n := (u.mul u).add (v.mul v)
  have uv := (u.mul s).add (v.mul t)
  have uw := (u.mul p).add (v.mul q)
  have vv := (s.mul s).add (t.mul t)
  have vw := (s.mul p).add (t.mul q)
  have detv := (u.mul t).sub (v.mul s)
  have detw := (u.mul q).sub (v.mul p)
  have two : Band O ((δ (k h))⁻¹) c.e 2 0 0 2 := by
    simpa only [map_ofNat] using Band.scalar O ((δ (k h))⁻¹) c.e 2 pc.base 2
  have three : Band O ((δ (k h))⁻¹) c.e 2 0 0 3 := by
    simpa only [map_ofNat] using Band.scalar O ((δ (k h))⁻¹) c.e 2 pc.base 3
  have six : Band O ((δ (k h))⁻¹) c.e 2 0 0 6 := by
    simpa only [map_ofNat] using Band.scalar O ((δ (k h))⁻¹) c.e 2 pc.base 6
  have ik2 := ik.pow pc.base 2
  have gp := (n.mul G.diff).add ((six.mul uv).mul (G.cut (by decide : 2 ≤ 3)))
  have pp := ((uv.mul P.diff.diff).add
    (((three.mul uw).add (two.mul vv)).mul (P.diff.cut (by decide : 2 ≤ 3)))).sub
    ((six.mul vw).mul (P.cut (by decide : 2 ≤ 4)))
  have hp := (detv.mul H.diff).add ((three.mul detw).mul (H.cut (by decide : 2 ≤ 3)))
  exact (gp.sub (ik2.mul pp)).sub (((two.mul ia).mul ik2).mul hp)

end QSR.Integration.Ord.AxisField.Fast
