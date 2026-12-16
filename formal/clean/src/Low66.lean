import Block66
import CheckPlow66
import CheckHlow66
import CheckGlow66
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

include pc in
theorem principal_bands66 (rows : FieldRows h r) (known : KnownSix h c) :
    Band O ((δ (k h))⁻¹) c.e 3 3 0 (read55 h r principalP66) ∧
    Band O ((δ (k h))⁻¹) c.e 2 4 1 (read55 h r principalH66) ∧
    Band O ((δ (k h))⁻¹) c.e 2 5 2 (read55 h r principalG66) := by
  have f := basis_all h r pc c known (l:=4) (q:=2) (by decide) (by decide)
  have e := basis_all h r pc c known (l:=3) (q:=3) (by decide) (by decide)
  have a := (band_code h r pc e _ part_P66 (by decide)).neg
  have b := (band_code h r pc f _ part_H66 (by decide)).neg
  have g := (band_code h r pc f _ part_G66 (by decide)).neg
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

include pc in
theorem hidden_band66 (rows : FieldRows h r) (known : KnownSix h c) :
    Band O ((δ (k h))⁻¹) c.e 1 8 3 (read55 h r Block66.Bpart) := by
  obtain ⟨u,v,s,t,p,q,ia,ik⟩ := frame_band h r pc c known
  obtain ⟨P,H,G⟩ := principal_bands66 h r pc c rows known
  have n := (u.mul u).add (v.mul v)
  have uv := (u.mul s).add (v.mul t)
  have uw := (u.mul p).add (v.mul q)
  have vv := (s.mul s).add (t.mul t)
  have vw := (s.mul p).add (t.mul q)
  have detv := (u.mul t).sub (v.mul s)
  have detw := (u.mul q).sub (v.mul p)
  have two : Band O ((δ (k h))⁻¹) c.e 1 0 0 2 := by
    simpa only [map_ofNat] using Band.scalar O ((δ (k h))⁻¹) c.e 1 pc.base 2
  have three : Band O ((δ (k h))⁻¹) c.e 1 0 0 3 := by
    simpa only [map_ofNat] using Band.scalar O ((δ (k h))⁻¹) c.e 1 pc.base 3
  have six : Band O ((δ (k h))⁻¹) c.e 1 0 0 6 := by
    simpa only [map_ofNat] using Band.scalar O ((δ (k h))⁻¹) c.e 1 pc.base 6
  have ik2 := ik.pow pc.base 2
  have gp := (n.mul G.diff).add ((six.mul uv).mul (G.cut (by decide : 1 ≤ 2)))
  have pp := ((uv.mul P.diff.diff).add
    (((three.mul uw).add (two.mul vv)).mul (P.diff.cut (by decide : 1 ≤ 2)))).sub
    ((six.mul vw).mul (P.cut (by decide : 1 ≤ 3)))
  have hp := (detv.mul H.diff).add ((three.mul detw).mul (H.cut (by decide : 1 ≤ 2)))
  exact (gp.sub (ik2.mul pp)).sub (((two.mul ia).mul ik2).mul hp)

end QSR.Integration.Ord.AxisField.Fast
