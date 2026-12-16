import Atlas59
import Parts59
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

namespace Block59
noncomputable def x : Term55 :=
  .sub (.mul (.lit 2) (.atom 17))
    (.mul (.mul (.mul (.lit 2) (.atom 2)) (.atom 0)) (.atom 1))
noncomputable def y : Term55 :=
  .sub (.mul (.pow (.atom 0) 3) (.add (.add (.atom 23) (.atom 3))
    (.mul (.atom 2) (.pow (.atom 1) 2)))) (.div (.atom 2) (.atom 0))
noncomputable def s : Term55 := .mul (.lit 2) (.atom 18)
noncomputable def t : Term55 := .mul (.pow (.atom 0) 3) (.atom 24)
noncomputable def p : Term55 := .mul (.lit 2) (.atom 19)
noncomputable def q : Term55 := .mul (.pow (.atom 0) 3) (.atom 25)
noncomputable def N : Term55 := .add (.mul x x) (.mul y y)
noncomputable def uv : Term55 := .add (.mul x s) (.mul y t)
noncomputable def uw : Term55 := .add (.mul x p) (.mul y q)
noncomputable def vv : Term55 := .add (.mul s s) (.mul t t)
noncomputable def vw : Term55 := .add (.mul s p) (.mul t q)
noncomputable def detv : Term55 := .sub (.mul x t) (.mul y s)
noncomputable def detw : Term55 := .sub (.mul x q) (.mul y p)
noncomputable def Ppart : Term55 :=
  .sub (.add (.mul uv (.der (.der principalP59)))
     (.mul (.add (.mul (.lit 3) uw) (.mul (.lit 2) vv)) (.der principalP59)))
    (.mul (.mul (.lit 6) vw) principalP59)
noncomputable def Hpart : Term55 :=
  .add (.mul detv (.der principalH59)) (.mul (.mul (.lit 3) detw) principalH59)
noncomputable def Gpart : Term55 :=
  .add (.mul N (.der principalG59)) (.mul (.mul (.lit 6) uv) principalG59)
noncomputable def Bpart : Term55 :=
  .sub (.sub Gpart (.mul (.pow (.inv (.atom 0)) 2) Ppart))
    (.mul (.mul (.mul (.lit 2) (.inv (.atom 2))) (.pow (.inv (.atom 0)) 2)) Hpart)
end Block59

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} (pc : FirstCenter h O)
  (c : FastChart O (fastU h) (fastV h))
open Block59

structure Frame59 : Prop where
  ux : Band O ((δ (k h))⁻¹) c.e 1 1 0 (read55 h r x)
  uy : Band O ((δ (k h))⁻¹) c.e 1 1 0 (read55 h r y)
  vs : Band O ((δ (k h))⁻¹) c.e 1 2 1 (read55 h r s)
  vt : Band O ((δ (k h))⁻¹) c.e 1 2 1 (read55 h r t)
  wp : Band O ((δ (k h))⁻¹) c.e 1 3 2 (read55 h r p)
  wq : Band O ((δ (k h))⁻¹) c.e 1 3 2 (read55 h r q)
  ia : Band O ((δ (k h))⁻¹) c.e 1 0 0 (read55 h r (.inv (.atom 2)))
  ik : Band O ((δ (k h))⁻¹) c.e 1 0 0 (read55 h r (.inv (.atom 0)))

include pc in
theorem frame_band (z : KnownSix h c) : Frame59 h r c := by
  let ε := (δ (k h))⁻¹
  have f := basis_all h r pc c z (l:=4) (q:=1) (by decide) (by decide)
  have k0 : Band O ε c.e 1 0 0 (k h) := f 0 (by decide) (by decide)
  have j0 : Band O ε c.e 1 0 0 (j h) := f 1 (by decide) (by decide)
  have a : Band O ε c.e 1 0 0 (realInclusion m.a) := f 2 (by decide) (by decide)
  have b : Band O ε c.e 1 0 0 (realInclusion m.b) := f 3 (by decide) (by decide)
  have a0 : Reduces O (realInclusion m.a) _ := pc.base.specialize (m.a:ℂ)
  have ia := a.inv (as_member (a0.inv ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))))
  have ik := k0.inv (as_member (pc.curv.inv one_ne_zero))
  have two : Band O ε c.e 1 0 0 2 := by simpa only [map_ofNat] using Band.scalar O ε c.e 1 pc.base 2
  have k1 : Band O ε c.e 1 1 0 (δ (k h)) := f 17 (by decide) (by decide)
  have j1 : Band O ε c.e 1 1 0 (δ (j h)) := f 23 (by decide) (by decide)
  have k2 : Band O ε c.e 1 2 1 (δ^[2] (k h)) := f 18 (by decide) (by decide)
  have j2 : Band O ε c.e 1 2 1 (δ^[2] (j h)) := f 24 (by decide) (by decide)
  have k3 : Band O ε c.e 1 3 2 (δ^[3] (k h)) := f 19 (by decide) (by decide)
  have j3 : Band O ε c.e 1 3 2 (δ^[3] (j h)) := f 25 (by decide) (by decide)
  have kc := k0.pow pc.base 3
  have he := as_member pc.small
  have z1 := ((two.mul a).mul k0).mul j0
  have z2 := j1.add (b.raise he (by decide) (by decide))
  have z3 := z2.add ((a.mul (j0.pow pc.base 2)).raise he (by decide) (by decide))
  have z4 := (a.mul ik).raise he (s:=1) (t:=0) (by decide) (by decide)
  refine ⟨(two.mul k1).sub (z1.raise he (by decide) (by decide)),?_,
    two.mul k2,kc.mul j2,two.mul k3,kc.mul j3,ia,ik⟩
  change Band O ε c.e 1 1 0
    ((k h)^3*(δ (j h)+realInclusion m.b+realInclusion m.a*(j h)^2)-realInclusion m.a/k h)
  rw [div_eq_mul_inv]
  exact (kc.mul z3).sub z4

end QSR.Integration.Ord.AxisField.Fast
