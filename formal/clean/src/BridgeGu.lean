import ReduceGu
import JetGu
import FinalFastTb
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGu
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x PackT
open HarmonicGt FastGe Bound0y
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 94000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {r : Remaining}

theorem phase (rows : FieldRows h r) (hq : r.p₂ 1=0) :
    row (realInclusion m.b^2*U₀ h) (realInclusion (m.a*m.b^3)) 1
      (realInclusion (m.b*m.lam)) (realInclusion (m.b*r.K₀))
      (realInclusion (diff m r)+(realInclusion (tbB m r)+realInclusion (m.b*m.lam))/2)
      0 (realInclusion (m.a*m.b^3)*(realInclusion (tbB m r)+realInclusion (m.b*m.lam))/2)
      (realInclusion m.b*W h) (realInclusion m.b*X h)
      (realInclusion m.b^2*δ (X h)) (realInclusion m.b^3*δ (δ (X h)))
      (realInclusion m.b*torque h) (realInclusion m.b^2*δ (torque h))
      (realInclusion m.b^3*δ (δ (torque h)))=0 := by
  have p := physical r rows
  rw [hq,map_zero] at p
  have lhs := scaling (U₀ h) (realInclusion m.a) (realInclusion m.b)
    (realInclusion m.lam) (realInclusion r.K₀)
    (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 2))
    (W h) (X h) (δ (X h)) (δ (δ (X h)))
    (torque h) (δ (torque h)) (δ (δ (torque h)))
  rw [p,mul_zero] at lhs
  have pa : diff m r+(tbB m r+m.b*m.lam)/2=r.p₂ 0 := by
    unfold diff tbB
    ring
  have pr : m.a*m.b^3*(tbB m r+m.b*m.lam)/2=m.b^4*r.p₂ 2 := by
    unfold tbB
    rw [sub_add_cancel]
    have aa := m.a_ne
    field_simp
    ring
  have p0 := congrArg realInclusion pa
  have p2 := congrArg realInclusion pr
  simp only [map_add,map_mul,map_ofNat,map_div₀,map_pow] at p0 p2 ⊢
  rw [p0,p2]
  exact lhs.symm

theorem nonzero_v {N A T J x s : K} (c : Rates h N A T J x s) : quad T J x≠0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  exact right_ne_zero_of_mul (c.k2 ▸ (show 4*realInclusion m.b^2*U₀ h≠0 from mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (Input.bn m))) (pow_ne_zero 2 nk)))

theorem vanish {N A T J x s : K} (c : Rates h N A T J x s)
    (rows : FieldRows h r) (hq : r.p₂ 1=0) :
    lifted A (quad T J x) (realInclusion (m.a*m.b^3))
      (realInclusion (tbB m r)) (realInclusion (diff m r)) (realInclusion (m.b*m.lam))
      (realInclusion (m.b*r.K₀)) N T x (cap T J x) (vel1 N T J x) (vel2 N T J x)
      (tau0 N (realInclusion (m.b*m.lam)) A T J x) (rot1 N (realInclusion (m.b*m.lam)) A T J x)
      (rot2 N (realInclusion (m.b*m.lam)) A T J x)=0 := by
  have g := degree A (quad T J x) (realInclusion (m.a*m.b^3))
    (realInclusion (tbB m r)) (realInclusion (diff m r)) (realInclusion (m.b*m.lam))
    (realInclusion (m.b*r.K₀))
    (realInclusion m.b*W h) (realInclusion m.b*X h)
    (realInclusion m.b^2*δ (X h)) (realInclusion m.b^3*δ (δ (X h)))
    (realInclusion m.b*torque h) (realInclusion m.b^2*δ (torque h))
    (realInclusion m.b^3*δ (δ (torque h)))
  have u : A*quad T J x/4=realInclusion m.b^2*U₀ h := by rw [←c.k2]; ring
  rw [u,phase rows hq,mul_zero,c.qw,c.qx,c.qd,c.qe,c.qt,c.qf,c.qj,reduce (H := cap T J x),
    c.qs,sub_self,zero_mul,add_zero] at g
  have nc : realInclusion (m.a*m.b^3)≠0 := (map_ne_zero realInclusion).mpr
    (mul_ne_zero m.a_ne (pow_ne_zero 3 (Input.bne m)))
  exact (mul_eq_zero.mp g.symm).resolve_left (pow_ne_zero 2 nc)

end QSR.Integration.Ord.AxisField.Lower.HarmonicGu
