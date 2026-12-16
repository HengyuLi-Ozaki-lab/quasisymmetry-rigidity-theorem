import BridgeW0m
import JetBridgeW0m
import ExactW0m
import NormalizeW0m
import LowAW0m
import LowBW0m
import LowCW0m
import ValueW0m
import CombineW0m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {R : ResidueField O}

noncomputable def forceW0m (m : Mark Ω B Ψ) (r : Remaining) : ℝ :=
  gForceW0m m.a (m.a*m.b) m.lam (r.p₂ 0) (r.p₂ 1) (r.p₂ 2)
    (r.m₂ 1) (r.f₃ 1) (r.f₃ 3)

theorem readW0m (r : Remaining) (rows : FieldRows h r) (g : PeakDataW0l h O η R)
    {C : ℂ} (sq : C^2= -4*(m.a:ℂ)^2)
    (hZ : Reduces O (η*V76 h) (putConstant g.co C*(R+1)))
    (mL : offsetW1j h C∈intrinsic h)
    {T : ResidueField O} (vz : Reduces O (offsetW1j h C/(η*k h^2)) T) :
    Reduces O (η*k h^2*((η*W h)^3*realInclusion (forceW0m m r)))
      (-amountW0m R (putConstant g.co (m.a:ℂ)) (putConstant g.co C) T
        (putConstant g.co (coefficientW0l m r))) := by
  have co := g.co
  letI : CharZero (ResidueField O) := co.characteristic
  let a := realInclusion m.a
  let A := algebraMap ℂ K C
  let t := (k h)⁻¹
  let z := offsetW1j h C
  have ne := g.ne
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have kt : k h*t=1 := mul_inv_cancel₀ nk
  have rel : A^2 = -4*a^2 := by
    change (algebraMap ℂ K C)^2 = -4*(algebraMap ℂ K (m.a:ℂ))^2
    rw [←map_pow,sq,map_mul,map_neg,map_ofNat,map_pow]
  obtain ⟨l1,l2,l3⟩ := dOffsetW1j h C
  obtain ⟨v1,v2,v3⟩ := smallW0l g.toClockW0j mL vz
  have sg := scaledW0m g
  have ca : a∈O := co (m.a:ℂ)
  have cc : q68 h∈O := O.toSubring.mul_mem (co _) (co _)
  have cl : realInclusion m.lam∈O := co (m.lam:ℂ)
  have cA : A∈O := co C
  have jet := jetBridgeW0m a (q68 h) (W h) (X h) (δ (X h)) (δ (δ (X h))) (δ (δ (δ (X h))))
    (V76 h) (δ (V76 h)) (δ (δ (V76 h))) (δ (δ (δ (V76 h)))) (k h) t η A
    z (δ z) (δ (δ z)) (δ (δ (δ z))) ne nk kt rfl l1 l2 l3
  obtain ⟨i1,i2,i3,err,e1,e2,e3,re,high⟩ := bridgeW0m ca cc cl cA sg.mB sg.mX sg.mE sg.mF sg.mG
    sg.mZ g.sk g.st (as_member vz) (as_member v1) (as_member v2) (as_member v3) rel jet
  rw [←homogeneousDeepW0m,←homogeneousLeftW0m,←homogeneousRightW0m] at high
  have row := exactW0m r rows
  unfold allGW0m at row
  have eq := combineW0m η (k h) t (W h) _ _ _ _ _ _ _ _ _ _ _ _ _ _ ne nk kt high row
  have fc : realInclusion (forceW0m m r) =
      gForceW0m a (q68 h) (realInclusion m.lam) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1))
        (realInclusion (r.p₂ 2)) (realInclusion (r.m₂ 1)) (realInclusion (r.f₃ 1))
        (realInclusion (r.f₃ 3)) := by
    unfold forceW0m gForceW0m
    simp only [map_add,map_sub,map_mul,map_neg,map_ofNat,map_pow]
    rfl
  have lift {u v : K} {w : ResidueField O} (err : Reduces O (u-v) 0) (p : Reduces O v w) :
      Reduces O u w := by
    have z0 := err.add p
    rwa [sub_add_cancel,zero_add] at z0
  have val := valueW0m r g sq hZ vz (lift e1 v1) (lift e2 v2) (lift e3 v3)
  dsimp only at val
  have v := ((((((((val.add re).add (low0W0m r sg)).add (low1W0m r sg)).add (low2W0m r sg)).add
    (low3W0m r sg)).add (low4W0m r sg)).add (low5W0m r sg)).add (low6W0m r sg))
  simp only [add_zero] at v
  rw [fc,eq,homogeneousCoreW0m]
  exact v.neg

end QSR.Integration.Ord.AxisField.Lower
