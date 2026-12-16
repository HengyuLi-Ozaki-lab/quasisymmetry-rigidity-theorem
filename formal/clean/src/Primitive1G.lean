import Motion1G
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1

variable {r : Remaining} {T : ℂ} {w : ResidueField O}

theorem Setup.jw (s : Setup h O r T w) :
    Lift h O 1 (W h) (-(W h^2+algebraMap ℂ K (cst m))) w
      (putConstant s.co (m.a:ℂ)*(putConstant s.co (m.lam:ℂ)-2*putConstant s.co T)) := by
  refine ⟨inW h,s.rw,?_⟩
  rw [one_mul,sub_neg_eq_add,← add_assoc,cst,map_mul]
  exact readW s.co s.sk s.rt

theorem Setup.jt (s : Setup h O r T w) :
    Lift h O 1 (torque h) (δ (torque h)) (putConstant s.co T) 0 := by
  refine ⟨torsion_mem h,s.rt,?_⟩
  rw [one_mul,sub_self,mul_zero]
  exact Reduces.zero O

theorem Setup.jf (s : Setup h O r T w) :
    let ι := putConstant s.co
    Lift h O 1 (δ (torque h)) (W h*δ (torque h)) 0
      (h0 (ι (m.a:ℂ)) (ι (m.b:ℂ)) (ι (m.lam:ℂ)) (ι T)+h1 (ι (m.a:ℂ)) (ι T)*w^2) := by
  refine ⟨intrinsic_stable h _ (torsion_mem h),s.rf,?_⟩
  rw [one_mul]
  exact s.outH

noncomputable def rateY (h : Ready u m) (r : Remaining) :=
  let ι := algebraMap ℂ K
  (-W h)*correction h-ι (m.a:ℂ)*(ι (m.lam:ℂ)-2*torque h)-
      rad (ι (m.a:ℂ)) (ι (cst m)) (ι (m.lam:ℂ)) (ι (moment m r)) 0 (W h) (torque h) (δ (torque h))

theorem eqY (h : Ready u m) (t : Profile m r T) :
    k h^2*(δ (correction h) - rateY h r) =
      2*correction h^2+(algebraMap ℂ K (m.a:ℂ))^2-errR h r := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  rw [errR,changeR,radial,t.force0,map_zero,rateY]
  simp only [evalInc,correction]
  field_simp
  <;> ring

theorem Setup.jy (s : Setup h O r T w) :
    let ι := putConstant s.co
    let a := ι (m.a:ℂ)
    let b := ι (m.b:ℂ)
    let l := ι (m.lam:ℂ)
    let t := ι T
    Lift h O 1 (correction h) (rateY h r) (-t^2*w)
       (2*(-t^2*w)^2+a^2-(r0 a b l t+r1 a b l t*w^2)) := by
  dsimp only
  refine ⟨inCorr h,s.ry,?_⟩
  rw [one_mul,eqY h s.test]
  simpa only [Nat.cast_ofNat] using (((num O 2).mul (s.ry.pow 2)).add
    ((s.co.specialize (m.a:ℂ)).pow 2)).sub s.outR

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
