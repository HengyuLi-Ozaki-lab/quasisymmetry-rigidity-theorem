import Transfer1D
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 640000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC

variable {r : Remaining} {w t f jv y : ResidueField O}

theorem shearEq (h : Ready u m) :
    k h^2*(δ (W h)+W h^2+q68 h)=
      realInclusion m.a*(realInclusion m.lam-2*torque h)-(realInclusion m.a)^2*((k h)⁻¹)^2 := by
  rw [add_right_comm,show q68 h=algebraMap ℂ K (m.a:ℂ)*algebraMap ℂ K (m.b:ℂ) from rfl,
    shear_law]
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  simp only [U,torque,evalInc]
  field_simp
  ring

theorem changeR (h : Ready u m) :
    k h^2*(δ (X h)+3*W h*X h+q68 h-2*W h^2) =
    δ (correction h)+(3*W h-2*X h)*correction h+
      realInclusion m.a*(realInclusion m.lam-2*torque h)-(realInclusion m.a)^2*((k h)⁻¹)^2 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=X h*k h := (div_mul_cancel₀ _ nk).symm
  simp only [correction,Derivation.leibniz,Derivation.leibniz_pow,map_sub,smul_eq_mul,
    dk,Nat.cast_ofNat]
  norm_num
  linear_combination shearEq h

theorem corrected (rows : FieldRows h r) (s : Solo m r) (g : Good h O r) (v : Late h O r)
    (co : ConstantsIn O) (rw : Reduces O (W h) w) (rt : Reduces O (torque h) t)
    (rf : Reduces O (δ (torque h)) f) (ry : Reduces O (correction h) y) :
    Reduces O (δ (correction h)) (-w*y-putConstant co (m.a:ℂ)*(putConstant co (m.lam:ℂ)-2*t)-
      radial (putConstant co) m r w t f) := by
  have x := v.v6
  unfold Small at x
  rw [readtag6] at x
  have rx := x.add rw
  rw [sub_add_cancel,zero_add] at rx
  have b := fromR r rows s g v
  rw [changeR] at b
  have a := co.specialize (m.a:ℂ)
  have z := ((((num O 3).mul rw).sub ((num O 2).mul rx)).mul ry).add
    (a.mul ((co.specialize (m.lam:ℂ)).sub ((num O 2).mul rt)))
  have d := (z.sub ((a.pow 2).mul (g.sm.pow 2))).add (radialRead r co rw rt rf)
  simp only [Nat.cast_ofNat] at d
  convert b.sub d using 1 <;> (try simp only [evalInc]) <;> ring

theorem torquePair (r : Remaining) (co : ConstantsIn O) (v : Late h O r)
    (rw : Reduces O (W h) w) (rf : Reduces O (δ (torque h)) f) :
    Pair74 h O 1 1 f (w*f+putConstant co (force m r)*(w^2+putConstant co (cst m))) := by
  have p := (rw.mul rf).add ((co.specialize (force m r)).mul ((rw.pow 2).add (cp h co)))
  have a := (fromH co v).add p
  rw [sub_add_cancel,zero_add] at a
  exact pair h (intrinsic_stable h _ (torsion_mem h)) rf a

end QSR.Integration.Ord.AxisField.Lower.Bounded1
