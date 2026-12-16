import Measure52
import Principal52
import Expr52

/-! Exact identity in the arclength field before reduction. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable (h : Ready u m) (r : Remaining)

theorem polynomial_inputs (rows : FieldRows h r) (branch : VelocityThree h) :
    let t := (X h)⁻¹
    ∃ x y q : K, δ x + y = 0 ∧ q ∈ speedBase h ∧ t^4*y ∈ speedPoly h ∧
      t^3*x = q + (8/algebraMap ℂ K (m.a:ℂ))*(1-W h*t)*accel h := by
  obtain ⟨z,full⟩ := actual_grade h branch
  let c := Lead.par m r
  have ha : c.a ≠ 0 := m.a_ne
  obtain ⟨u,tu,hu⟩ := grade_total z c ha
  obtain ⟨y,ty,hy⟩ := grade_remainder full c ha
  have ff : Grade h (speedBase h) 1 (fun s => Lead.f (low m s.val)) :=
    ⟨_,(coordinates h).2.2.2.2.2,by rw [pow_one];exact observed_shear h branch⟩
  obtain ⟨v,tv,hv⟩ := ((grade_Q z c ha).mul ff).raise z.time 1
  let x := u + observedP h + v
  have tx : (realBridge h).rel (fun s => Lead.total c (low m s.val)) x := by
    have eq : (fun s : m.interval => Lead.total c (low m s.val)) =
        fun s : m.interval => Lead.total c (Lead.zero (low m s.val)) +
          Lead.P c (low m s.val)*Lead.i (low m s.val) +
          Lead.Q c (Lead.zero (low m s.val))*Lead.f (low m s.val) :=
      funext fun s => Lead.principal c _ ha (full.nz s)
    rw [eq]
    exact (realBridge h).add ((realBridge h).add tu (observed_main h r)) tv
  refine ⟨x,y,((X h)⁻¹)^3*u+((X h)⁻¹)^3*v,?_,add_mem hu hv,hy,?_⟩
  · rw [add_comm]
    exact physical_rate h r rows tx ty
  · unfold x
    rw [mul_add,mul_add,observed_scaled h branch]
    ring

theorem measured_rate_inputs (rows : FieldRows h r) (branch : VelocityThree h) :
    RateInputs h := by
  obtain ⟨x,y,q,eq,hq,hy,top⟩ := polynomial_inputs h r rows branch
  exact ⟨x,y,q,eq,hq,speed_poly_le h hy,top⟩

end QSR.Integration.Ord.AxisField.Lower
