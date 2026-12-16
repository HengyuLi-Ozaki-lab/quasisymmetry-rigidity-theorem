import Assembly100
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


/-- The quantity X/E has an actual representative in the intrinsic field.
The derivative of this quotient is determined even though the representative
used to prove Pair74 need not be X/E. -/
theorem transport102 {ρ E V Y : K} {v d y y' : ResidueField O}
    (g : Tangent69 h O η) (nd : d ≠ 0)
    (scale : Reduces O (η/ρ) d) (ne : E ≠ 0) (rate : ρ*δ E=(1-(V-1))*E)
    (rv : Reduces O V v) (mem : Y/E ∈ intrinsic h)
    (ry : Reduces O (Y/E) y) (dy : Pair74 h O η 1 y (d*y')) :
    Reduces O (ρ*δ Y/E) (y'+(1-(v-1))*y) := by
  obtain ⟨w,mw,rw,dw⟩ := dy
  rw [one_mul] at rw dw
  have diff := ry.sub rw
  rw [sub_self] at diff
  have tiny := g.ideal _ (sub_mem mem mw) diff
  have dr := tiny.add dw
  rw [map_sub,mul_sub,sub_add_cancel,zero_add] at dr
  have dt := dr.div scale nd
  rw [div_div_eq_mul_div,mul_assoc η,mul_div_cancel_left₀ _ g.ne,
    mul_div_cancel_left₀ _ nd, mul_comm] at dt
  have h' := dt.add (((Reduces.one O).sub (rv.sub (Reduces.one O))).mul ry)
  convert h' using 1
  rw [deriv_div δ _ _ ne]
  field_simp [ne]
  linear_combination E^2*Y*rate

end QSR.Integration.Ord.AxisField.Lower

