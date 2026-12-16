import Core52

/-! Isolate the only appearance of normalized curvature acceleration. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable (h : Ready u m) (r : Remaining)

noncomputable def observedP :=
  8*(X h-W h)/(algebraMap ℂ K (m.a:ℂ)*k h)*δ (δ (k h))

theorem observed_main :
    (realBridge h).rel (fun s => Lead.P (Lead.par m r) (low m s.val)*Lead.i (low m s.val))
      (observedP h) := by
  obtain ⟨c,g,d,_,i,_⟩ := coordinates h
  have kp : ∀ s : m.interval, Lead.k (low m s.val) ≠ 0 :=
    fun s => (Pivot.positive h s.val).ne'
  let T := realBridge h
  have a : T.rel (fun _ => m.a) (algebraMap ℂ K (m.a:ℂ)) := T.base _
  have eight : T.rel (fun _ => 8) 8 := by simpa only [map_ofNat] using T.base 8
  unfold observedP
  rw [shear]
  exact T.mul (T.div (T.mul eight (T.sub (T.div d c kp) (T.mul a g)))
    (T.mul a c) (fun s => mul_ne_zero m.a_ne (kp s))) i

theorem observed_scaled (branch : VelocityThree h) :
    ((X h)⁻¹)^3*observedP h =
      (8/algebraMap ℂ K (m.a:ℂ))*(1-W h*(X h)⁻¹)*accel h := by
  have nz : X h ≠ 0 := fun eq => branch.2.1 (eq.symm ▸ isAlgebraic_zero)
  change ((X h)⁻¹)^3 * (8*(X h-W h)/(algebraMap ℂ K (m.a:ℂ)*k h)*δ (δ (k h))) =
    (8/algebraMap ℂ K (m.a:ℂ))*(1-W h*(X h)⁻¹)*(((X h)⁻¹)^2*1^1*δ (δ (k h))/k h)
  simp only [div_eq_mul_inv,mul_inv_rev]
  linear_combination 8*(algebraMap ℂ K (m.a:ℂ))⁻¹*(k h)⁻¹*δ (δ (k h))*((X h)⁻¹)^2*
    (mul_inv_cancel₀ nz)

end QSR.Integration.Ord.AxisField.Lower
