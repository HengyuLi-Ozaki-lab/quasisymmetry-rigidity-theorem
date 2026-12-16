import LBaseReal43

/-! Arclength differentiation of the real polar norm and its
zeroth-layer scalar offset. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third.Radial
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 200000

theorem coordinates (c : Lead.Coeff) (y : Low) (ha : c.a ≠ 0) (hk : Lead.k y ≠ 0) :
    Lead.k y^3*Lead.P c y/2 = x0 c y ∧ Lead.Q c y = y0 c y := by
  unfold x0 y0 Lead.P Lead.Q Lead.g
  constructor <;> field_simp [ha,hk] <;> ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (c : Lead.Coeff)

include h in
theorem norm_rate (s : ℝ) :
    HasDerivAt (fun t => n0 c (low m t)) (dn c (low m s)) s := by
  obtain ⟨K,J,D,E⟩ := Lead.components h s
  have hx : HasDerivAt (fun t => x0 c (low m t)) (dx c (low m s)) s := by
    apply ((((K.const_mul 4).div_const c.a).mul D).sub
      (((K.pow 2).const_mul 4).mul J)).congr_deriv
    unfold dx
    ring
  have hy : HasDerivAt (fun t => y0 c (low m t)) (dy c (low m s)) s := by
    apply (((((K.pow 4).const_mul 2).div_const c.a).mul E).add
      ((((K.pow 4).const_mul 2).mul ((J.pow 2).const_add (c.b/c.a))).sub_const 2)).congr_deriv
    unfold dy
    ring
  apply ((hx.pow 2).add (hy.pow 2)).congr_deriv
  unfold dn
  ring

theorem rest_tracks :
    Tracks (L h 0) (fun s => rest c (low m s)) := by
  have hk : Tracks (L h 0) (fun s => Lead.k (low m s)) := (tracks_pair h (le_refl 0)).1
  have hj : Tracks (L h 0) (fun s => Lead.j (low m s)) := (tracks_pair h (le_refl 0)).2
  have nz (s : ℝ) : Lead.k (low m s)^2 ≠ 0 := pow_ne_zero _ (Pivot.positive h s).ne'
  have b := Tracks.const (L h 0) c.b
  have p (i : Fin 3) := Tracks.const (L h 0) (c.p i)
  have p0 := (((Tracks.const (L h 0) (-2)).mul (p 0)).mul hj).mul (hk.pow 2)
  have p2 := ((((Tracks.const (L h 0) 2).mul (p 2)).mul hj).mul b).mul (hk.pow 2)
  have p3 := ((Tracks.const (L h 0) 3).mul hj).mul (hk.pow 2)
  have av : Tracks (L h 0) (fun _ => c.a⁻¹) := Tracks.const _ _
  unfold rest
  simp only [div_eq_mul_inv]
  exact (((((p0.add (((p 1).mul (hj.pow 2)).mul (hk.pow 2))).add
    ((p 1).mul ((hk.pow 2).inv nz))).sub ((((p 1).mul b).mul (hk.pow 2)).mul av)).add
    (p2.mul av)).add p3)

end QSR.Integration.Ord.AxisField.Third.Radial
