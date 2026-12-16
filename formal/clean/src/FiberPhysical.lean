import FiberRadial

/-! The true leading row defines a complex coordinate over the fraction
field. Evaluate analytic functions before inverting anything in K. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1400000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {A : Data}

theorem fiber_horizontal (h : Ready u m) (ha : A.a ≠ 0) {p : R}
    (hp : ∀ s, p.val s = ↑(A.p (low m s))) :
    (curvature h)^3*p =
      (4*curvature h*algebraMap ℂ R (A.a:ℂ)⁻¹*D (curvature h) + -(4*(curvature h)^2*shear h))*2 := by
  have hd : D (curvature h) = lift (deriv (Pivot.k m)) (fun t => ((h.analytic t).2.1).deriv) :=
    deriv_lift _
  rw [hd]
  apply Subtype.ext
  funext s
  have eq : (Pivot.k m s)^3 * A.p (low m s) =
      (4*Pivot.k m s*A.a⁻¹*deriv (Pivot.k m) s + -(4*(Pivot.k m s)^2*S m s))*2 := by
    simp only [Data.p,low,first_pair h,J]
    field_simp [ha,(Pivot.positive h s).ne']
    ring
  have z := congrArg Complex.ofReal eq
  push_cast at z
  rw [← hp s] at z
  exact z

theorem fiber_vertical (h : Ready u m) (ha : A.a ≠ 0) {q : R}
    (hq : ∀ s, q.val s = ↑(A.q (low m s))) :
    q = (2*(curvature h)^4*algebraMap ℂ R (A.a:ℂ)⁻¹)*D (shear h) +
      (2*(curvature h)^4*algebraMap ℂ R (A.a:ℂ)⁻¹ * algebraMap ℂ R A.b +
      2*(curvature h)^4*(shear h)^2 - 2) := by
  have hd : D (shear h) = lift (deriv (S m)) (fun t => ((h.analytic t).2.2.2.2).deriv) :=
    deriv_lift _
  rw [hd]
  apply Subtype.ext
  funext s
  have eq : A.q (low m s) =
      2*(Pivot.k m s)^4*A.a⁻¹*deriv (S m) s +
      (2*(Pivot.k m s)^4*A.a⁻¹*A.b + 2*(Pivot.k m s)^4*(S m s)^2 - 2) := by
    simp only [Data.q,low,first_pair h,J]
    field_simp [ha,(Pivot.positive h s).ne']
    ring
  have z := congrArg Complex.ofReal eq
  push_cast at z
  rw [← hq s] at z
  exact z

theorem fiber_regular {r : Remaining} (h : Ready u m) (idn : Identification m r A)
    (ord : ∃ s, Pivot.Ordinary m s) {p q : R}
    (hp : ∀ s, p.val s = ↑(A.p (low m s))) (hq : ∀ s, q.val s = ↑(A.q (low m s))) :
    (inc (curvature h)^3*inc p/2)^2 + (inc q)^2 ≠ 0 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨s,hs⟩ := ord
  have det : A.det (low m s) ≠ 0 := by
    rw [(symbols h idn s).2.2.2.2]
    exact (Pivot.ordinary_iff h s).mp hs
  intro eq
  have hz : (inc (curvature h)^3*inc p)^2 + (2*inc q)^2 = 0 := by linear_combination 4*eq
  have he : (curvature h^3*p)^2 + (2*q)^2 = 0 := by
    apply inc_injective
    simpa only [map_pow,map_mul,map_add,map_ofNat,map_zero] using hz
  have z : ((Pivot.k m s:ℂ)^3*p.val s)^2+(2*q.val s)^2 = 0 := congrArg (value s) he
  rw [hp,hq] at z
  have er : (Pivot.k m s^3*A.p (low m s))^2 + (2*A.q (low m s))^2 = 0 := by
    exact_mod_cast z
  obtain ⟨kp,nq⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp er
  have zp := (mul_eq_zero.mp (sq_eq_zero_iff.mp kp)).resolve_left (pow_ne_zero 3 (Pivot.positive h s).ne')
  have zq := (mul_eq_zero.mp (sq_eq_zero_iff.mp nq)).resolve_left two_ne_zero
  exact det (by simp only [Data.det,zp,zq,zero_mul,sub_zero])

end QSR.Integration.Ord.AxisField
