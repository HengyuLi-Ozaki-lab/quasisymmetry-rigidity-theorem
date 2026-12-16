import Assembly33

/-! Freeze the quadratic normal components at zero acceleration. Transfer
their exact affine differences to the chart over the analytic fraction field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
open private weight_zero_u₀ weight_zero_u₁ weight_zero_u₂ from Bound29
open private read_quad from Quad30
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1900000

section
open Lead
private theorem normal_real (c : Lead.Coeff) (y : Low) (hk : Lead.k y ≠ 0) :
    u₀ c y - (i y/(2*Lead.k y^4) - Lead.j y^2*i y/2 - Lead.j y*Lead.k y*Lead.f y/2)
      = u₀ c (Lead.zero y) ∧
    u₁ c y - (-Lead.k y*Lead.f y/2 - Lead.j y*i y) = u₁ c (Lead.zero y) ∧
    u₂ c y - (-i y/2) = u₂ c (Lead.zero y) := by
  unfold u₀ u₁ u₂ dt₀ dt₁ dt₂
  simp only [show Lead.k (Lead.zero y) = Lead.k y from rfl,show d (Lead.zero y) = d y from rfl,
    show Lead.j (Lead.zero y) = Lead.j y from rfl,show e (Lead.zero y) = e y from rfl,
    show i (Lead.zero y) = 0 from rfl,show Lead.f (Lead.zero y) = 0 from rfl,
    show U₀ c (Lead.zero y) = U₀ c y from rfl,show V₀ c (Lead.zero y) = V₀ c y from rfl,
    show W₀ c (Lead.zero y) = W₀ c y from rfl,show W₁ c (Lead.zero y) = W₁ c y from rfl,
    show V₁ c (Lead.zero y) = V₁ c y from rfl,show Z₁ c (Lead.zero y) = Z₁ c y from rfl,
    show t₀ c (Lead.zero y) = t₀ c y from rfl,show t₁ c (Lead.zero y) = t₁ c y from rfl,
    show t₂ c (Lead.zero y) = t₂ c y from rfl]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring
end

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

private theorem pow_rel {v : m.interval → ℝ} {x : K} (hv : (realBridge h).rel v x) (n : ℕ) :
    (realBridge h).rel (fun t => (v t)^n) (x^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact (realBridge h).one
  | succ n ih => simp only [pow_succ]; exact (realBridge h).mul ih hv

theorem normal_offsets :
    (q h r).u 0 () - (δ (δ (k h))/(2*(k h)^4) - (j h)^2*δ (δ (k h))/2 -
      j h*k h*δ (δ (j h))/2) ∈ L h 1 ∧
    (q h r).u 1 () - (-k h*δ (δ (j h))/2-j h*δ (δ (k h))) ∈ L h 1 ∧
    (q h r).u 2 () - (-δ (δ (k h))/2) ∈ L h 1 := by
  let T := realBridge h
  let c := Lead.par m r
  have pos : T.PosRel (Lead.qpos m r) (q h r) := (domain_data h r).pos2
  have kr : T.rel (fun t => Lead.k (low m t.val)) (k h) := (domain_data h r).k
  have jr : T.rel (fun t => Lead.j (low m t.val)) (j h) := (domain_data h r).S
  have dt : deriv (deriv (J m)) = fun t =>
      (deriv (deriv (Pivot.k m)) t,deriv (deriv (S m)) t) := pair_iter h 2
  have ir : T.rel (fun t => Lead.i (low m t.val)) (δ (δ (k h))) := by
    refine ⟨D (D (curvature h)),by rw [k,δ_inc,δ_inc],fun s => ?_⟩
    simp only [Lead.sample,Lead.i,low,dt]
    exact congrFun (iter_lift 2 (fun t => (h.analytic t).2.1)) s
  have ar : T.rel (fun t => Lead.f (low m t.val)) (δ (δ (j h))) := by
    refine ⟨D (D (shear h)),by rw [j,δ_inc,δ_inc],fun s => ?_⟩
    simp only [Lead.sample,Lead.f,low,dt]
    exact congrFun (iter_lift 2 (fun t => (h.analytic t).2.2.2.2)) s
  have nn (s : ℝ) : Lead.k (low m s) ≠ 0 := (Pivot.positive h s).ne'
  have e (s : ℝ) := normal_real c (low m s) (nn s)
  have t0 := T.div ir (T.mul T.two (pow_rel h kr 4))
    (fun t => mul_ne_zero two_ne_zero (pow_ne_zero 4 (nn t.val)))
  have t1 := T.div (T.mul (pow_rel h jr 2) ir) T.two (fun _ => two_ne_zero)
  have t2 := T.div (T.mul (T.mul jr kr) ar) T.two (fun _ => two_ne_zero)
  have t3 := T.div (T.mul (T.neg kr) ar) T.two (fun _ => two_ne_zero)
  have t4 := T.div (T.neg ir) T.two (fun _ => two_ne_zero)
  have u (s : ℝ) (i : Fin 3) :
      (Lead.qpos m r).u i (Lead.center h s) = Lead.pos_u c (low m s) i := by
    rw [Lead.qeq]
    exact Lead.position_u r h (Lead.center h s) i
  refine ⟨?_,?_,?_⟩
  · refine read_quad h (P:=fun z => z ∈ L h 1)
      (T.sub (pos.u 0) (T.sub (T.sub t0 t1) t2)) (weight_zero_u₀ h c) ?_
    intro s
    rw [u]
    exact (e s).1
  · refine read_quad h (P:=fun z => z ∈ L h 1)
      (T.sub (pos.u 1) (T.sub t3 (T.mul jr ir))) (weight_zero_u₁ h c) ?_
    intro s
    rw [u]
    exact (e s).2.1
  · refine read_quad h (P:=fun z => z ∈ L h 1)
      (T.sub (pos.u 2) t4) (weight_zero_u₂ h c) ?_
    intro s
    rw [u]
    exact (e s).2.2

end QSR.Integration.Ord.AxisField.Third
