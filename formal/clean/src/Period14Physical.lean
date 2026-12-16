import Period14

/-! Joint periods of curvature and torsion on the actual arclength axis.
The scaled shear W satisfies W' = F − W². A period of F translates W to
another solution. At a maximum of W the forward and backward differences
have opposite weak signs, so the solutions intersect. Their difference
multiplied by an integrating factor is constant. -/
noncomputable section
namespace QSR.Integration.Ord
open QSR.Target QSR.LocalJet QSR.AxisData Set

theorem periodic_shift_meets {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f)
    (per : Function.Periodic f L) (nz : L ≠ 0) (d : ℝ) : ∃ s, f (s+d) = f s := by
  obtain ⟨_,⟨x,rfl⟩,mx⟩ := (per.compact_of_continuous nz hf).exists_isMaxOn
    (range_nonempty _) continuousOn_id
  have bound (s : ℝ) : f s ≤ f x := mx (mem_range_self s)
  have c : Continuous (fun s => f (s+d) - f s) :=
    (hf.comp (continuous_id.add continuous_const)).sub hf
  have lo : f (x+d) - f x ≤ 0 := sub_nonpos.mpr (bound _)
  have hi : 0 ≤ f (x-d+d) - f (x-d) := by rw [sub_add_cancel]; exact sub_nonneg.mpr (bound _)
  obtain ⟨s,hs⟩ := intermediate_value_univ x (x-d) c (show (0:ℝ) ∈ _ from ⟨lo,hi⟩)
  exact ⟨s,sub_eq_zero.mp hs⟩

/-- A real Riccati solution defined on the entire line, with some nonzero
period, shares every period of the forcing. -/
theorem periodic_riccati {F W : ℝ → ℝ} {d L : ℝ}
    (ode : ∀ s, HasDerivAt W (F s - W s ^ 2) s)
    (per : Function.Periodic W L) (nz : L ≠ 0) (p : Function.Periodic F d) :
    Function.Periodic W d := by
  have cw : Continuous W := continuous_iff_continuousAt.mpr fun s => (ode s).continuousAt
  obtain ⟨a,ha⟩ := periodic_shift_meets cw per nz d
  let C := fun s : ℝ => W (s+d) + W s
  let H := fun s : ℝ => ∫ t in a..s, C t
  have cc : Continuous C := (cw.comp (continuous_id.add continuous_const)).add cw
  have dh (s : ℝ) : HasDerivAt H (C s) s :=
    intervalIntegral.integral_hasDerivAt_right (cc.intervalIntegrable _ _)
      cc.stronglyMeasurable.stronglyMeasurableAtFilter cc.continuousAt
  let Z := fun s : ℝ => Real.exp (H s) * (W (s+d) - W s)
  have dz (s : ℝ) : HasDerivAt Z 0 s := by
    have shift := HasDerivAt.comp_add_const s d (ode (s+d))
    rw [p s] at shift
    convert (dh s).exp.mul (shift.sub (ode s)) using 1
    dsimp only [C]
    ring
  have const := is_const_of_deriv_eq_zero (fun s => (dz s).differentiableAt)
    (fun s => (dz s).deriv)
  intro s
  have z : Real.exp (H s) * (W (s+d) - W s) = 0 := by
    change Z s = 0
    rw [const s a]
    simp only [Z,ha,sub_self,mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (Real.exp_ne_zero _))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {P d : ℝ}

def frenetPair (m : Mark Ω B Ψ) (s : ℝ) : Pair := (Pivot.k m s,Pivot.T m s)

theorem periodic_W_iff :
    Function.Periodic (Pivot.W m) d ↔ Function.Periodic (S m) d := by
  have e (s : ℝ) : Pivot.W m s = m.a * S m s := rfl
  constructor
  · intro p s
    exact mul_left_cancel₀ m.a_ne (by rw [← e,← e,p s])
  · intro p s
    rw [e,e,p s]

theorem periodic_kT_iff (r : Ready u m) :
    (Function.Periodic (Pivot.k m) d ∧ Function.Periodic (Pivot.T m) d) ↔
      Function.Periodic (J m) d := by
  rw [periodic_J_iff,← periodic_W_iff]
  have ode (s : ℝ) : HasDerivAt (Pivot.W m)
      (rhs m.a m.b m.lam (Pivot.k m s) (Pivot.W m s) (Pivot.T m s)) s :=
    (Pivot.unit r s).riccati
  constructor
  · rintro ⟨pk,pt⟩
    obtain ⟨L,hl,hp⟩ := r.periodic
    have pw : Function.Periodic (Pivot.W m) L := hp.comp _
    let F := fun s => rhs m.a m.b m.lam (Pivot.k m s) 0 (Pivot.T m s)
    have pf : Function.Periodic F d := by intro s; dsimp only [F]; rw [pk s,pt s]
    refine ⟨pk,periodic_riccati ?_ pw hl.ne' pf⟩
    intro s
    convert ode s using 1
    dsimp only [F,rhs]
    ring
  · rintro ⟨pk,pw⟩
    refine ⟨pk,?_⟩
    intro s
    have dw : deriv (Pivot.W m) (s+d) = deriv (Pivot.W m) s := by
      rw [← deriv_comp_add_const (Pivot.W m) d s,
        show (fun x => Pivot.W m (x+d)) = Pivot.W m from funext pw]
    rw [(ode (s+d)).deriv,(ode s).deriv,pk s,pw s] at dw
    unfold rhs at dw
    have eq := (div_left_inj' (pow_ne_zero 2 (Pivot.positive r s).ne')).mp
      (add_left_cancel (sub_left_inj.mp dw))
    linarith only [mul_left_cancel₀ m.a_ne eq]

theorem periodic_frenet_iff (r : Ready u m) :
    Function.Periodic (frenetPair m) d ↔ Function.Periodic (J m) d := by
  rw [← periodic_kT_iff r]
  exact ⟨fun h => ⟨fun s => congrArg Prod.fst (h s),fun s => congrArg Prod.snd (h s)⟩,
    fun h s => Prod.ext (h.1 s) (h.2 s)⟩

theorem frenet_period_group (r : Ready u m) :
    periodGroup (frenetPair m) = periodGroup (J m) := by
  ext d
  exact periodic_frenet_iff r

theorem Primitive.least_frenet (h : Primitive m P) (r : Ready u m) :
    IsLeast {d | (Function.Periodic (Pivot.k m) d ∧ Function.Periodic (Pivot.T m) d) ∧
      0 < d} P := by
  simpa only [periodic_kT_iff r] using h.least

theorem Primitive.frenet_iff (h : Primitive m P) (r : Ready u m) :
    (Function.Periodic (Pivot.k m) d ∧ Function.Periodic (Pivot.T m) d) ↔
      ∃ n : ℤ, (n : ℝ)*P = d := (periodic_kT_iff r).trans h.periodic_iff

end QSR.Integration.Ord
