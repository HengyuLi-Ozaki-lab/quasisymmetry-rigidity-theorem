import Assembly48

/-! Time exactness and periods in the intrinsic differential field.
An ambient fraction solving the scalar ODE agrees in the field with a
pole-free representative. Periodicity is used only after this step. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Time
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

noncomputable def linear (c : ℂ) : R :=
  ⟨fun t => c*(t:ℂ),fun t =>
    analyticAt_const.mul (Complex.ofRealCLM.analyticAt t)⟩

noncomputable def wave (c : ℂ) : R :=
  ⟨fun t => Complex.exp (c*(t:ℂ)),fun t =>
    (analyticAt_cexp.restrictScalars (𝕜:=ℝ)).comp (analytic (linear c) t)⟩

private theorem linear_rate (c : ℂ) (t : ℝ) :
    HasDerivAt (linear c).val c t := by
  have i : HasDerivAt (fun s : ℝ => (s:ℂ)) (1:ℂ) t :=
    by simpa using (hasDerivAt_id' t).ofReal_comp
  simpa only [mul_one] using i.const_mul c

theorem linear_derivative (c : ℂ) : δ (inc (linear c)) = algebraMap ℂ K c := by
  rw [δ_inc,← inc.commutes]
  exact congrArg inc (Subtype.ext (funext fun t => (linear_rate c t).deriv))

theorem wave_derivative (c : ℂ) :
    δ (inc (wave c)) = algebraMap ℂ K c * inc (wave c) := by
  rw [δ_inc,← inc.commutes,← map_mul]
  apply congrArg inc
  apply Subtype.ext
  funext t
  change deriv (fun s => Complex.exp ((linear c).val s)) t = c*Complex.exp ((linear c).val t)
  rw [(linear_rate c t).cexp.deriv,mul_comm]

theorem wave_ne (c : ℂ) : inc (wave c) ≠ 0 := by
  apply inc_ne
  intro eq
  exact Complex.exp_ne_zero (c*(0:ℝ)) (congrArg (value 0) eq)

variable {x : K} {c : ℂ} {P : ℝ}

theorem exact_time (per : Returns P x) (pos : 0 < P)
    (dx : δ x = algebraMap ℂ K c) : c = 0 := by
  have dz : δ (x - inc (linear c)) = 0 := by
    rw [map_sub,dx,linear_derivative,sub_self]
  obtain ⟨v,hv⟩ := (constant_iff _).mp dz
  rw [sub_eq_iff_eq_add,← inc.commutes,← map_add] at hv
  rw [hv] at per
  have he := per.periodic 0
  change v + c*((↑((0:ℝ)+P)):ℂ) = v + c*((↑(0:ℝ)):ℂ) at he
  rw [zero_add,Complex.ofReal_zero,mul_zero,add_zero] at he
  exact (mul_eq_zero.mp (add_eq_left.mp he)).resolve_right (Complex.ofReal_ne_zero.mpr pos.ne')

theorem eigen_wave (dx : δ x = algebraMap ℂ K c * x) :
    ∃ v : ℂ, x = algebraMap ℂ K v * inc (wave c) := by
  have dz : δ (x / inc (wave c)) = 0 := by
    rw [deriv_div δ _ _ (wave_ne c),dx,wave_derivative]
    ring
  obtain ⟨v,hv⟩ := (constant_iff _).mp dz
  exact ⟨v,(div_eq_iff (wave_ne c)).mp hv⟩

theorem eigen_return (dx : δ x = algebraMap ℂ K c * x) (nx : x ≠ 0) :
    Returns P x ↔ Complex.exp (c*(P:ℂ)) = 1 := by
  obtain ⟨v,e⟩ := eigen_wave dx
  have nv : v ≠ 0 := by
    rintro rfl
    exact nx (by rw [e,map_zero,zero_mul])
  rw [e,← inc.commutes,← map_mul]
  constructor
  · intro per
    have he := per.periodic 0
    change v*Complex.exp (c*↑((0:ℝ)+P)) = v*Complex.exp (c*↑(0:ℝ)) at he
    rw [zero_add,Complex.ofReal_zero,mul_zero,Complex.exp_zero] at he
    exact mul_left_cancel₀ nv he
  · intro he
    apply returns_regular
    intro t
    change v*Complex.exp (c*↑(t+P)) = v*Complex.exp (c*↑t)
    rw [Complex.ofReal_add,mul_add,Complex.exp_add,he,mul_one]

theorem eigen_quantization (per : Returns P x) (nx : x ≠ 0)
    (dx : δ x = algebraMap ℂ K c * x) :
    ∃ n : ℤ, c*(P:ℂ) = n*(2*(Real.pi:ℂ)*Complex.I) :=
  Complex.exp_eq_one_iff.mp ((eigen_return dx nx).mp per)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {A : Data} {h : Ready u m}

theorem intrinsic_exact (o : Obstruction h A P) (mem : x ∈ intrinsic h)
    (dx : δ x = algebraMap ℂ K c) : c = 0 :=
  exact_time (o.returns x mem) o.period.pos dx

theorem intrinsic_eigen (o : Obstruction h A P) (mem : x ∈ intrinsic h) (nx : x ≠ 0)
    (dx : δ x = algebraMap ℂ K c * x) :
    (∃ v : ℂ, x = algebraMap ℂ K v * inc (wave c)) ∧
      ∃ n : ℤ, c*(P:ℂ) = n*(2*(Real.pi:ℂ)*Complex.I) :=
  ⟨eigen_wave dx,eigen_quantization (o.returns x mem) nx dx⟩

end QSR.Integration.Ord.AxisField.Time
