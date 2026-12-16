import PeriodTime49

/-! The normalized time circle is primitive already for a rational
parameter carrying k² and shear. Positivity recovers the period of k
without assuming it is rational in that parameter. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Time
open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1300000

variable {x y : K} {c : ℂ} {P d : ℝ}

theorem rational_return (r : Returns d x) (y_mem : y ∈ IntermediateField.adjoin ℂ {x}) :
    Returns d y := by
  refine IntermediateField.adjoin_induction ℂ (p:=fun z _ => Returns d z)
    ?_ ?_ ?_ ?_ ?_ y_mem
  · rintro z (rfl : z = x)
    exact r
  · intro z
    rw [← inc.commutes]
    exact returns_regular _ (fun _ => rfl)
  · exact fun _ _ _ _ => Returns.add
  · exact fun _ _ => Returns.inv
  · exact fun _ _ _ _ => Returns.mul

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {A : Data} {h : Ready u m}

theorem squared_return (per : Returns d x)
    (hk : k h ^ 2 ∈ IntermediateField.adjoin ℂ {x})
    (hj : j h ∈ IntermediateField.adjoin ℂ {x}) : Function.Periodic (J m) d := by
  apply periodic_J_iff.mpr
  have kp : Returns d (inc ((curvature h)^2)) := by
    rw [map_pow]
    exact rational_return per hk
  have jp : Returns d (inc (shear h)) := rational_return per hj
  constructor
  · intro t
    have eq : (Pivot.k m (t+d) : ℂ)^2 = (Pivot.k m t : ℂ)^2 := kp.periodic t
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow] at eq
    have same := Complex.ofReal_injective eq
    exact (sq_eq_sq₀ (Pivot.positive h (t+d)).le (Pivot.positive h t).le).mp same
  · intro t
    exact Complex.ofReal_injective (jp.periodic t)

theorem primitive_frequency (o : Obstruction h A P) (mem : x ∈ intrinsic h)
    (hk : k h ^ 2 ∈ IntermediateField.adjoin ℂ {x})
    (hj : j h ∈ IntermediateField.adjoin ℂ {x})
    (nx : x ≠ 0) (dx : δ x = algebraMap ℂ K c * x) :
    c*(P:ℂ) = 2*(Real.pi:ℂ)*Complex.I ∨
      c*(P:ℂ) = -(2*(Real.pi:ℂ)*Complex.I) := by
  obtain ⟨n,cn⟩ := eigen_quantization (o.returns x mem) nx dx
  have ne : n ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero,zero_mul] at cn
    have half : Returns (P/2) x := by
      rw [eigen_return dx nx,Complex.ofReal_div,Complex.ofReal_ofNat,← mul_div_assoc,cn,
        zero_div,Complex.exp_zero]
    have hp := o.period.pos
    have le : P ≤ P/2 := o.period.least.2 ⟨squared_return half hk hj,half_pos hp⟩
    linarith
  have period : Returns (P/(n:ℝ)) x := by
    rw [eigen_return dx nx,Complex.ofReal_div,Complex.ofReal_intCast,← mul_div_assoc,cn]
    have hn : (n:ℂ) ≠ 0 := Int.cast_ne_zero.mpr ne
    rw [mul_comm (n:ℂ),mul_div_cancel_right₀ _ hn]
    exact Complex.exp_eq_one_iff.mpr ⟨1,by simp⟩
  obtain ⟨q,eq⟩ := o.period.periodic_iff.mp (squared_return period hk hj)
  have hn : (n:ℝ) ≠ 0 := Int.cast_ne_zero.mpr ne
  have idn : (q:ℝ)*(n:ℝ) = 1 := by
    apply mul_right_cancel₀ o.period.pos.ne'
    rw [one_mul,mul_assoc,mul_comm (n:ℝ),← mul_assoc]
    exact (eq_div_iff hn).mp eq
  have prod : n*q = 1 := by
    rw [mul_comm]
    exact_mod_cast idn
  rcases Int.isUnit_iff.mp (isUnit_of_mul_eq_one n q prod) with one | neg
  · left
    simpa only [one,Int.cast_one,one_mul] using cn
  · right
    simpa only [neg,Int.cast_neg,Int.cast_one,neg_one_mul] using cn

theorem generator_frequency (o : Obstruction h A P)
    (gen : intrinsic h = IntermediateField.adjoin ℂ {x})
    (nx : x ≠ 0) (dx : δ x = algebraMap ℂ K c * x) :
    c*(P:ℂ) = 2*(Real.pi:ℂ)*Complex.I ∨
      c*(P:ℂ) = -(2*(Real.pi:ℂ)*Complex.I) := by
  have mem : x ∈ intrinsic h :=
    gen.symm ▸ IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)
  have kp : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have jp : j h ∈ intrinsic h := (intrinsic_jets h 0).2
  exact primitive_frequency o mem (gen ▸ pow_mem kp 2) (gen ▸ jp) nx dx

end QSR.Integration.Ord.AxisField.Time
