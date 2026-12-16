import LowW0b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}
variable {t : K} {k₀ : ResidueField O}

theorem slots0b (r : Remaining) (co : ConstantsIn O)
    (rk : Reduces O (k h) k₀) (dk : δ (k h) = 0)
    (jets : ∀ n, t^n*δ^[n] (j h)/j h ∈ O) :
    ∀ i : ℕ, i<36 → t^wD0b i * (j h)⁻¹^wtjW0 i * symbol55 h r i ∈ O := by
  have kjet (n : ℕ) : t^0 * (j h)⁻¹ ^ 0 * δ^[n] (k h) ∈ O := by
    rw [pow_zero,pow_zero,one_mul,one_mul]
    induction n with
    | zero => exact as_member rk
    | succ n _ =>
      rw [Function.iterate_succ_apply,dk]
      have q : δ^[n] (0:K) = 0 := Function.iterate_fixed (Derivation.map_zero δ) n
      rw [q]
      exact O.zero_mem
  have jjet (n : ℕ) : t^n * (j h)⁻¹ ^ 1 * δ^[n] (j h) ∈ O := by
    rw [pow_one,mul_right_comm,← div_eq_mul_inv]
    exact jets n
  have re (z : ℝ) : t^0 * (j h)⁻¹ ^ 0 * realInclusion z ∈ O := by
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact co _
  intro i hi
  interval_cases i
  · exact kjet 0
  · exact jjet 0
  · exact re m.a
  · exact re m.b
  · exact re m.lam
  · exact re r.K₀
  · exact re (r.p₂ 0)
  · exact re (r.p₂ 1)
  · exact re (r.p₂ 2)
  · exact re (r.m₂ 0)
  · exact re (r.m₂ 1)
  · exact re (r.m₂ 2)
  · exact re (r.f₃ 0)
  · exact re (r.f₃ 1)
  · exact re (r.f₃ 2)
  · exact re (r.f₃ 3)
  · exact re r.n₂
  · exact kjet 1
  · exact kjet 2
  · exact kjet 3
  · exact kjet 4
  · exact kjet 5
  · exact kjet 6
  · exact jjet 1
  · exact jjet 2
  · exact jjet 3
  · exact jjet 4
  · exact jjet 5
  · exact jjet 6
  · exact re r.C₂
  · exact re (r.m₃ 0)
  · exact re (r.m₃ 1)
  · exact re (r.m₃ 2)
  · exact re (r.m₃ 3)
  · exact kjet 7
  · exact jjet 7



theorem low0b (r : Remaining) (co : ConstantsIn O)
    (rk : Reduces O (k h) k₀) (nk : k₀ ≠ 0)
    (st : Reduces O t 0) (se : Reduces O (j h)⁻¹ 0) (nj : j h ≠ 0) (bd : t*j h ∈ O)
    (slots : ∀ i : ℕ, i<36 → t^wD0b i * (j h)⁻¹^wtjW0 i * symbol55 h r i ∈ O)
    (n l : ℕ) (x : Term55) (cert : check0b n l (runCode x)=true) :
    Reduces O (t^n * (j h)⁻¹^l * read55 h r x) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let p := runCode x
  obtain ⟨ok,v⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨ns,_,eq⟩ := runCode_spec h r x ok
  have num := low_raw0b st se (inv_ne_zero nj) (by rw [div_inv_eq_mul];exact bd) slots v
  rw [eq] at num
  have nat : Reduces O (p.s:K) (p.s:ResidueField O) := by
    simpa only [map_natCast] using co.specialize (p.s:ℂ)
  have a : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have den := nat.mul ((rk.mul a).pow p.d)
  have nz : (p.s:ResidueField O) * (k₀*putConstant co (m.a:ℂ))^p.d ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr ns)
      (pow_ne_zero _ (mul_ne_zero nk ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))))
  have out := num.div den nz
  change Reduces O ((t^n * (j h)⁻¹^l * (read55 h r x*(p.s:K)*
    (k h * realInclusion m.a)^p.d)) / ((p.s:K)*(k h*realInclusion m.a)^p.d)) (0 / _) at out
  rw [zero_div,mul_assoc (read55 h r x),← mul_assoc,mul_div_cancel_right₀ _ (den.nonzero nz)] at out
  exact out

end QSR.Integration.Ord.AxisField.Lower
