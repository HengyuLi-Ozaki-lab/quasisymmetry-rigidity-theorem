import SolveW0g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {k₀ s : ℂ}

theorem reality0g (hk : algebraMap ℂ K k₀ = k h)
    (nk : k₀ ≠ 0) (rel : (m.a:ℂ)^2+k₀^4*s^2=0)
    (pr : profileG0g r m.a m.b m.lam k₀ s = 0) :
    r.p₂ 1 = 0 ∧ 8*profileN0g r m.a m.b m.lam k₀ + 5*(m.a:ℂ)*k₀^2 -
      21*(m.a:ℂ)*(m.lam:ℂ)^2 = 0 ∧
    gamma0g r m.a m.b m.lam k₀ s = s*((m.lam:ℂ)^2-k₀^2)*5/128 := by
  have kreal : conjugateK (k h) = k h := conjugateK_real (g:=Pivot.k m) (fun _ => rfl)
  rw [←hk,conjugateK_constant] at kreal
  have kr := (algebraMap ℂ K).injective kreal
  have ns : starRingEnd ℂ s - s ≠ 0 := by
    intro z
    obtain ⟨x,hx⟩ := Complex.conj_eq_iff_real.mp kr
    obtain ⟨y,hy⟩ := Complex.conj_eq_iff_real.mp (sub_eq_zero.mp z)
    rw [hx,hy] at rel
    have bad : m.a^2+x^4*y^2=0 := by exact_mod_cast rel
    have pos : 0 < m.a^2+x^4*y^2 := add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero m.a_ne) (by positivity)
    exact pos.ne' bad
  have q := congrArg (starRingEnd ℂ) pr
  unfold profileG0g profileN0g at q pr
  simp only [map_zero,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat,map_one,kr,Complex.conj_ofReal] at q
  have z : (126*k₀^2*(starRingEnd ℂ s - s)) * (r.p₂ 1:ℂ) = 0 := by
    linear_combination q-pr
  have p : (r.p₂ 1:ℂ) = 0 := (mul_eq_zero.mp z).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nk)) ns)
  rw [p,mul_zero,add_zero] at pr
  refine ⟨Complex.ofReal_eq_zero.mp p,pr,?_⟩
  unfold gamma0g num0g profileN0g
  rw [p,mul_zero,add_zero]
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  field_simp [na]
  linear_combination 16*s*pr

end QSR.Integration.Ord.AxisField.Lower
