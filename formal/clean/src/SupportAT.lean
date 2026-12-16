import Witness166
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FourthAT
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}


noncomputable def scatter (h : Ready u m) (r : Remaining) (σ : ℕ → K) (i : ℕ) : K :=
  if 22 ≤ i ∧ i ≤ 29 then symbol55 h r (i-13) else σ i

theorem scattered (r : Remaining) (co : ConstantsIn O) {σ : ℕ → K}
    (hσ : Fits2j h O r η σ) : Side138 O (scatter h r σ) := by
  have a := hσ.side
  refine ⟨?_,a.sq,a.ng,a.nz,a.sz,a.sa⟩
  intro i
  unfold scatter
  split
  · rename_i hb
    have lo := hb.1
    have hi := hb.2
    interval_cases i
    · exact co (r.m₂ 0:ℂ)
    · exact co (r.m₂ 1:ℂ)
    · exact co (r.m₂ 2:ℂ)
    · exact co (r.f₃ 0:ℂ)
    · exact co (r.f₃ 1:ℂ)
    · exact co (r.f₃ 2:ℂ)
    · exact co (r.f₃ 3:ℂ)
    · exact co (r.n₂:ℂ)
  · exact a.mem _

theorem peel {t q a l b : K} (ne : η ≠ 0)
    (u : Tiny134 O (η^4) (t*q+η^4*a))
    (v : Tiny134 O (η^4) (t*(q-η*l)+η^4*(a-b))) :
    Tiny134 O (η^3) (t*l+η^3*b) := by
  have d := u.sub v
  rw [show t*q+η^4*a-(t*(q-η*l)+η^4*(a-b)) = η*(t*l+η^3*b) by ring] at d
  unfold Tiny134 at d ⊢
  rwa [pow_succ' η 3,mul_div_mul_left _ _ ne] at d

theorem lift {q t a : K} (i : ℕ) (ne : η ≠ 0)
    (h : Reduces O (η^i * (t*q+a)) 0) :
    Tiny134 O (η^4) ((η*t)*(η^(i+3)*q)+η^4*(η^i*a)) := by
  unfold Tiny134
  convert h using 1
  rw [div_eq_iff (pow_ne_zero _ ne),pow_add]
  ring

theorem solve {t q a : K} {t₀ a₀ : ResidueField O} (ne : η ≠ 0)
    (nt : t₀≠0) (rt : Reduces O t t₀) (ra : Reduces O a a₀)
    (u : Tiny134 O (η^3) (t*q+η^3*a)) :
    Reduces O (q/η^3) (-a₀/t₀) := by
  unfold Tiny134 at u
  rw [add_div,mul_div_cancel_left₀ _ (pow_ne_zero _ ne)] at u
  have k := (u.sub ra).div rt nt
  rwa [add_sub_cancel_right,zero_sub,mul_div_assoc,mul_div_cancel_left₀ _ (rt.nonzero nt)] at k

end QSR.Integration.Ord.AxisField.Lower.FourthAT
