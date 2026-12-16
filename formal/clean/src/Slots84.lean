import Mono84
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ γ : K} {l j D : ℕ}

def Duo84 (O : ValuationSubring K) (τ γ : K) (l j i : ℕ) : Prop :=
  let x := γ^band84 l (17+i) * τ^i * hz83 h i
  let y := γ^band84 l (17+i) * τ^i * vt83 h i
  x ∈ O ∧ y ∈ O ∧ ((j=l+1 ∧ i=l) → Reduces O x 0 ∧ Reduces O y 0)

theorem slot84_mul {x c : K} (cm : c ∈ O) (hm : x ∈ O) {P : Prop}
    (s : P → Reduces O x 0) : c*x ∈ O ∧ (P → Reduces O (c*x) 0) := by
  refine ⟨O.toSubring.mul_mem cm hm,fun a => ?_⟩
  have v := (Reduces.self (⟨_,cm⟩ : O)).mul (s a)
  rw [mul_zero] at v
  exact v

theorem cap84 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : W h ∈ O) (hu : U h ∈ O)
    (hl : 2 ≤ l) (lh : l ≤ 4)
    (duo : ∀ i, i≤l+1 → Duo84 h O τ γ l j i) (sy : Reduces O (vt83 h 0) 0) :
    Cap84 O l j (k h)⁻¹ (beta83 h) τ γ (symbol55 h r) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have a : realInclusion m.a ≠ 0 := (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have ia : (realInclusion m.a)⁻¹ ∈ O := by
    change (algebraMap ℂ K (m.a:ℂ))⁻¹ ∈ O
    rw [← map_inv₀]; exact co _
  have ca : (2*realInclusion m.a)⁻¹ ∈ O := by
    change (2*algebraMap ℂ K (m.a:ℂ))⁻¹ ∈ O
    have t := co ((2*(m.a:ℂ))⁻¹)
    rwa [map_inv₀,map_mul,map_ofNat] at t
  have hor (n : ℕ) (hn : n ≤ 5) (bd : n≤l+1) :
      let x := (k h)⁻¹ ^ 3 * beta83 h ^ 1 * τ^n * γ^band84 l (17+n) * δ^[n+1] (k h)
      x ∈ O ∧ (tiny84 l j (17+n) = true → Reduces O x 0) := by
    have eq : (k h)⁻¹ ^ 3 * beta83 h ^ 1 * τ^n * γ^band84 l (17+n) * δ^[n+1] (k h) =
        (2*realInclusion m.a)⁻¹ * (γ^band84 l (17+n) * τ^n * hz83 h n) := by
      let c := 2*realInclusion m.a
      have cn : c ≠ 0 := mul_ne_zero (by norm_num) a
      have be : (k h)⁻¹^2*beta83 h = eps83 h := mul_div_cancel₀ _ (pow_ne_zero _ (inv_ne_zero kn))
      unfold hz83
      rw [← be]
      change _ = c⁻¹ * (γ^band84 l (17+n) * τ^n * (c*((k h)⁻¹^2*beta83 h)*(k h)⁻¹*δ^[n+1] (k h)))
      conv_rhs =>
        rw [show γ^band84 l (17+n) * τ^n * (c*((k h)⁻¹^2*beta83 h)*(k h)⁻¹*δ^[n+1] (k h)) =
          c * ((k h)⁻¹^3 * beta83 h ^ 1 * τ^n * γ^band84 l (17+n) * δ^[n+1] (k h)) by ring,← mul_assoc,inv_mul_cancel₀ cn,one_mul]
    dsimp only
    rw [eq]
    apply slot84_mul ca (duo n bd).1
    intro mark
    simp only [tiny84,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at mark
    have sp : speed77 (17+n) = n := by interval_cases n <;> rfl
    exact ((duo n bd).2.2 (by omega)).1
  have ver (n : ℕ) (hn : n ≤ 5) (bd : n≤l+1) :
      let y := (k h)⁻¹ ^ 0 * beta83 h ^ 1 * τ^n * γ^band84 l (23+n) * δ^[n+1] (Third.j h)
      y ∈ O ∧ (tiny84 l j (23+n) = true → Reduces O y 0) := by
    have sp : speed77 (23+n) = n := by interval_cases n <;> rfl
    have sk : speed77 (17+n) = n := by interval_cases n <;> rfl
    have eq : (k h)⁻¹ ^ 0 * beta83 h ^ 1 * τ^n * γ^band84 l (23+n) * δ^[n+1] (Third.j h) =
        (realInclusion m.a)⁻¹ * (γ^band84 l (17+n) * τ^n * vt83 h n) := by
      have rate : realInclusion m.a * δ^[n+1] (Third.j h) = δ^[n+1] (W h) := scaled_rates68 h (n+1)
      simp only [band84,sk,sp,vt83,← rate]
      split_ifs <;> field_simp <;> ring
    dsimp only
    rw [eq]
    apply slot84_mul ia (duo n bd).2.1
    intro mark
    simp only [tiny84,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at mark
    rcases mark with e|e
    · have z : n=0 := by omega
      subst n
      rw [band84,sk,if_neg (by omega),pow_zero,pow_zero,one_mul,one_mul]
      exact sy
    · exact ((duo n bd).2.2 (by omega)).2
  intro i hi lim
  by_cases mid : 17 ≤ i ∧ i ≤ 28
  · obtain ⟨lo,up⟩ := mid
    interval_cases i
    · exact hor 0 (by decide) lim
    · exact hor 1 (by decide) lim
    · exact hor 2 (by decide) lim
    · exact hor 3 (by decide) lim
    · exact hor 4 (by decide) lim
    · exact hor 5 (by decide) lim
    · exact ver 0 (by decide) lim
    · exact ver 1 (by decide) lim
    · exact ver 2 (by decide) lim
    · exact ver 3 (by decide) lim
    · exact ver 4 (by decide) lim
    · exact ver 5 (by decide) lim
  · have off : i ≠ 34 ∧ i ≠ 35 := by
      constructor
      · intro e;subst i;change 6 ≤ l+1 at lim;omega
      · intro e;subst i;change 6 ≤ l+1 at lim;omega
    have a0 : mark77 i = false := by
      simp only [mark77,Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne]
      omega
    have b0 : tag84 i = 0 := by
      unfold tag84;rw [if_neg]
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      omega
    have c0 : speed70 i = 0 := by unfold speed70;split_ifs <;> omega
    have v0 : speed77 i = 0 := by rw [speed77,if_neg (by simp [a0]),c0]
    have g0 : band84 l i = 0 := by rw [band84,v0,if_neg (by omega)]
    have mark : tiny84 l j i ≠ true := by
      intro t0
      simp only [tiny84,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,v0] at t0
      omega
    have mem := slots70 h r co st g hw hu i hi
    rw [c0,pow_zero,mul_one] at mem
    dsimp only
    rw [wt77,if_neg (by simp [a0]),b0,v0,g0,pow_zero,pow_zero,pow_zero,mul_one,mul_one,mul_one]
    exact ⟨mem,fun e => (mark e).elim⟩

end QSR.Integration.Ord.AxisField.Lower
