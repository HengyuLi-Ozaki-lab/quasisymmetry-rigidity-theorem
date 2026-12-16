import QSR.TokamakCarlemanLimit
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Three-component absorption in the common scalar weighted estimate. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet MeasureTheory Finset Matrix Filter
open scoped ENNReal

/-- The five factors τ^(2-j) (1+H'') r^(j-4). The common positive e^H
is included in each input derivative and in the two sides of the equation. -/
def tokamakCarlemanWeight (τ curvature r : ℝ) (j : Fin 5) : ℝ :=
  ![τ^2*(1+curvature)/r^4, τ*(1+curvature)/r^3, (1+curvature)/r^2,
    (1+curvature)/(τ*r), (1+curvature)/τ^2] j

/-- On the active support, each lower coefficient costs at most one quarter
of its own derivative layer. The third-order condition has an extra τ. -/
theorem tokamak_carleman_weight_dominates {τ C r rStar h : ℝ} {K : Fin 4 → ℝ}
    (hτ : 1 ≤ τ) (hr : 0 < r) (cap : r ≤ rStar) (hh : 0 ≤ h)
    (hC : 0 ≤ C) (hK : ∀ j, 0 ≤ K j)
    (small : ∀ j : Fin 3, 4*C*K j.castSucc * rStar^(4-j.val) ≤ 1)
    (third : 4*C*K 3*τ*r ≤ 1+h) (j : Fin 4) :
    4*C*K j ≤ tokamakCarlemanWeight τ h r j.castSucc := by
  have ht : 0 < τ := by linarith
  have shrink (i : Fin 3) : 4*C*K i.castSucc*r^(4-i.val) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le cap _)
      (mul_nonneg (mul_nonneg (by norm_num) hC) (hK _))).trans (small i)
  fin_cases j
  · change 4*C*K 0 ≤ τ^2*(1+h)/r^4
    apply (le_div_iff₀ (pow_pos hr _)).mpr
    calc
      _ ≤ 1 := shrink 0
      _ ≤ _ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hτ) (by linarith)
  · change 4*C*K 1 ≤ τ*(1+h)/r^3
    apply (le_div_iff₀ (pow_pos hr _)).mpr
    exact (shrink 1).trans (one_le_mul_of_one_le_of_one_le hτ (by linarith))
  · change 4*C*K 2 ≤ (1+h)/r^2
    apply (le_div_iff₀ (pow_pos hr _)).mpr
    exact (shrink 2).trans (by linarith)
  · change 4*C*K 3 ≤ (1+h)/(τ*r)
    apply (le_div_iff₀ (mul_pos ht hr)).mpr
    simpa only [mul_assoc] using third

/-- At any fixed positive radius a linear weight (H''=0) fails to dominate
a nonzero third-order coefficient for arbitrarily large τ. -/
theorem tokamak_linear_weight_third_failure {C k r : ℝ} (hC : 0 < C) (hk : 0 < k) (hr : 0 < r)
    (M : ℝ) : ∃ τ ≥ M, 1 ≤ τ ∧ tokamakCarlemanWeight τ 0 r 3 < 4*C*k := by
  let a := 4*C*k*r
  have ha : 0 < a := by dsimp [a]; positivity
  let τ := max (max 1 M) (a⁻¹+1)
  have big : 1 ≤ τ := (le_max_left 1 M).trans (le_max_left _ _)
  have ht : 0 < τ := zero_lt_one.trans_le big
  refine ⟨τ,(le_max_right 1 M).trans (le_max_left _ _),big,?_⟩
  change (1+0)/(τ*r) < 4*C*k
  rw [add_zero,div_lt_iff₀ (mul_pos ht hr)]
  have gain : a⁻¹ < τ := (lt_add_one _).trans_le (le_max_right _ _)
  have step := mul_lt_mul_of_pos_right gain ha
  rw [inv_mul_cancel₀ ha.ne'] at step
  dsimp only [a] at step
  linarith

/-- Finite summation of a common component estimate, with fully coupled signed
lower terms. Column sums control the norm on component triples. -/
private theorem component_absorb {E : Type} [SeminormedAddCommGroup E]
    (principal residual : Fin 3 → E) (low : Fin 3 → Fin 3 → Fin 4 → E)
    (base : Fin 3 → Fin 4 → ℝ) (layers : Fin 3 → Fin 5 → ℝ)
    (coeff : Fin 3 → Fin 3 → Fin 4 → ℝ) (K : Fin 4 → ℝ) {C : ℝ} (hC : 0 < C)
    (eqn : ∀ i, principal i = residual i + ∑ k, ∑ j, low i k j)
    (scalar : ∀ i, ∑ j, layers i j ≤ C*‖principal i‖)
    (bounded : ∀ i k j, ‖low i k j‖ ≤ coeff i k j * base k j)
    (col : ∀ k j, ∑ i, coeff i k j ≤ K j) (b0 : ∀ k j, 0 ≤ base k j)
    (last : ∀ k, 0 ≤ layers k (Fin.last 4))
    (cost : ∀ k j, 4*C*K j * base k j ≤ layers k j.castSucc) :
    (∑ i, ∑ j, layers i j) ≤ (4/3:ℝ)*C*∑ i, ‖residual i‖ := by
  have each (i : Fin 3) : ‖principal i‖ ≤ ‖residual i‖ + ∑ k, ∑ j, coeff i k j * base k j := by
    rw [eqn i]
    apply (norm_add_le ..).trans (add_le_add_left _ _)
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun k _ => (norm_sum_le ..).trans
      (Finset.sum_le_sum fun j _ => bounded i k j))
  have reorder : (∑ i, ∑ k, ∑ j, coeff i k j * base k j) = ∑ k, ∑ j, (∑ i, coeff i k j) * base k j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  have total : ∑ i, ‖principal i‖ ≤ (∑ i, ‖residual i‖) + ∑ k, ∑ j, K j * base k j := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
    rw [Finset.sum_add_distrib,reorder] at h
    exact h.trans (add_le_add_left (Finset.sum_le_sum fun k _ => Finset.sum_le_sum
      fun j _ => mul_le_mul_of_nonneg_right (col k j) (b0 k j)) _)
  have ctl : (4*C)*(∑ k, ∑ j, K j * base k j) ≤ ∑ k, ∑ j, layers k j := by
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [Fin.sum_univ_castSucc (fun j => layers k j)]
    apply le_trans _ (le_add_of_nonneg_right (last k))
    apply Finset.sum_le_sum
    intro j _
    simpa only [mul_assoc] using cost k j
  have all := Finset.sum_le_sum (s := Finset.univ) (fun i _ => scalar i)
  rw [← Finset.mul_sum] at all
  have bnd := all.trans (mul_le_mul_of_nonneg_left total hC.le)
  linarith

/-- The scalar Carleman estimate is an explicit hypothesis on each weighted
principal component. All quantities here live in actual L² of the supplied
measure on physical space (including restricted three-dimensional Lebesgue
volume). Bounds on the signed couplings and the weights are pointwise a.e.;
no vector estimate, absorption result or unique continuation is presupposed. -/
theorem tokamak_carleman_three_component_absorption {μ : Measure V} {C τ rStar : ℝ}
    (hC : 0 < C) (hτ : 1 ≤ τ) (radius curvature : V → ℝ)
    (K : Fin 4 → ℝ) (hK : ∀ j, 0 ≤ K j) (coeff : Fin 3 → Fin 3 → Fin 4 → ℝ)
    (col : ∀ k j, ∑ i, coeff i k j ≤ K j)
    (small : ∀ j : Fin 3, 4*C*K j.castSucc*rStar^(4-j.val) ≤ 1)
    (principal residual : Fin 3 → Lp ℝ 2 μ) (low : Fin 3 → Fin 3 → Fin 4 → Lp ℝ 2 μ)
    (raw weighted : Fin 3 → Fin 5 → Lp ℝ 2 μ)
    (eqn : ∀ i, principal i = residual i + ∑ k, ∑ j, low i k j)
    (scalar : ∀ i, ∑ j, ‖weighted i j‖ ≤ C*‖principal i‖)
    (realize : ∀ k j, ∀ᵐ x ∂μ, weighted k j x = tokamakCarlemanWeight τ (curvature x) (radius x) j * raw k j x)
    (bounded : ∀ i k j, ∀ᵐ x ∂μ, |low i k j x| ≤ coeff i k j * |raw k j.castSucc x|)
    (geometry : ∀ k (j : Fin 4), ∀ᵐ x ∂μ, raw k j.castSucc x ≠ 0 →
      0 < radius x ∧ radius x ≤ rStar ∧ 0 ≤ curvature x ∧ 4*C*K 3*τ*radius x ≤ 1+curvature x) :
    (∑ i, ∑ j, ‖weighted i j‖) ≤ (4/3:ℝ)*C*∑ i, ‖residual i‖ := by
  apply component_absorb principal residual low (fun k j => ‖raw k j.castSucc‖) (fun k j => ‖weighted k j‖)
    coeff K hC eqn scalar (fun i k j => Lp.norm_le_mul_norm_of_ae_le_mul (bounded i k j)) col
    (fun _ _ => norm_nonneg _) (fun _ => norm_nonneg _)
  intro k j
  have a : 0 ≤ 4*C*K j := mul_nonneg (mul_nonneg (by norm_num) hC.le) (hK j)
  let v := raw k j.castSucc
  let z := weighted k j.castSucc
  have compare : ‖(4*C*K j) • v‖ ≤ ‖z‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_smul (4*C*K j) v,realize k j.castSucc,geometry k j] with x sx zx gx
    rw [sx]
    change |(4*C*K j)*v x| ≤ |weighted k j.castSucc x|
    rw [zx,abs_mul,abs_of_nonneg a,abs_mul]
    by_cases hv : v x = 0
    · change 4*C*K j * |v x| ≤ _ * |v x|
      rw [hv,abs_zero,mul_zero,mul_zero]
    obtain ⟨hr,cap,hh,third⟩ := gx hv
    exact mul_le_mul_of_nonneg_right ((tokamak_carleman_weight_dominates hτ hr cap hh hC.le hK small third j).trans
      (le_abs_self _)) (abs_nonneg _)
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg a] using compare

/-- Scalar derivative magnitude including the common exponential weight. -/
def tokamakCarlemanDerivative (H f : Scalar) (j : Fin 5) (x : V) : ℝ :=
  Real.exp (H x) * ‖iteratedFDeriv ℝ j.val f x‖

def tokamakCarlemanLayer (τ : ℝ) (H curvature radius f : Scalar) (j : Fin 5) (x : V) : ℝ :=
  tokamakCarlemanWeight τ (curvature x) (radius x) j * tokamakCarlemanDerivative H f j x

def tokamakCarlemanPrincipal (P : Scalar → Scalar) (H f : Scalar) (x : V) : ℝ :=
  Real.exp (H x) * P f x

def tokamakLogWeight (profile : ℝ → ℝ) (radius : Scalar) (x : V) : ℝ :=
  profile (-Real.log (radius x))

/-- Function-and-operator realization: three genuine scalar test components
of the same admissible class and one scalar operator P. All finite L²
requirements are explicit before conversion of the extended norms to real
numbers. The residual is precisely weighted principal minus signed couplings. -/
theorem tokamak_physical_carleman_absorption {μ : Measure V} {C τ rStar : ℝ}
    (hC : 0 < C) (hτ : 1 ≤ τ) (P : Scalar → Scalar) (admissible : Set Scalar)
    (profile : ℝ → ℝ) (radius : Scalar) (test : Fin 3 → Scalar) (valid : ∀ i, test i ∈ admissible)
    (K : Fin 4 → ℝ) (hK : ∀ j, 0 ≤ K j) (coeff : Fin 3 → Fin 3 → Fin 4 → ℝ)
    (col : ∀ k j, ∑ i, coeff i k j ≤ K j)
    (small : ∀ j : Fin 3, 4*C*K j.castSucc*rStar^(4-j.val) ≤ 1)
    (hp : ∀ i, MemLp (tokamakCarlemanPrincipal P (tokamakLogWeight profile radius) (test i)) 2 μ)
    (hd : ∀ k j, MemLp (tokamakCarlemanDerivative (tokamakLogWeight profile radius) (test k) j) 2 μ)
    (hw : ∀ k j, MemLp (tokamakCarlemanLayer τ (tokamakLogWeight profile radius) (tokamakLogWeight (deriv (deriv profile)) radius) radius (test k) j) 2 μ)
    (low : Fin 3 → Fin 3 → Fin 4 → Lp ℝ 2 μ)
    (scalar : ∀ f ∈ admissible,
      (∑ j, (eLpNorm (tokamakCarlemanLayer τ (tokamakLogWeight profile radius) (tokamakLogWeight (deriv (deriv profile)) radius) radius f j) 2 μ).toReal) ≤
        C*(eLpNorm (tokamakCarlemanPrincipal P (tokamakLogWeight profile radius) f) 2 μ).toReal)
    (bounded : ∀ i k j, ∀ᵐ x ∂μ, |low i k j x| ≤ coeff i k j * |tokamakCarlemanDerivative (tokamakLogWeight profile radius) (test k) j.castSucc x|)
    (geometry : ∀ k (j : Fin 4), ∀ᵐ x ∂μ, tokamakCarlemanDerivative (tokamakLogWeight profile radius) (test k) j.castSucc x ≠ 0 →
      0 < radius x ∧ radius x ≤ rStar ∧ 0 ≤ tokamakLogWeight (deriv (deriv profile)) radius x ∧
        4*C*K 3*τ*radius x ≤ 1+tokamakLogWeight (deriv (deriv profile)) radius x) :
    (∑ i, ∑ j, (eLpNorm (tokamakCarlemanLayer τ (tokamakLogWeight profile radius) (tokamakLogWeight (deriv (deriv profile)) radius) radius (test i) j) 2 μ).toReal) ≤
      (4/3:ℝ)*C*∑ i, ‖(hp i).toLp _ - ∑ k, ∑ j, low i k j‖ := by
  let curvature := tokamakLogWeight (deriv (deriv profile)) radius
  let p := fun i => (hp i).toLp _
  let d := fun k j => (hd k j).toLp _
  let w := fun k j => (hw k j).toLp _
  let res := fun i => p i - ∑ k, ∑ j, low i k j
  have sc (i : Fin 3) : ∑ j, ‖w i j‖ ≤ C*‖p i‖ := by
    simpa only [w,p,Lp.norm_toLp] using scalar (test i) (valid i)
  have z (k : Fin 3) (j : Fin 5) : ∀ᵐ x ∂μ, w k j x = tokamakCarlemanWeight τ (curvature x) (radius x) j * d k j x := by
    filter_upwards [(hw k j).coeFn_toLp,(hd k j).coeFn_toLp] with x ew ed
    exact ew.trans (congrArg (fun a : ℝ => tokamakCarlemanWeight τ (curvature x) (radius x) j * a) ed.symm)
  have b (i k : Fin 3) (j : Fin 4) : ∀ᵐ x ∂μ, |low i k j x| ≤ coeff i k j * |d k j.castSucc x| := by
    filter_upwards [(hd k j.castSucc).coeFn_toLp,bounded i k j] with x e h
    simpa only [d,e] using h
  have g (k : Fin 3) (j : Fin 4) : ∀ᵐ x ∂μ, d k j.castSucc x ≠ 0 →
      0 < radius x ∧ radius x ≤ rStar ∧ 0 ≤ curvature x ∧ 4*C*K 3*τ*radius x ≤ 1+curvature x := by
    filter_upwards [(hd k j.castSucc).coeFn_toLp,geometry k j] with x e h
    simpa only [d,e] using h
  have result := tokamak_carleman_three_component_absorption hC hτ radius curvature K hK coeff col small p res low d w
    (fun i => (sub_add_cancel (p i) _).symm) sc z b g
  simpa only [w,p,res,Lp.norm_toLp] using result

#print axioms tokamak_carleman_weight_dominates
#print axioms tokamak_linear_weight_third_failure
#print axioms tokamak_carleman_three_component_absorption
#print axioms tokamak_physical_carleman_absorption
end QSR.Target
