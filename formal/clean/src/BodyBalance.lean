import BodyParams

/-! Coefficient balances in the moving basis. The field equation determines
the magnetic series including the top layer. No inversion or truncation
of that layer is used. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged
variable {ι ι' : Type*}

def num (p : AtPoint) (w : Params ℝ ι') (l : Fin 5 → ℝ) (F V : Jets) :=
  conv scale (fluxI w l) V + p.spin F

structure Laws (p : AtPoint) (w : Params ℝ ι') (l : Fin 5 → ℝ) (F V B : Jets) : Prop where
  support : ∀ n, n ≤ 4 → ∀ j, n < j → B n j = 0
  field : ∀ n, n ≤ 4 → ∀ j, conv scale (mass w l) B n j = num p w l F V n j
  radialEq : ∀ n, 2 ≤ n → n ≤ 4 → ∀ j, j ≤ n →
    conv p.metric (num p w l F V) (radial F) n j =
    conv (· * ·) (mass w l) (radialTarget w) n j
  pairEq : ∀ n, 2 ≤ n → n ≤ 4 → ∀ j, j ≤ n →
    conv p.metric (num p w l F V) V n j =
    conv (· * ·) (mass w l) (strengthPair w) n j
  volumeEq : ∀ n, 1 ≤ n → n ≤ 3 → ∀ j, j ≤ n →
    conv dot V (conv cross (dX F) (dY F)) n j = mass w l n j
  curlEq : ∀ n, 1 ≤ n → n ≤ 3 → ∀ j, j ≤ n →
    conv p.metric (dX B) (dY F) n j - conv p.metric (dY B) (dX F) n j =
      curlTarget w n j

namespace AtPoint
variable (p : AtPoint)

theorem cancel {F G : Form} {a : ℝ} {n j : ℕ} (ha : a ≠ 0)
    (h : p.weight a F n j = p.weight a G n j) : F n j = G n j :=
  mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero j p.ρ_ne)) h

theorem cancel_vec {F G : Jets} {n j : ℕ}
    (h : p.lift 1 F n j = p.lift 1 G n j) : F n j = G n j := by
  let φ := fun z => scale (1/p.ρ^j) (p.back z)
  have e : p.lower 1 (p.lift 1 F) n j = p.lower 1 (p.lift 1 G) n j := congrArg φ h
  rwa [p.lower_lift 1 1 F (one_mul _),p.lower_lift 1 1 G (one_mul _)] at e

theorem det_factor : 1*(1/p.f)*(1/p.f*p.ρ)*p.σ = 1 := by
  have hf := p.hf.ne'
  rw [ρ]
  field_simp
  linear_combination p.f^2 * p.hs

end AtPoint

namespace Scaled
variable {p : AtPoint} {q : Params ℝ ι} {w : Params ℝ ι'} (z : Scaled p q w)
variable {l : Fin 5 → ℝ} {F G : ι → Jets} {s : ι} {X V B : Jets}

include z
theorem numerator (l : Fin 5 → ℝ)
    (fx : F s = p.lift (1/p.f) X) (av : arc q F s = p.lift 1 V) :
    totalNum q l F s = p.lift 1 (num p w (dividedForm p.ρ l) X V) := by
  unfold totalNum num
  rw [av,fx,← z.flux_eq l,p.conv_scale,one_mul,p.spin_lift q z.ruleA z.ruleB,p.lift_add]

theorem transfer (h : Balance q l F G)
    (fx : F s = p.lift (1/p.f) X) (av : arc q F s = p.lift 1 V) (gb : G s = p.lift 1 B) :
    Laws p w (dividedForm p.ρ l) X V B := by
  have N := z.numerator l fx av
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro n hn j hj
    have e := h.support s n hn j hj
    have e' : p.lower 1 (G s) = B := by rw [gb,p.lower_lift _ _ _ (one_mul _)]
    rw [← e',AtPoint.lower,e]
    simp [AtPoint.back,scale]
  · intro n hn j
    have e := h.field s n hn j
    rw [N,gb,← z.mass_eq l,p.conv_scale,one_mul] at e
    exact p.cancel_vec e
  · intro n hn hu j hj
    have e := h.radialEq s n hn hu j hj
    rw [N,fx,p.radial_lift,p.conv_dot,← z.mass_eq l,← z.gauge_eq,p.conv_weight,one_mul] at e
    exact p.cancel (one_div_ne_zero p.hf.ne') e
  · intro n hn hu j hj
    have e := h.pairEq s n hn hu j hj
    rw [N,av,p.conv_dot,← z.mass_eq l,← z.pair_eq,p.conv_weight,one_mul] at e
    exact p.cancel one_ne_zero e
  · intro n hn hu j hj
    have e := h.volumeEq s n hn hu j hj
    rw [av,fx,p.DX,p.DY,p.conv_volume,p.det_factor,← z.mass_eq l] at e
    exact p.cancel one_ne_zero e
  · intro n hn hu j hj
    have e := h.curlEq s n hn hu j hj
    have e₁ : 1*(1/p.f*p.ρ) = p.δ := by rw [p.delta_rho]; ring
    have e₂ : 1*p.ρ*(1/p.f) = p.δ := by rw [p.delta_rho]; ring
    rw [gb,fx,p.DX,p.DX,p.DY,p.DY,p.conv_dot,p.conv_dot,e₁,e₂,← z.curl_eq] at e
    have ne := mul_ne_zero p.delta_ne (pow_ne_zero j p.ρ_ne)
    apply mul_left_cancel₀ ne
    rw [mul_sub]
    exact e

theorem transport (h : Balance q l F G) (s : ι) :
    Laws p w (dividedForm p.ρ l) (p.lower p.f (F s))
      (p.lower 1 (arc q F s)) (p.lower 1 (G s)) :=
  z.transfer h (p.lift_lower _ _ _ (one_div_mul_cancel p.hf.ne')).symm
    (p.lift_lower _ _ _ (one_mul _)).symm (p.lift_lower _ _ _ (one_mul _)).symm

end Scaled
end QSR.Integration.Ord.Lead.Perm.Body
