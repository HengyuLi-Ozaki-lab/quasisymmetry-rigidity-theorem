import RegularW4d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {r t x z p U V T H μ ν A d : K} {σ : ℕ → K}

noncomputable def normalized (p A d : K) := p/((1+p)*(A*d))

theorem logweight (rates : Transport4c.Rates σ r) :
    D r (σ 9*σ 10) = -(σ 9*σ 10) := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  change σ 9*(r*δ (σ 10))+σ 10*(r*δ (σ 9))=_
  rw [rates.a]
  linear_combination σ 9*rates.d

theorem Field.third (h : Field r t x z p U V T H)
    (s : Regular r t x z p U V T H μ ν)
    (rate : D r (A*d) = -(A*d)) (na : A ≠ 0) (nd : d ≠ 0) (np : 1+p ≠ 0) :
    D r (normalized p A d) = t*(T-μ-ν)/((1+p)^2*(A*d)) := by
  have e : D r p + p*(1+p) = t*(T-μ-ν) := by
    rw [h.dp]
    linear_combination -s.prodM-s.prodN
  rw [←e,normalized,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,
    Derivation.leibniz (D r) (1+p) (A*d),rate,map_add,(deriv_num r).1]
  simp only [smul_eq_mul]
  field_simp [na,nd,np]
  ring

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {a : ResidueField O} {E : K}

theorem differentiate (clock : Transport4c.Clock O M r)
    (mode : ModeW4b O r 1 E) (me : E ∈ M)
    (mx : x ∈ M) (my : z ∈ M) (sy : Reduces O z a)
    (dy : Reduces O (D r z) 0)
    (eq : Reduces O (x/E) a) : Reduces O (D r x/E) a := by
  have tiny : Tiny134 O E (x-E*z) := by
    unfold Tiny134
    rw [sub_div,mul_div_cancel_left₀ _ mode.2]
    simpa only [sub_self] using eq.sub sy
  have k : Tiny134 O E (D r (x-E*z)) :=
    clock.small _ (sub_mem mx (mul_mem me my)) _ tiny
  have se : Reduces O (D r E/E) 1 := by
    have g := mode.1
    rw [Int.cast_one] at g
    exact g
  unfold Tiny134 at k
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,sub_div,add_div,
    mul_div_cancel_left₀ _ mode.2,mul_div_assoc] at k
  have j := k.add (dy.add (sy.mul se))
  rwa [sub_add_cancel,mul_one,zero_add,zero_add] at j

theorem allDerivatives (clock : Transport4c.Clock O M r)
    (mode : ModeW4b O r 1 E) (me : E ∈ M)
    (mx : x ∈ M) (my : z ∈ M) (sy : Reduces O z a)
    (dy : Reduces O (D r z) 0)
    (eq : Reduces O (D r x/E) a) (n : ℕ) : Reduces O ((D r)^[n+1] x/E) a := by
  have mem (k : ℕ) : (D r)^[k] x ∈ M := by
    induction k with
    | zero => exact mx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mul_mem clock.mr (clock.closed _ ih)
  induction n with
  | zero => exact eq
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact differentiate clock mode me (mem _) my sy dy ih

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

