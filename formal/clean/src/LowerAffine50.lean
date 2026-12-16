import Assembly49

/-! Improving the derivative of an algebraic coefficient from mere field
membership to a polynomial of degree at most one in the fast velocity. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000

variable {F : Type} [Field F] [Algebra ℂ F] {E M : IntermediateField ℂ F}

def LinearSpeed (E : IntermediateField ℂ F) (v z : F) : Prop :=
  ∃ a b : F, a ∈ E ∧ b ∈ E ∧ z = a + b*v

variable {v z t : F} {d : Derivation ℂ F F}

theorem LinearSpeed.base (h : z ∈ E) : LinearSpeed E v z :=
  ⟨z,0,h,zero_mem _,by ring⟩

theorem LinearSpeed.speed (E : IntermediateField ℂ F) (v : F) : LinearSpeed E v v :=
  ⟨0,1,zero_mem _,one_mem _,by ring⟩

theorem LinearSpeed.add (p : LinearSpeed E v z) (q : LinearSpeed E v t) :
    LinearSpeed E v (z+t) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := p
  obtain ⟨c,l,hc,hl,rfl⟩ := q
  exact ⟨a+c,b+l,add_mem ha hc,add_mem hb hl,by ring⟩

theorem LinearSpeed.neg (p : LinearSpeed E v z) : LinearSpeed E v (-z) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := p
  exact ⟨-a,-b,neg_mem ha,neg_mem hb,by ring⟩

theorem LinearSpeed.left (ht : t ∈ E) (p : LinearSpeed E v z) :
    LinearSpeed E v (t*z) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := p
  exact ⟨t*a,t*b,mul_mem ht ha,mul_mem ht hb,by ring⟩

theorem linear_span {T : Set F} (lo : IntermediateField.adjoin ℂ T ≤ E)
    (src : ∀ t ∈ T, LinearSpeed E v (d t)) (hz : z ∈ IntermediateField.adjoin ℂ T) :
    LinearSpeed E v (d z) := by
  refine IntermediateField.adjoin_induction ℂ (p:=fun y _ => LinearSpeed E v (d y))
    src ?_ ?_ ?_ ?_ hz
  · intro c
    rw [Derivation.map_algebraMap]
    exact .base (zero_mem _)
  · intro x y _ _ dx dy
    rw [Derivation.map_add]
    exact dx.add dy
  · intro x h dx
    by_cases e : x = 0
    · rw [e,inv_zero,Derivation.map_zero]
      exact .base (zero_mem _)
    rw [← one_div,deriv_div d _ _ e,Derivation.map_one_eq_zero,zero_mul,one_mul,
      zero_sub,div_eq_mul_inv,mul_comm]
    exact .left (inv_mem (pow_mem (lo h) 2)) dx.neg
  · intro x y hx hy dx dy
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact (LinearSpeed.left (lo hx) dy).add (.left (lo hy) dx)

open Polynomial in
theorem linear_correction (hz : z ∈ E)
    (hd : ∀ t ∈ M, LinearSpeed E v (d t)) (p : M[X]) :
    LinearSpeed E v (d (aeval z p) - aeval z (derivative p) * d z) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,derivative_C,map_zero,zero_mul,sub_zero]
    exact hd _ a.2
  | add p q hp hq =>
    rw [map_add,Derivation.map_add,map_add,map_add,add_mul,add_sub_add_comm]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_add,
      map_mul (aeval z) _ Polynomial.X,map_mul (aeval z) (derivative _) Polynomial.X,
      aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    convert LinearSpeed.left hz ih using 1
    ring

open Polynomial in
theorem algebraic_linear (h : M ≤ E) (hz : z ∈ E)
    (hd : ∀ t ∈ M, LinearSpeed E v (d t)) (alg : IsAlgebraic M z) :
    LinearSpeed E v (d z) := by
  have ev := minpoly.aeval M z
  have nz := (minpoly.irreducible alg.isIntegral).separable.aeval_derivative_ne_zero ev
  have top := linear_correction hz hd (minpoly M z)
  rw [ev,Derivation.map_zero,zero_sub] at top
  have t := LinearSpeed.left (inv_mem (eval_in h hz (derivative (minpoly M z)))) top.neg
  rwa [neg_neg,← mul_assoc,inv_mul_cancel₀ nz,one_mul] at t

theorem LinearSpeed.derivative
    (coeffs : ∀ t ∈ E, LinearSpeed E v (d t)) (p : LinearSpeed E v z) :
    ∃ a b c l : F, a ∈ E ∧ b ∈ E ∧ c ∈ E ∧ l ∈ E ∧
      d z = a + b*v + c*v^2 + l*d v := by
  obtain ⟨x,y,hx,hy,rfl⟩ := p
  obtain ⟨a,b,ha,hb,da⟩ := coeffs _ hx
  obtain ⟨c,l,hc,hl,dc⟩ := coeffs _ hy
  refine ⟨a,b+c,l,y,ha,add_mem hb hc,hl,hy,?_⟩
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,da,dc]
  ring

end QSR.Integration.Ord.AxisField.Lower
