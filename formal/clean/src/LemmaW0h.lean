import JointCases145
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 90000000
set_option maxRecDepth 74000

open Polynomial

theorem peel0h (a : ℝ) (p : Polynomial ℂ)
    (h : Polynomial.C (a:ℂ) + Polynomial.X*p = 0) : a=0 ∧ p=0 := by
  have z := congrArg (Polynomial.eval 0) h
  simp only [eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero,eval_zero] at z
  rw [z,map_zero,zero_add] at h
  exact ⟨Complex.ofReal_eq_zero.mp z,(mul_eq_zero.mp h).resolve_left X_ne_zero⟩

theorem hcoeff0h (x : K) (tr : Transcendental ℂ x)
    (a b c d e f g i j k l m : ℝ) :
    let R := realInclusion
    R a + x*(R b+x*(R c+x*(R d+x*(R e+x*(R f+x*(R g+x*(R i+x*(R j+x*(R k+x*(R l+x*R m))))))))))=0 →
    m=0 ∧ a=0 ∧ l=0 ∧ b=0 ∧ c=0 ∧ k=0 := by
  intro R eq
  let C' := fun y : ℝ => Polynomial.C (y:ℂ)
  have h : C' a + Polynomial.X*(C' b+Polynomial.X*(C' c+Polynomial.X*(C' d+Polynomial.X*(C' e+Polynomial.X*(C' f+Polynomial.X*(C' g+Polynomial.X*(C' i+Polynomial.X*(C' j+Polynomial.X*(C' k+Polynomial.X*(C' l+Polynomial.X*C' m))))))))))=0 := by
    apply transcendental_iff.mp tr
    simp only [C',map_add,map_mul,aeval_C,aeval_X]
    exact eq
  obtain ⟨za,h⟩ := peel0h _ _ h
  obtain ⟨zb,h⟩ := peel0h _ _ h
  obtain ⟨zc,h⟩ := peel0h _ _ h
  obtain ⟨_,h⟩ := peel0h _ _ h
  obtain ⟨_,h⟩ := peel0h _ _ h
  obtain ⟨_,h⟩ := peel0h _ _ h
  obtain ⟨_,h⟩ := peel0h _ _ h
  obtain ⟨_,h⟩ := peel0h _ _ h
  obtain ⟨_,h⟩ := peel0h _ _ h
  obtain ⟨zk,h⟩ := peel0h _ _ h
  obtain ⟨zl,h⟩ := peel0h _ _ h
  exact ⟨Complex.ofReal_eq_zero.mp (Polynomial.C_eq_zero.mp h),za,zl,zb,zc,zk⟩

theorem realPair0h {x w : K} (rx : conjugateK x=x) (rw' : conjugateK w=w)
    (c : ℝ) (eq : x^2+w^2+realInclusion c=0) : c ≤ 0 := by
  obtain ⟨a,b,hb,hx⟩ := fractions x
  obtain ⟨u,v,hv,hw⟩ := fractions w
  obtain ⟨s,_,ne⟩ := arc_ne (mul_ne_zero hb hv) isOpen_univ Set.univ_nonempty
  have nb : value s b ≠ 0 := left_ne_zero_of_mul (show value s b * value s v ≠ 0 from ne)
  have nv : value s v ≠ 0 := right_ne_zero_of_mul (show value s b * value s v ≠ 0 from ne)
  have aux (a b : R) (hb : b≠0) (nb : value s b ≠ 0)
      (q : conjugateK (inc a/inc b) = inc a/inc b) :
      ∃ y : ℝ, value s a/value s b=(y:ℂ) := by
    rw [map_div₀,conjugateK_inc,conjugateK_inc] at q
    have cn : inc (conjugateR b)≠0 := by rw [←conjugateK_inc]; exact (_root_.map_ne_zero _).mpr (inc_ne hb)
    rw [div_eq_div_iff cn (inc_ne hb),←map_mul,←map_mul] at q
    have p := congrArg (value s) (inc_injective q)
    rw [map_mul,map_mul] at p
    apply Complex.conj_eq_iff_real.mp
    rw [map_div₀,div_eq_div_iff ((_root_.map_ne_zero _).mpr nb) nb]
    exact p
  rw [←hx] at rx
  rw [←hw] at rw'
  obtain ⟨i,hi⟩ := aux a b hb nb rx
  obtain ⟨j,hj⟩ := aux u v hv nv rw'
  rw [←hx,←hw] at eq
  have zz : a^2*v^2+u^2*b^2+algebraMap ℂ R (c:ℂ)*b^2*v^2=0 := by
    apply inc_injective
    simp only [map_mul,map_add,map_pow,map_zero,inc.commutes]
    field_simp [inc_ne hb,inc_ne hv] at eq
    change _+_+realInclusion c*_^2*_^2=0
    linear_combination eq
  have p := congrArg (value s) zz
  simp only [map_add,map_mul,map_pow,map_zero,AlgHom.commutes] at p
  have re : i^2+j^2+c=0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_zero,←hi,←hj]
    field_simp [nb,nv]
    linear_combination (norm := ring1!) p
  nlinarith [sq_nonneg i,sq_nonneg j]

end QSR.Integration.Ord.AxisField.Lower
