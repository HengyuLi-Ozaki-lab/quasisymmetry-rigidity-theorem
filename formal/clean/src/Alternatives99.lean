import Assembly98
/-! The two non-algebraic motions are tested on the same pole by
exhibiting a nonconstant argument and its putative exponential.
Every differential identity uses actual representatives via Pair74. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem alternatives99 (h : Ready u m) {O : ValuationSubring K} {η : K}
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    {w x d t B P G : ResidueField O}
    (tw : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
          Transcendental ℂ w)
    (dw : Pair74 h O η 1 w 0) (dx : Pair74 h O η 1 x (x*d))
    (nx : x ≠ 0) (nd : d ≠ 0)
    (dt : Pair74 h O η 1 t (d*(-(1+t)*B+t*G)))
    (db : Pair74 h O η 1 B (d*(-(1+t+2*P)*B)))
    (dg : Pair74 h O η 1 G (d*(-(P+t)*G)))
    (alg : B = 1+P+t+G)
    (e : P*(2*B+G*t+2*t*(t+1))=0) (f : G*P*(B+t)=0) :
    (B=0 ∧ t= -1-G ∧ P=0) ∨ (B=0 ∧ t=0 ∧ P= -1-G) ∨
      (B= -t ∧ G= -2*t ∧ G ≠ 0 ∧ P= -1) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have one : Pair74 h O η 1 1 0 := by
    simpa only [map_one] using (Pair74.cst (h:=h) (η:=η) co 1)
  by_cases hp : P = 0
  · subst P
    have hb : B=0 := by
      by_contra nb
      have arg : Pair74 h O η 1 ((1+G)/B) d := by
        convert divPair79 (one.add dg) db nb using 1
        apply (eq_div_iff (pow_ne_zero _ nb)).mpr
        linear_combination d*B*alg
      rw [mul_comm x d] at dx
      exact noexp79 h rank co st g tw dw arg dx nd nx
    exact .inl ⟨hb,by linear_combination hb - alg,rfl⟩
  have eq := (mul_eq_zero.mp e).resolve_left hp
  by_cases ht : t=0
  · subst t
    have hb : B=0 := by linear_combination eq/2
    exact .inr (.inl ⟨hb,rfl,by linear_combination hb - alg⟩)
  by_cases hg : G=0
  · subst G
    have hb : B = -t*(1+t) := by linear_combination eq/2
    have hn : 1+t ≠ 0 := by
      intro zero
      have bz : B=0 := by rw [hb,zero,mul_zero]
      apply hp
      linear_combination bz - zero - alg
    have motion : Pair74 h O η 1 t (d*t*(1+t)^2) := by
      rw [hb] at dt
      convert dt using 1
      ring
    have arg : Pair74 h O η 1 (t/(1+t)) (d*t) := by
      convert divPair79 motion (one.add motion) hn using 1
      apply (eq_div_iff (pow_ne_zero _ hn)).mpr
      ring
    have exp : Pair74 h O η 1 (t/(1+t)/x) (d*t*(t/(1+t)/x)) := by
      convert divPair79 arg dx nx using 1
      apply (eq_div_iff (pow_ne_zero _ nx)).mpr
      field_simp [nx,hn]
      ring
    exact (noexp79 h rank co st g tw dw arg exp (mul_ne_zero nd ht)
      (div_ne_zero (div_ne_zero ht hn) nx)).elim
  have b := (mul_eq_zero.mp f).resolve_left (mul_ne_zero hg hp)
  have c : G+2*t=0 := by
    apply mul_left_injective₀ ht
    linear_combination eq - 2*b
  exact .inr (.inr ⟨by linear_combination b,by linear_combination c,hg,
    by linear_combination b - alg - c⟩)

end QSR.Integration.Ord.AxisField.Lower
