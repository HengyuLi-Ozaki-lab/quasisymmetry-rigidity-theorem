import JetsW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K}

theorem productFreeW4a {F : Type} [Field F] [Algebra ℂ F] {w v : F}
    (ind : AlgebraicIndependent ℂ ![w,v]) : Transcendental ℂ (w*v) := by
  have nw : w ≠ 0 := by
    intro h
    have tw : Transcendental ℂ w := ind.transcendental 0
    rw [h] at tw
    exact tw isAlgebraic_zero
  have free : AlgebraicIndependent ℂ ![w,w*v] := by
    apply Fiber.replace_pair ind
    let L := IntermediateField.adjoin ℂ (Set.range ![w,w*v])
    have mw : w ∈ L := IntermediateField.subset_adjoin ℂ _ ⟨0,rfl⟩
    have mt : w*v ∈ L := IntermediateField.subset_adjoin ℂ _ ⟨1,rfl⟩
    intro i
    fin_cases i
    · exact mw
    · have h := L.div_mem mt mw
      rw [mul_div_cancel_left₀ _ nw] at h
      exact h
  exact free.transcendental 1

def UnitsW4a (O : ValuationSubring K) (σ : ℕ → K) : Prop :=
  ∃ p x v : ResidueField O, p ≠ 0 ∧ x ≠ 0 ∧ v ≠ 0 ∧
    Reduces O (jetPW4a σ) p ∧ Reduces O (jetXW4a σ) x ∧ Reduces O (jetVW4a σ) v

theorem unitsW4a (co : ConstantsIn O)
    {w v y : ResidueField O} (ny : y ≠ 0)
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
           AlgebraicIndependent ℂ ![w,v])
    {i a l k : ℂ} (na : a ≠ 0) (ni : i ≠ 0)
    (ri : Reduces O (σ 0) (putConstant co i)) (ra : Reduces O (σ 2) (putConstant co a))
    (rl : Reduces O (σ 4) (putConstant co l)) (rk : Reduces O (σ 5) (putConstant co k))
    (ry : Reduces O (σ 10) y) (rw₀ : Reduces O (σ 11) w)
    (rel : (2*(putConstant co i*(-2*v)))*y = 1) :
    UnitsW4a O σ := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have tw : Transcendental ℂ w := ind.transcendental 0
  have two := coef136 co 2
  have six := coef136 co 6
  norm_num at two six
  have r := ra.mul ry
  have e := r.mul ((two.mul rw₀).add (ri.mul ((six.mul rl).sub (two.mul rk))))
  have nr : putConstant co a*y ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr na) ny
  refine ⟨_,_,_,?_,?_,?_,r.mul (r.add rw₀),(e.add ((six.mul r).mul rw₀)).neg,e.add (r.mul rw₀)⟩
  · refine mul_ne_zero nr ?_
    intro bad
    have eq : w*v = putConstant co (a/(4*i)) := by
      rw [map_div₀,map_mul,map_ofNat]
      apply (eq_div_iff (mul_ne_zero (by norm_num) ((map_ne_zero _).mpr ni))).mpr
      linear_combination 4*putConstant co i*v*bad + putConstant co a*rel
    have tp := productFreeW4a ind
    rw [eq] at tp
    exact tp (isAlgebraic_algebraMap (A:=ResidueField O) (a/(4*i)))
  · apply neg_ne_zero.mpr
    intro bad
    have bad' : 8*w+putConstant co i*(6*putConstant co l-2*putConstant co k)=0 := by
      apply (mul_eq_zero.mp (show (putConstant co a*y)*(8*w+putConstant co i*
        (6*putConstant co l-2*putConstant co k))=0 by linear_combination bad)).resolve_left nr
    have eq : w = putConstant co (-(i*(6*l-2*k))/8) := by
      rw [map_div₀,map_neg,map_mul,map_sub,map_mul,map_mul,map_ofNat,map_ofNat,map_ofNat]
      linear_combination (1/8)*bad'
    rw [eq] at tw
    exact tw (isAlgebraic_algebraMap (A:=ResidueField O) (-(i*(6*l-2*k))/8))
  · intro bad
    have bad' : 3*w+putConstant co i*(6*putConstant co l-2*putConstant co k)=0 := by
      apply (mul_eq_zero.mp (show (putConstant co a*y)*(3*w+putConstant co i*
        (6*putConstant co l-2*putConstant co k))=0 by linear_combination bad)).resolve_left nr
    have eq : w = putConstant co (-(i*(6*l-2*k))/3) := by
      rw [map_div₀,map_neg,map_mul,map_sub,map_mul,map_mul,map_ofNat,map_ofNat,map_ofNat]
      linear_combination (1/3)*bad'
    rw [eq] at tw
    exact tw (isAlgebraic_algebraMap (A:=ResidueField O) (-(i*(6*l-2*k))/3))

end QSR.Integration.Ord.AxisField.Lower
