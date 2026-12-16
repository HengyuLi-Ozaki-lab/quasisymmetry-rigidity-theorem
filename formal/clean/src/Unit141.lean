import Assembly140
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {s t x y : K}

theorem force_unit141 (co : ConstantsIn O)
    {w v y : ResidueField O} (ny : y ≠ 0)
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
           AlgebraicIndependent ℂ ![w,v])
    {i a l k : ℂ} (na : a ≠ 0)
    (ri : Reduces O (σ 0) (putConstant co i)) (ra : Reduces O (σ 2) (putConstant co a))
    (rl : Reduces O (σ 4) (putConstant co l)) (rk : Reduces O (σ 5) (putConstant co k))
    (ry : Reduces O (σ 10) y) (rw₀ : Reduces O (σ 11) w) :
    ∃ γ : ResidueField O, γ ≠ 0 ∧ Reduces O (force140 σ) γ := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have tw : Transcendental ℂ w := ind.transcendental 0
  have two := coef136 co 2
  have six := coef136 co 6
  norm_num at two six
  have e := (ra.mul ry).mul ((two.mul rw₀).add (ri.mul ((six.mul rl).sub (two.mul rk))))
  refine ⟨_,?_,e⟩
  refine mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr na) ny) ?_
  intro bad
  have eq : w = putConstant co (-(i*(3*l-k))) := by
    rw [map_neg,map_mul,map_sub,map_mul,map_ofNat]
    linear_combination (1/2)*bad
  rw [eq] at tw
  exact tw (isAlgebraic_algebraMap (A:=ResidueField O) (-(i*(3*l-k))))

end QSR.Integration.Ord.AxisField.Lower
