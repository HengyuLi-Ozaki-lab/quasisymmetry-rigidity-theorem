import KernelW2e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 54000

variable {F : Type} [Field F]

variable {r p c q : F}

theorem rootsW2e [CharZero F] [IsAlgClosed F] (nr : r ≠ 0) (nn : 1+r≠0) :
    (∃ x y : F, r*(x^2+4*x+2)=2 ∧ r*(y^2+4*y+2)=2 ∧ x ≠ y) ∧
    (∃ x y : F, r*x^2+1=0 ∧ r*y^2+1=0 ∧ x ≠ y) := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (2*(1+r)/r) (n:=2) (by decide)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (-1/r) (n:=2) (by decide)
  have ku : u^2*r = 2*(1+r) := (eq_div_iff nr).mp hu
  have kv : v^2*r = -1 := (eq_div_iff nr).mp hv
  have nu : u ≠ 0 := by
    rintro e
    rw [e,zero_pow (by decide : 2≠0),zero_mul] at ku
    exact mul_ne_zero two_ne_zero nn ku.symm
  have nv : v ≠ 0 := by
    rintro e
    rw [e,zero_pow (by decide : 2≠0),zero_mul] at kv
    exact neg_ne_zero.mpr one_ne_zero kv.symm
  refine ⟨⟨u-2,-u-2,?_,?_,?_⟩,⟨v,-v,?_,?_,?_⟩⟩
  · linear_combination ku
  · linear_combination ku
  · intro e
    apply mul_ne_zero (two_ne_zero (α:=F)) nu
    linear_combination e
  · linear_combination kv
  · linear_combination kv
  · intro e
    apply mul_ne_zero (two_ne_zero (α:=F)) nv
    linear_combination e

theorem forcedW2e [CharZero F] [Algebra ℂ F]
    (tr : Transcendental ℂ r) (nr : r≠0) (nn : 1+r≠0)
    (h₀ : row0W2d r p c q = 0) (h₁ : row1W2d r p c q = 0)
    (h₂ : row2W2d r p c q = 0) (h₃ : row3W2d r p c q = 0)
    (hf : p+r*c ≠ 0) :
    let b := algebraMap F (AlgebraicClosure F) r
    Transcendental ℂ b ∧ excisedW2e b := by
  let φ := algebraMap F (AlgebraicClosure F)
  have j : Transcendental ℂ (φ r) := (transcendental_algebraMap_iff φ.injective).mpr tr
  have nr' : φ r ≠ 0 := (map_ne_zero φ).mpr nr
  have nn' : 1+φ r ≠ 0 := by simpa using (map_ne_zero φ).mpr nn
  have hf' : φ p+φ r*φ c ≠ 0 := by simpa using (map_ne_zero φ).mpr hf
  obtain ⟨⟨x,y,hx,hy,xy⟩,⟨u,t,hu,ht,ut⟩⟩ := rootsW2e nr' nn'
  refine ⟨j, collapseW2e (q:=φ q) ?_ hf' hx hy xy hu ht ut⟩
  apply evalW2e
  · rw [transfer0W2e,h₀,map_zero]
  · rw [transfer1W2e,h₁,map_zero]
  · rw [transfer2W2e,h₂,map_zero]
  · rw [transfer3W2e,h₃,map_zero]

end QSR.Integration.Ord.AxisField.Lower

