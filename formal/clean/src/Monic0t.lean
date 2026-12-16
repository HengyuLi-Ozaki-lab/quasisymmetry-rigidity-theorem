import Read0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0t
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}


theorem monic {R h₁ h₂ h₃ : K} {q₁ q₂ q₃ : ResidueField O}
    (a : Reduces O h₁ q₁) (b : Reduces O h₂ q₂) (c : Reduces O h₃ q₃)
    (e : R^3 + R^2*h₁ + R*h₂ + h₃=0) :
    ∃ r, Reduces O R r ∧ r^3 + r^2*q₁ + r*q₂ + q₃=0 := by
  have mem : R∈O := by
    by_contra out
    obtain ⟨p,one,_,sm⟩ := pole_inverse out
    have sp : Reduces O (p:K) 0 := ⟨p,rfl,sm⟩
    have lim := (((Reduces.one O).add (sp.mul a)).add ((sp.pow 2).mul b)).add ((sp.pow 3).mul c)
    have g : 1+(p:K)*h₁+(p:K)^2*h₂+(p:K)^3*h₃=0 := by
      have eq : (p:K)=R⁻¹ := eq_inv_of_mul_eq_one_left one
      have nz : R ≠ 0 := fun z => out (z.symm ▸ O.zero_mem)
      rw [eq]
      field_simp
      <;> linear_combination R^3*e
    rw [g,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
      zero_mul,zero_mul,zero_mul,add_zero,add_zero,add_zero] at lim
    exact one_ne_zero (lim.unique (Reduces.zero O))
  let rd := Reduces.self (⟨_,mem⟩:O)
  have rel := ((((rd.pow 3).add ((rd.pow 2).mul a)).add (rd.mul b)).add c)
  rw [e] at rel
  exact ⟨_,rd,rel.unique (Reduces.zero O)⟩

theorem normEq {L : Type} [Field L] (A u R h₁ h₂ h₃ : L) (hu : u≠0)
    (eq : A^3+u*A^2*h₁+u^2*A*h₂+u^3*h₃=0) (hz : R = A/u) :
    R^3+R^2*h₁+R*h₂+h₃=0 := by
  subst R
  field_simp
  <;> linear_combination u^3*eq

end QSR.Integration.Ord.AxisField.Lower.Time0t

