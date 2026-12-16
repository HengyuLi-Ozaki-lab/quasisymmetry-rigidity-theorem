import ExcludeAJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAM
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem close {x x₀ R z : K} {p v n r : ResidueField O}
    (l : Lin O ρ x x₀ v p) (rr : Reduces O (ρ*R) r)
    (lz : Reduces O z n) (eq : x₀=R*z) :
    Reduces O (ρ*x) (p+r*n) := by
  convert l.step.add (rr.mul lz) using 1
  linear_combination ρ*eq

theorem kill {x x₀ R z : K} {p v n r E : ResidueField O}
    (l : Lin O ρ x x₀ v p) (rr : Reduces O (ρ*R) r)
    (lz : Reduces O z n) (eq : x₀=R*z)
    (e : Reduces O (ρ*η) E) (re : Reduces O η 0) (ne : η≠0)
    (tiny : Tiny134 O (η^2) x) : p+r*n=0 := by
  have u := (e.mul re).mul tiny
  rw [mul_zero,mul_assoc ρ,←sq,mul_assoc ρ,mul_div_cancel₀ _ (pow_ne_zero 2 ne)] at u
  exact (close l rr lz eq).unique u

end QSR.Integration.Ord.AxisField.Lower.CrossAM
