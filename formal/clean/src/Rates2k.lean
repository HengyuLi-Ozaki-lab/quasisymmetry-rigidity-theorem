import Common2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 110000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η x y b ρ : K}
variable {X₀ p w t : ResidueField O}

theorem ratesAJ2k (co : ConstantsIn O) {s : ℂ} (r : Remaining)
    (nt : t≠0) (dt : Pair74 h O η 1 t (t*(2-p))) :
    Pair74 h O η 1 (putConstant co s/t^2) (2*(p-2)*(putConstant co s/t^2)) ∧
    Pair74 h O η 1 (putConstant co (m.a:ℂ)*(3*putConstant co (m.lam:ℂ)-putConstant co (r.K₀:ℂ))/putConstant co s) 0 := by
  constructor
  · have u := divW1e (Pair74.cst (h:=h) co s) (dt.times dt) (mul_ne_zero nt nt)
    convert u using 1
    · rw [sq]
    · field_simp
      ring
  · have d := Pair74.cst (h:=h) (η:=η) co ((m.a:ℂ)*(3*(m.lam:ℂ)-(r.K₀:ℂ))/s)
    rwa [map_div₀,map_mul,map_sub,map_mul,map_ofNat] at d

end QSR.Integration.Ord.AxisField.Lower
