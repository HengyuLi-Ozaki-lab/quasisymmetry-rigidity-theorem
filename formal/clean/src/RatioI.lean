import GainI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ScaleI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


variable {d x a : K}

theorem quotient {l : ResidueField O} (co : ConstantsIn O)
    (nd : d≠0) (sd : Reduces O d 0) (small : Reduces O (η/d) 0)
    (ra : Reduces O a l) (nl : l≠0) (ax : Span O η (d^2) (a*x+3*d)) :
    Reduces O (x/d) (-3/l) := by
  obtain ⟨u,v,mu,mv,eq⟩ := ax
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have e1 := (smulW1f small mu).add (smulW1f sd mv)
  rw [add_zero] at e1
  have e2 := (e1.sub three).div ra nl
  rw [zero_sub] at e2
  have h : (η/d*u+d*v-3)/a=x/d := by
    apply (div_eq_iff (ra.nonzero nl)).mpr
    field_simp
    linear_combination -eq
  rwa [h] at e2

def Ratios (h : Ready u m) (O : ValuationSubring K) (s : ℂ) (n : ResidueField O) : Prop :=
  let d := shift h s
  let η := (X h)⁻¹
  d≠0 → Reduces O (η/d) 0 →
    Reduces O ((First2z.P h+2)/d) (-3/(2*n)) ∧
    Reduces O ((η*δ (First2z.P h))/d) (-3/n)

end QSR.Integration.Ord.AxisField.Lower.ScaleI
