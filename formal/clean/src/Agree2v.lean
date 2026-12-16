import Actual2v
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 150000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


theorem formula2v (ν : ℕ → K) :
  let η := ν 0
  let P := ν 1-2
  let T := ν 2
  let S := 2*ν 3
  let z := ν 4
  let I := ν 5
  let J := ν 6
  let dI := ν 7
  let dJ := ν 8
  let ddJ := ν 9
  let w := ν 10
  let a := ν 11*ν 3
  let b := ν 12
  let l := ν 13
  let r := -(ν 11)/(2*ν 3)
  let f := f2k P (η*I)
  let k₃ := j2k P (η*I) (η*dI)
  let z₁ := z*d2k P (η*J)
  let z₂ := z*g2k P (η*I) (η*J) (η*dJ)
  let z₃ := z*i2k P (η*I) (η*J) (η*dI) (η*dJ) (η*ddJ)
  let A := S*(1-η*w)+η*z
  let w₁ := A/T-w^2-a*b
  let B := S*(P-η^2*w₁)+η*z₁
  let w₂ := (B-2*A)/T-2*η*w*w₁
  let C := S*(f-η^2*w₂)+η*z₂
  let w₃ := (C-4*B+(4-2*P)*A)/T-2*η^2*w₁^2-2*η*w*w₂
  let E := S*(k₃-η^2*w₃)+η*z₃
  jet2v ν 43 = P ∧ jet2v ν 44 = f ∧ jet2v ν 45 = k₃ ∧
  jet2v ν 52 = r*(a*l*η-a^2*η^2/T-A) ∧
  jet2v ν 53 = r*(2*a^2*η^2/T-B) ∧
  jet2v ν 54 = r*(-a^2*η^2*(4-2*P)/T-C) ∧
  jet2v ν 55 = r*(-a^2*η^2*(-8+12*P-2*f)/T-E) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem factor2v (r : Remaining) (g : Env2v O (nu2v h r s)) :
    let ν := nu2v h r s
    let S := algebraMap ℂ K s
    2*ν 3 = S ∧ ν 11*ν 3 = realInclusion m.a ∧
      -(ν 11)/S*(2*realInclusion m.a)=1 := by
  let ν := nu2v h r s
  let S := algebraMap ℂ K s
  have hs : 2*ν 3=S := by change (2:K)*(S/2)=S;ring
  have ha : ν 11*ν 3 = realInclusion m.a :=
    div_mul_cancel₀ _ g.na
  have nz : S ≠ 0 := hs ▸ mul_ne_zero (by norm_num : (2:K) ≠ 0) g.na
  refine ⟨hs,ha,?_⟩
  change -(ν 11)/S*(2*realInclusion m.a)=1
  rw [←ha,div_mul_eq_mul_div,div_eq_iff nz]
  calc
    _ = -(ν 11)^2*(2*ν 3) := by ring
    _ = _ := by rw [show ν 11 ^ 2 = -1 from g.ii,hs];ring

theorem back2v {r u a f : K} (inv : r*(2*a) = 1) (law : 2*a*u=f) :
    r*f=u := by rw [←law,←mul_assoc,inv,one_mul]

theorem agree2v (r : Remaining) (g : Env2v O (nu2v h r s))
    (integ : Integral2q h O s) (jets : Chart2q h s) :
    PackT.Scale2s.Agrees2v (jet2v (nu2v h r s))
      (PackT.Scale2s.slot (symbolW0q h r) (X h)⁻¹) := by
  let ν := nu2v h r s
  have pe : ν 1-2=(X h)⁻¹^2*δ (X h) := by
    change (X h)⁻¹^2*δ (X h)+2-2= _
    ring
  obtain ⟨se,ae,inv⟩ := factor2v r g
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ze⟩ := integ
  have ze' : ν 4 = _ := show z2g h s = _ from ze
  obtain ⟨x₀,x₁,x₂,x₃,y₀,y₁,y₂,y₃⟩ := jets
  obtain ⟨j₁,j₂,j₃,t₀,t₁,t₂,t₃⟩ := formula2v ν
  change 2*ν 3 = _ at se
  change ν 11 * ν 3 = _ at ae
  rw [pe] at j₁ j₂ j₃
  rw [se,ae,ze'] at t₀
  rw [se,ae,pe,ze'] at t₁ t₂ t₃
  intro j hj
  rcases hj with rfl | ⟨lo,hi⟩ | ⟨lo,hi⟩ | ⟨lo,hi⟩
  · rfl
  · interval_cases j
    · rfl
    · change symbolW0q h r 3 = (X h)⁻¹ ^ 0 * symbolW0q h r 3
      rw [pow_zero,one_mul]
    · change symbolW0q h r 4 = (X h)⁻¹ ^ 0 * symbolW0q h r 4
      rw [pow_zero,one_mul]
    · change symbolW0q h r 5 = (X h)⁻¹ ^ 0 * symbolW0q h r 5
      rw [pow_zero,one_mul]
    · change symbolW0q h r 6 = (X h)⁻¹ ^ 0 * symbolW0q h r 6
      rw [pow_zero,one_mul]
    · change symbolW0q h r 7 = (X h)⁻¹ ^ 0 * symbolW0q h r 7
      rw [pow_zero,one_mul]
    · change symbolW0q h r 8 = (X h)⁻¹ ^ 0 * symbolW0q h r 8
      rw [pow_zero,one_mul]
    · change symbolW0q h r 9 = (X h)⁻¹ ^ 0 * symbolW0q h r 9
      rw [pow_zero,one_mul]
    · change symbolW0q h r 10 = (X h)⁻¹ ^ 0 * symbolW0q h r 10
      rw [pow_zero,one_mul]
    · change symbolW0q h r 11 = (X h)⁻¹ ^ 0 * symbolW0q h r 11
      rw [pow_zero,one_mul]
    · change symbolW0q h r 12 = (X h)⁻¹ ^ 0 * symbolW0q h r 12
      rw [pow_zero,one_mul]
    · change symbolW0q h r 13 = (X h)⁻¹ ^ 0 * symbolW0q h r 13
      rw [pow_zero,one_mul]
    · change symbolW0q h r 14 = (X h)⁻¹ ^ 0 * symbolW0q h r 14
      rw [pow_zero,one_mul]
    · change symbolW0q h r 15 = (X h)⁻¹ ^ 0 * symbolW0q h r 15
      rw [pow_zero,one_mul]
    · change symbolW0q h r 16 = (X h)⁻¹ ^ 0 * symbolW0q h r 16
      rw [pow_zero,one_mul]
  · interval_cases j
    · change W h = (X h)⁻¹ ^ 0 * W h
      rw [pow_zero,one_mul]
    · change (1:K) = (X h)⁻¹ ^ 1 * X h
      rw [pow_one]
      exact x₀.symm
    · exact j₁
    · exact j₂.trans x₂.symm
    · exact j₃.trans x₃.symm
  · interval_cases j
    · change jet2v ν 52 = (X h)⁻¹ ^ 1 * inc (torsion h)
      rw [pow_one]
      exact t₀.trans (back2v inv y₀)
    · exact t₁.trans (back2v inv y₁)
    · exact t₂.trans (back2v inv y₂)
    · exact t₃.trans (back2v inv y₃)

end QSR.Integration.Ord.AxisField.Lower
