import ExcludeAM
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


/-- The non-isotropic face of the 2-pole is empty, including its two stationary strata. -/
theorem onlyNull {w v t p c q e Q E : ResidueField O} (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
           AlgebraicIndependent ℂ ![w,v])
    (f : BaseW2b h O co v t p c q e Q E)
    (obs : c≠p →
      letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
      let a := putConstant co (m.a:ℂ)
      let r := (t*v)^2/a^2
      Transcendental ℂ r ∧ r≠0 ∧ 1+r≠0 ∧
      Pair74 h O (X h)⁻¹ 1 r (2*r*(c-p)) ∧
      r*e=ecW2d r p c q ∧ (1+r)*Q=qcW2d r p c q ∧
      row0W2d r p c q=0 ∧ row1W2d r p c q=0 ∧ row2W2d r p c q=0 ∧ row3W2d r p c q=0 ∧
      p+r*c=0 ∧ r*(c^2+4*c+2)=2 ∧ e= -c*(c+2) ∧ q=r*c*(2-c-2*r*c)) :
    (putConstant co (m.a:ℂ))^2+(t*v)^2=0 := by
  by_contra nn
  by_cases cp : c=p
  · obtain ⟨hq,_,case₀|case₂⟩ := f.2.2.2.2.2.2.2 nn cp
    · exact CrossAJ.exclude r rows st g hw hu f.1.1 f.2.1 ind case₀.1 hq case₀.2.2
    · exact CrossAF.exclude r rows st g hw hu f.1.1 f.2.1 case₂.1 hq case₂.2.2
  · obtain ⟨_,_,nr,_,_,_,_,_,_,_,rel,conic,ce,_⟩ := obs cp
    exact exclude r rows st g hw hu f.1.1 ind cp nr rel conic ce

end QSR.Integration.Ord.AxisField.Lower.CrossAM
