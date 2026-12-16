import Response2o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {h : Ready u m} {O : ValuationSubring K} {η : K}
  {p A t w d j v L R Z : ResidueField O}

theorem conclude2o (co : ConstantsIn O) (g : Tangent69 h O η) (de : Reduces O (δ η) (-p))
    (np : p+2≠0) (hp : Pair74 h O η 1 p (-p*(p+2)))
    (hA : Pair74 h O η 1 A (2*(p-2)*A)) (ht : Pair74 h O η 1 t (t*(2-p)))
    (hw : Pair74 h O η 1 w 0) (hd : Pair74 h O η 1 d 0) (hj : Pair74 h O η 1 j 0)
    (hv : Pair74 h O η 1 v 0) (hL : Pair74 h O η 1 L 0)
    (hR : Pair74 h O η 1 R ((p-2)*R)) (hZ : Pair74 h O η 1 Z 0)
    {o k : K} (input : Projection2o h O η η⁻¹ o k p t w A j (centerX2n p A t w d j) (centerY2n p A t w d j) (centerB2n p A t w d j) (A*t-w^2-v) ((numP2n p A t w d j v L R Z)/(8*(p+2))) ((numH2n p A t w d j v L R Z)/(8*(p+2))) ((numG2n p A t w d j v L R Z)/(8*(p+2)))) :
    Reduces O (η⁻¹*η⁻¹*o) (numO2n p A t w d j v L R Z/(8*(p+2))) ∧
    Reduces O (η⁻¹*η⁻¹*k) (numS2n p A t w d j v L R Z/(8*(p+2))) := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨dP,dO,ep,eo,vo,vs⟩ := input
  have p0 := compare2n co g de np hp ep (rateP2n_spec co hp hA ht hw hd hj hv hL hR hZ)
  rw [p0,matchX2n p A t w d j v L R Z np] at eo vo vs
  rw [matchO2n p A t w d j v L R Z np] at eo vo
  have o0 := compare2n co g de np hp eo (rateO2n_spec co hp hA ht hw hd hj hv hL hR hZ)
  rw [o0,matchS2n p A t w d j v L R Z np] at vs
  exact ⟨vo,vs⟩

end QSR.Integration.Ord.AxisField.Lower
