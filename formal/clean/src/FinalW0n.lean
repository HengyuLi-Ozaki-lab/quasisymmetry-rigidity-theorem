import FourthW0n

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast QSR.Projection QSR.Projection.Gauged
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

/-- The degree-four Y³ coefficient with the full magnetic layer retained. -/
theorem equalF2W0n :
    let c := domainParams h r
    let f := frame c
    let l := completeLayers c
    curlRow f (l.four (jet2 f l) (jet3 f l)) (jet4 f l) 3 () =
      FourN.readW0n h r rawF2W0n :=
  (FourN.row4_3 h r).value

theorem vanishF2W0n (rows : FieldRows h r) : FourN.readW0n h r rawF2W0n = 0 :=
  (equalF2W0n h r).symm.trans (rows.2.2.2.2.1 ())

theorem actualF2W0n (rows : m.CorrectRows r) : FourN.readW0n h r rawF2W0n = 0 :=
  vanishF2W0n h r ((rows_iff_field h r).mp rows)

end QSR.Integration.Ord.AxisField.Lower
