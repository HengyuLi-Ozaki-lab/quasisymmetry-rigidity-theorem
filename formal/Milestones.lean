import Witness197

/- The 21 waypoints of SPINE.md and supporting declarations. All are
   references in the final proof. The printouts are for inspection only. -/
set_option pp.fullNames true
set_option pp.maxSteps 500000

-- S01
#check @QSR.Target.killing_output_axis_is_circle
#print axioms QSR.Target.killing_output_axis_is_circle

-- S02
#check @QSR.DC.Rate.circular_output
#print axioms QSR.DC.Rate.circular_output

-- S03
#check @QSR.Integration.output_iff_round
#print axioms QSR.Integration.output_iff_round

-- S04
#check @QSR.Integration.nonround_six
#print axioms QSR.Integration.nonround_six

-- S05
#check @QSR.Integration.Ord.Lead.nonround_free
#print axioms QSR.Integration.Ord.Lead.nonround_free

-- S06
#check @QSR.Integration.Ord.nonround_seven
#print axioms QSR.Integration.Ord.nonround_seven

-- S07
#check @QSR.Integration.nonround_iff_measured
#print axioms QSR.Integration.nonround_iff_measured

-- S08
#check @QSR.Integration.counterexample_iff_field
#print axioms QSR.Integration.counterexample_iff_field

-- S09
#check @QSR.Integration.field_iff_general66
#print axioms QSR.Integration.field_iff_general66

-- S10
#check @QSR.Integration.conjectureA_iff_exclusions80
#print axioms QSR.Integration.conjectureA_iff_exclusions80

-- S11
#check @QSR.Integration.not_rotating81
#print axioms QSR.Integration.not_rotating81

-- S12
#check @QSR.Integration.not_line82
#print axioms QSR.Integration.not_line82

-- S13
#check @QSR.Integration.not_radial93
#print axioms QSR.Integration.not_radial93

-- S14
#check @QSR.Integration.no_four158
#print axioms QSR.Integration.no_four158

-- S15
#check @QSR.Integration.witness170
#print axioms QSR.Integration.witness170

-- S16
#check @QSR.Integration.witness172
#print axioms QSR.Integration.witness172

-- S17
#check @QSR.Integration.witness192
#print axioms QSR.Integration.witness192

-- S18
#check @QSR.Integration.witness196
#print axioms QSR.Integration.witness196

-- S19
#check @QSR.Integration.reject196
#print axioms QSR.Integration.reject196

-- S20
#check @QSR.Integration.witness197
#print axioms QSR.Integration.witness197

-- S21
#check @QSR.Integration.conjectureA
#print axioms QSR.Integration.conjectureA

-- support
#check @QSR.DC.Rate.all_fronts
#print axioms QSR.DC.Rate.all_fronts

-- support
#check @QSR.Integration.Ord.Lead.Perm.Body.FiveJet.no_permanent
#print axioms QSR.Integration.Ord.Lead.Perm.Body.FiveJet.no_permanent

-- support
#check @QSR.Integration.Ord.Lead.Perm.Body.FiveJet.verified20
#print axioms QSR.Integration.Ord.Lead.Perm.Body.FiveJet.verified20

-- support
#check @QSR.Integration.Ord.AxisField.Fast.measured_three_bound
#print axioms QSR.Integration.Ord.AxisField.Fast.measured_three_bound

-- support
#check @QSR.Integration.field_iff_general80
#print axioms QSR.Integration.field_iff_general80

-- support
#check @QSR.Integration.counterexample_iff_general80
#print axioms QSR.Integration.counterexample_iff_general80

-- support
#check @QSR.Integration.conjectureA_iff_exclusion172
#print axioms QSR.Integration.conjectureA_iff_exclusion172

-- support
#check @QSR.Integration.Data179.noRate
#print axioms QSR.Integration.Data179.noRate

-- support
#check @QSR.Integration.Data179.noThird
#print axioms QSR.Integration.Data179.noThird

-- support
#check @QSR.Integration.Data179.noQuick
#print axioms QSR.Integration.Data179.noQuick

-- support
#check @QSR.Integration.Ord.AxisField.Lower.SlowUa.bezout0
#print axioms QSR.Integration.Ord.AxisField.Lower.SlowUa.bezout0

-- support
#check @QSR.Integration.Ord.AxisField.Lower.SlowUa.bezout1
#print axioms QSR.Integration.Ord.AxisField.Lower.SlowUa.bezout1

#print QSR.Target.ConjectureA

#print QSR.AxisData.Round

#print QSR.Target.ClosedRotationOutput

#print QSR.Integration.Mark

#print QSR.Integration.Remaining

#print QSR.Integration.Ready

#print QSR.Integration.Mark.Sections

#print QSR.Integration.Mark.CorrectRows

#print QSR.Integration.Pivot.Ordinary

#print QSR.Integration.Pivot.PinneyCase

#print QSR.Integration.Ord.Obstruction

#print QSR.Integration.Ord.Seven

#print QSR.Integration.MarkedFailure

#print QSR.Integration.Ord.AxisField.MeasuredFiber

#print QSR.Integration.Ord.AxisField.Alternatives

#print QSR.Integration.Ord.AxisField.RadialBound

#print QSR.Integration.Ord.AxisField.FieldRows

#print QSR.Integration.FieldFailure

#print QSR.Integration.Ord.AxisField.intrinsic

#print QSR.Integration.CenterFailure66

#print QSR.Integration.Ord.AxisField.Lower.Selected80

#print QSR.Integration.CenterFailure80

#print QSR.Integration.Witness80

#print QSR.Integration.Exclusions80

#print QSR.Integration.Data179

#print QSR.Integration.Bundle191

#print QSR.Integration.Site195

#print QSR.Integration.Signs196

#print QSR.Integration.Local196

-- Foundational inductives used in the handwritten axiom signatures.
#print Eq
#print Nonempty
#print Iff
