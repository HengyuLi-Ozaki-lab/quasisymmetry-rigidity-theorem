import RowsAHg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgA
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 870000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

namespace Taylor
open FastGe
variable {s : K} {p : Probe h O} {q : Params} {d Y V0 : ℂ}
variable {τ τ' : ℕ → K}

noncomputable def walkR : Term55 := (.add (.add (.mul (.lit 1586751587477883812823750) (.atom 7)) (.mul (.lit 38082038099469211507770000) (.atom 6))) (.add (.mul (.neg (.lit 12694012699823070502590000)) (.mul (.atom 6) (.atom 1))) (.add (.mul (.neg (.lit 4760254762433651438471250)) (.mul (.atom 7) (.atom 1))) (.mul (.lit 1410445855535896722510000) (.mul (.atom 7) (.pow (.atom 1) 2))))))
noncomputable def linR (d Y V0 : ℂ) := (d-3)*(-72*Y+(8*d-3)*V0)
noncomputable def magR : ℂ := 176305731941987090313750

theorem nonzeroR : magR≠0 := by unfold magR;norm_num

theorem checkLineR : zeroCheck ((runCode walkR).plus
    (FastGe.Dual.expand scheme unitR).rate.neg)=true := by decide +kernel

theorem lineR (ms : s∈O)
    (ok : ∀ j, View p s (slots q d Y V0) (τ j) (τ' j) (scheme j)) :
    Drift p s (unitR.read τ-unitR.read τ') (magR*linR d Y V0) := by
  have z := (View.evaluate scheme ms ok unitR).atRate (FastGg.Taylor.nz q d Y V0) walkR checkLineR
  change Drift _ _ _ (((((1586751587477883812823750:ℕ):ℂ)*V0)+(((38082038099469211507770000:ℕ):ℂ)*Y))+(((-((12694012699823070502590000:ℕ):ℂ))*(Y*d))+(((-((4760254762433651438471250:ℕ):ℂ))*(V0*d))+(((1410445855535896722510000:ℕ):ℂ)*(V0*(d^2)))))) at z
  have z' : Drift p s (unitR.read τ-unitR.read τ') (((1586751587477883812823750*V0)+(38082038099469211507770000*Y))+(((-12694012699823070502590000)*(Y*d))+(((-4760254762433651438471250)*(V0*d))+(1410445855535896722510000*(V0*(d^2)))))) := by
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using z
  rw [show magR*linR d Y V0=(((1586751587477883812823750*V0)+(38082038099469211507770000*Y))+(((-12694012699823070502590000)*(Y*d))+(((-4760254762433651438471250)*(V0*d))+(1410445855535896722510000*(V0*(d^2)))))) from by unfold magR linR;ring]
  exact z'

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastHgA
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgA
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 870000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

namespace Taylor
open FastGe
variable {s : K} {p : Probe h O} {q : Params} {d Y V0 : ℂ}
variable {τ τ' : ℕ → K}

noncomputable def walkH : Term55 := (.add (.add (.mul (.neg (.lit 3890925003317953104263428725832875000)) (.atom 6)) (.mul (.neg (.lit 54040625046082682003658732303234375)) (.atom 7))) (.add (.mul (.neg (.lit 960722223041469902287266352057500000)) (.mul (.atom 7) (.pow (.atom 1) 2))) (.add (.mul (.neg (.lit 576433333824881941372359811234500000)) (.mul (.atom 6) (.atom 1))) (.mul (.lit 792595834009212669386994740447437500) (.mul (.atom 7) (.atom 1))))))
noncomputable def linH (d Y V0 : ℂ) := (-96*d-648)*Y+(-160*d^2+132*d-9)*V0
noncomputable def magH : ℂ := 6004513894009186889295414700359375

theorem nonzeroH : magH≠0 := by unfold magH;norm_num

theorem checkLineH : zeroCheck ((runCode walkH).plus
    (FastGe.Dual.expand scheme unitH).rate.neg)=true := by decide +kernel

theorem lineH (ms : s∈O)
    (ok : ∀ j, View p s (slots q d Y V0) (τ j) (τ' j) (scheme j)) :
    Drift p s (unitH.read τ-unitH.read τ') (magH*linH d Y V0) := by
  have z := (View.evaluate scheme ms ok unitH).atRate (FastGg.Taylor.nz q d Y V0) walkH checkLineH
  change Drift _ _ _ ((((-((3890925003317953104263428725832875000:ℕ):ℂ))*Y)+((-((54040625046082682003658732303234375:ℕ):ℂ))*V0))+(((-((960722223041469902287266352057500000:ℕ):ℂ))*(V0*(d^2)))+(((-((576433333824881941372359811234500000:ℕ):ℂ))*(Y*d))+(((792595834009212669386994740447437500:ℕ):ℂ)*(V0*d))))) at z
  have z' : Drift p s (unitH.read τ-unitH.read τ') ((((-3890925003317953104263428725832875000)*Y)+((-54040625046082682003658732303234375)*V0))+(((-960722223041469902287266352057500000)*(V0*(d^2)))+(((-576433333824881941372359811234500000)*(Y*d))+(792595834009212669386994740447437500*(V0*d))))) := by
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using z
  rw [show magH*linH d Y V0=((((-3890925003317953104263428725832875000)*Y)+((-54040625046082682003658732303234375)*V0))+(((-960722223041469902287266352057500000)*(V0*(d^2)))+(((-576433333824881941372359811234500000)*(Y*d))+(792595834009212669386994740447437500*(V0*d))))) from by unfold magH linH;ring]
  exact z'

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastHgA
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgA
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 870000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

namespace Taylor
open FastGe
variable {s : K} {p : Probe h O} {q : Params} {d Y V0 : ℂ}
variable {τ τ' : ℕ → K}

noncomputable def walkJ : Term55 := (.add (.add (.mul (.neg (.lit 715930200610503371184470885553249000000)) (.atom 6)) (.mul (.lit 9703294452718846013101390155780750000) (.atom 7))) (.add (.mul (.lit 3074311113732703687319252326584000000) (.mul (.atom 7) (.pow (.atom 1) 2))) (.add (.mul (.lit 34586000029492916482341588674070000000) (.mul (.atom 6) (.atom 1))) (.mul (.lit 58187742642211693748532098722949250000) (.mul (.atom 7) (.atom 1))))))
noncomputable def linJ (d Y V0 : ℂ) := (1080*d-22356)*Y+(96*d^2+1817*d+303)*V0
noncomputable def magJ : ℂ := 32024074101382330076242211735250000

theorem nonzeroJ : magJ≠0 := by unfold magJ;norm_num

theorem checkLineJ : zeroCheck ((runCode walkJ).plus
    (FastGe.Dual.expand scheme unitJ).rate.neg)=true := by decide +kernel

theorem lineJ (ms : s∈O)
    (ok : ∀ j, View p s (slots q d Y V0) (τ j) (τ' j) (scheme j)) :
    Drift p s (unitJ.read τ-unitJ.read τ') (magJ*linJ d Y V0) := by
  have z := (View.evaluate scheme ms ok unitJ).atRate (FastGg.Taylor.nz q d Y V0) walkJ checkLineJ
  change Drift _ _ _ ((((-((715930200610503371184470885553249000000:ℕ):ℂ))*Y)+(((9703294452718846013101390155780750000:ℕ):ℂ)*V0))+((((3074311113732703687319252326584000000:ℕ):ℂ)*(V0*(d^2)))+((((34586000029492916482341588674070000000:ℕ):ℂ)*(Y*d))+(((58187742642211693748532098722949250000:ℕ):ℂ)*(V0*d))))) at z
  have z' : Drift p s (unitJ.read τ-unitJ.read τ') ((((-715930200610503371184470885553249000000)*Y)+(9703294452718846013101390155780750000*V0))+((3074311113732703687319252326584000000*(V0*(d^2)))+((34586000029492916482341588674070000000*(Y*d))+(58187742642211693748532098722949250000*(V0*d))))) := by
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using z
  rw [show magJ*linJ d Y V0=((((-715930200610503371184470885553249000000)*Y)+(9703294452718846013101390155780750000*V0))+((3074311113732703687319252326584000000*(V0*(d^2)))+((34586000029492916482341588674070000000*(Y*d))+(58187742642211693748532098722949250000*(V0*d))))) from by unfold magJ linJ;ring]
  exact z'

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastHgA
end
