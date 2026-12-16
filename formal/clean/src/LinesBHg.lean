import RowsBHg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgB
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

noncomputable def walkR : Term55 := (.add (.add (.mul (.lit 251452311458143823603895776613750) (.atom 7)) (.mul (.lit 6034855474995451766493498638730000) (.atom 6))) (.add (.mul (.neg (.lit 2011618491665150588831166212910000)) (.mul (.atom 6) (.atom 1))) (.add (.mul (.neg (.lit 754356934374431470811687329841250)) (.mul (.atom 7) (.atom 1))) (.mul (.lit 223513165740572287647907356990000) (.mul (.atom 7) (.pow (.atom 1) 2))))))
noncomputable def linR (d Y V0 : ℂ) := (d-3)*(-72*Y+(8*d-3)*V0)
noncomputable def magR : ℂ := 27939145717571535955988419623750

theorem nonzeroR : magR≠0 := by unfold magR;norm_num

theorem checkLineR : zeroCheck ((runCode walkR).plus
    (FastGe.Dual.expand scheme unitR).rate.neg)=true := by decide +kernel

theorem lineR (ms : s∈O)
    (ok : ∀ j, View p s (slots q d Y V0) (τ j) (τ' j) (scheme j)) :
    Drift p s (unitR.read τ-unitR.read τ') (magR*linR d Y V0) := by
  have z := (View.evaluate scheme ms ok unitR).atRate (FastGg.Taylor.nz q d Y V0) walkR checkLineR
  change Drift _ _ _ (((((251452311458143823603895776613750:ℕ):ℂ)*V0)+(((6034855474995451766493498638730000:ℕ):ℂ)*Y))+(((-((2011618491665150588831166212910000:ℕ):ℂ))*(Y*d))+(((-((754356934374431470811687329841250:ℕ):ℂ))*(V0*d))+(((223513165740572287647907356990000:ℕ):ℂ)*(V0*(d^2)))))) at z
  have z' : Drift p s (unitR.read τ-unitR.read τ') (((251452311458143823603895776613750*V0)+(6034855474995451766493498638730000*Y))+(((-2011618491665150588831166212910000)*(Y*d))+(((-754356934374431470811687329841250)*(V0*d))+(223513165740572287647907356990000*(V0*(d^2)))))) := by
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using z
  rw [show magR*linR d Y V0=(((251452311458143823603895776613750*V0)+(6034855474995451766493498638730000*Y))+(((-2011618491665150588831166212910000)*(Y*d))+(((-754356934374431470811687329841250)*(V0*d))+(223513165740572287647907356990000*(V0*(d^2)))))) from by unfold magR linR;ring]
  exact z'

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastHgB
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgB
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

noncomputable def walkH : Term55 := (.add (.add (.mul (.neg (.lit 7761986731908675527801111053415773406406563625000)) (.atom 6)) (.mul (.neg (.lit 107805371276509382330570986852996852866757828125)) (.atom 7))) (.add (.mul (.neg (.lit 1916539933804611241432373099608832939853472500000)) (.mul (.atom 7) (.pow (.atom 1) 2))) (.add (.mul (.neg (.lit 1149923960282766744859423859765299763912083500000)) (.mul (.atom 6) (.atom 1))) (.mul (.lit 1581145445388804274181707807177287175379114812500) (.mul (.atom 7) (.atom 1))))))
noncomputable def linH (d Y V0 : ℂ) := (-96*d-648)*Y+(-160*d^2+132*d-9)*V0
noncomputable def magH : ℂ := 11978374586278820258952331872555205874084203125

theorem nonzeroH : magH≠0 := by unfold magH;norm_num

theorem checkLineH : zeroCheck ((runCode walkH).plus
    (FastGe.Dual.expand scheme unitH).rate.neg)=true := by decide +kernel

theorem lineH (ms : s∈O)
    (ok : ∀ j, View p s (slots q d Y V0) (τ j) (τ' j) (scheme j)) :
    Drift p s (unitH.read τ-unitH.read τ') (magH*linH d Y V0) := by
  have z := (View.evaluate scheme ms ok unitH).atRate (FastGg.Taylor.nz q d Y V0) walkH checkLineH
  change Drift _ _ _ ((((-((7761986731908675527801111053415773406406563625000:ℕ):ℂ))*Y)+((-((107805371276509382330570986852996852866757828125:ℕ):ℂ))*V0))+(((-((1916539933804611241432373099608832939853472500000:ℕ):ℂ))*(V0*(d^2)))+(((-((1149923960282766744859423859765299763912083500000:ℕ):ℂ))*(Y*d))+(((1581145445388804274181707807177287175379114812500:ℕ):ℂ)*(V0*d))))) at z
  have z' : Drift p s (unitH.read τ-unitH.read τ') ((((-7761986731908675527801111053415773406406563625000)*Y)+((-107805371276509382330570986852996852866757828125)*V0))+(((-1916539933804611241432373099608832939853472500000)*(V0*(d^2)))+(((-1149923960282766744859423859765299763912083500000)*(Y*d))+(1581145445388804274181707807177287175379114812500*(V0*d))))) := by
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using z
  rw [show magH*linH d Y V0=((((-7761986731908675527801111053415773406406563625000)*Y)+((-107805371276509382330570986852996852866757828125)*V0))+(((-1916539933804611241432373099608832939853472500000)*(V0*(d^2)))+(((-1149923960282766744859423859765299763912083500000)*(Y*d))+(1581145445388804274181707807177287175379114812500*(V0*d))))) from by unfold magH linH;ring]
  exact z'

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastHgB
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHgB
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

noncomputable def walkJ : Term55 := (.add (.add (.mul (.lit 151483250620405878882634960792289716154939912250000) (.atom 7)) (.mul (.lit 1742823176264307031144627385841269776319268453000000) (.atom 6))) (.add (.mul (.neg (.lit 236258090779845526728360582563666360842660922250000)) (.mul (.atom 7) (.atom 1))) (.add (.mul (.lit 6132927788174755972583593918748265407531112000000) (.mul (.atom 7) (.pow (.atom 1) 2))) (.mul (.lit 68995437616966004691565431585917985834725010000000) (.mul (.atom 6) (.atom 1))))))
noncomputable def linJ (d Y V0 : ℂ) := (209880*d+5301564)*Y+(18656*d^2-718683*d+460803)*V0
noncomputable def magJ : ℂ := 328737552968200899045003962197055392770750000

theorem nonzeroJ : magJ≠0 := by unfold magJ;norm_num

theorem checkLineJ : zeroCheck ((runCode walkJ).plus
    (FastGe.Dual.expand scheme unitJ).rate.neg)=true := by decide +kernel

theorem lineJ (ms : s∈O)
    (ok : ∀ j, View p s (slots q d Y V0) (τ j) (τ' j) (scheme j)) :
    Drift p s (unitJ.read τ-unitJ.read τ') (magJ*linJ d Y V0) := by
  have z := (View.evaluate scheme ms ok unitJ).atRate (FastGg.Taylor.nz q d Y V0) walkJ checkLineJ
  change Drift _ _ _ (((((151483250620405878882634960792289716154939912250000:ℕ):ℂ)*V0)+(((1742823176264307031144627385841269776319268453000000:ℕ):ℂ)*Y))+(((-((236258090779845526728360582563666360842660922250000:ℕ):ℂ))*(V0*d))+((((6132927788174755972583593918748265407531112000000:ℕ):ℂ)*(V0*(d^2)))+(((68995437616966004691565431585917985834725010000000:ℕ):ℂ)*(Y*d))))) at z
  have z' : Drift p s (unitJ.read τ-unitJ.read τ') (((151483250620405878882634960792289716154939912250000*V0)+(1742823176264307031144627385841269776319268453000000*Y))+(((-236258090779845526728360582563666360842660922250000)*(V0*d))+((6132927788174755972583593918748265407531112000000*(V0*(d^2)))+(68995437616966004691565431585917985834725010000000*(Y*d))))) := by
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using z
  rw [show magJ*linJ d Y V0=(((151483250620405878882634960792289716154939912250000*V0)+(1742823176264307031144627385841269776319268453000000*Y))+(((-236258090779845526728360582563666360842660922250000)*(V0*d))+((6132927788174755972583593918748265407531112000000*(V0*(d^2)))+(68995437616966004691565431585917985834725010000000*(Y*d))))) from by unfold magJ linJ;ring]
  exact z'

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastHgB
end
