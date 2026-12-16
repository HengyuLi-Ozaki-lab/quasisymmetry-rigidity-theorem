import PolarGg
import TestHGg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGg
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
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

noncomputable def walkH : Term55 := (.add (.add (.mul (.neg (.lit 2668672841781860839686850977937500)) (.atom 6)) (.div (.mul (.neg (.lit 74129801160607245546856971609375)) (.atom 7)) (.lit 2))) (.add (.mul (.neg (.lit 658931565872064404860950858750000)) (.mul (.atom 7) (.pow (.atom 1) 2))) (.add (.mul (.neg (.lit 395358939523238642916570515250000)) (.mul (.atom 6) (.atom 1))) (.mul (.lit 543618541844453134010284458468750) (.mul (.atom 7) (.atom 1))))))
noncomputable def linH (d Y V0 : ℂ) := (-96*d-648)*Y+(-160*d^2+132*d-9)*V0
noncomputable def magH : ℂ := (8236644573400805060761885734375/2)

theorem nonzeroH : magH≠0 := by unfold magH;norm_num

theorem checkLineH : zeroCheck ((runCode walkH).plus
    (FastGe.Dual.expand scheme unitH).rate.neg)=true := by decide +kernel

theorem lineH (ms : s∈O)
    (ok : ∀ j, View p s (slots q d Y V0) (τ j) (τ' j) (scheme j)) :
    Drift p s (unitH.read τ-unitH.read τ') (magH*linH d Y V0) := by
  have z := (View.evaluate scheme ms ok unitH).atRate (nz q d Y V0) walkH checkLineH
  change Drift _ _ _ ((((-((2668672841781860839686850977937500:ℕ):ℂ))*Y)+(((-((74129801160607245546856971609375:ℕ):ℂ))*V0)/((2:ℕ):ℂ)))+(((-((658931565872064404860950858750000:ℕ):ℂ))*(V0*(d^2)))+(((-((395358939523238642916570515250000:ℕ):ℂ))*(Y*d))+(((543618541844453134010284458468750:ℕ):ℂ)*(V0*d))))) at z
  have z' : Drift p s (unitH.read τ-unitH.read τ') ((((-2668672841781860839686850977937500)*Y)+(((-74129801160607245546856971609375)*V0)/2))+(((-658931565872064404860950858750000)*(V0*(d^2)))+(((-395358939523238642916570515250000)*(Y*d))+(543618541844453134010284458468750*(V0*d))))) := by
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using z
  rw [show magH*linH d Y V0=((((-2668672841781860839686850977937500)*Y)+(((-74129801160607245546856971609375)*V0)/2))+(((-658931565872064404860950858750000)*(V0*(d^2)))+(((-395358939523238642916570515250000)*(Y*d))+(543618541844453134010284458468750*(V0*d))))) from by unfold magH linH;ring]
  exact z'

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastGg
