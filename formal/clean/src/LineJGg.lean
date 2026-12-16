import PolarGg
import TestJGg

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

noncomputable def walkJ : Term55 := (.add (.add (.mul (.lit 92612831583318652103206643197312500) (.atom 7)) (.mul (.lit 921186329089146037995609300532500000) (.atom 6))) (.add (.mul (.neg (.lit 131654526861238468091217981578250000)) (.mul (.atom 7) (.atom 1))) (.add (.mul (.lit 4217162021581212191110085496000000) (.mul (.atom 7) (.pow (.atom 1) 2))) (.mul (.lit 47443072742788637149988461830000000) (.mul (.atom 6) (.atom 1))))))
noncomputable def linJ (d Y V0 : ℂ) := (1440*d+27960)*Y+(128*d^2-3996*d+2811)*V0
noncomputable def magJ : ℂ := 32946578293603220243047542937500

theorem nonzeroJ : magJ≠0 := by unfold magJ;norm_num

theorem checkLineJ : zeroCheck ((runCode walkJ).plus
    (FastGe.Dual.expand scheme unitJ).rate.neg)=true := by decide +kernel

theorem lineJ (ms : s∈O)
    (ok : ∀ j, View p s (slots q d Y V0) (τ j) (τ' j) (scheme j)) :
    Drift p s (unitJ.read τ-unitJ.read τ') (magJ*linJ d Y V0) := by
  have z := (View.evaluate scheme ms ok unitJ).atRate (nz q d Y V0) walkJ checkLineJ
  change Drift _ _ _ (((((92612831583318652103206643197312500:ℕ):ℂ)*V0)+(((921186329089146037995609300532500000:ℕ):ℂ)*Y))+(((-((131654526861238468091217981578250000:ℕ):ℂ))*(V0*d))+((((4217162021581212191110085496000000:ℕ):ℂ)*(V0*(d^2)))+(((47443072742788637149988461830000000:ℕ):ℂ)*(Y*d))))) at z
  have z' : Drift p s (unitJ.read τ-unitJ.read τ') (((92612831583318652103206643197312500*V0)+(921186329089146037995609300532500000*Y))+(((-131654526861238468091217981578250000)*(V0*d))+((4217162021581212191110085496000000*(V0*(d^2)))+(47443072742788637149988461830000000*(Y*d))))) := by
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using z
  rw [show magJ*linJ d Y V0=(((92612831583318652103206643197312500*V0)+(921186329089146037995609300532500000*Y))+(((-131654526861238468091217981578250000)*(V0*d))+((4217162021581212191110085496000000*(V0*(d^2)))+(47443072742788637149988461830000000*(Y*d))))) from by unfold magJ linJ;ring]
  exact z'

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastGg
