import PolarGg
import TestRGg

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

noncomputable def walkR : Term55 := (.add (.add (.mul (.lit 19589525771331898923750) (.atom 7)) (.mul (.lit 470148618511965574170000) (.atom 6))) (.add (.mul (.neg (.lit 156716206170655191390000)) (.mul (.atom 6) (.atom 1))) (.add (.mul (.neg (.lit 58768577313995696771250)) (.mul (.atom 7) (.atom 1))) (.mul (.lit 17412911796739465710000) (.mul (.atom 7) (.pow (.atom 1) 2))))))
noncomputable def linR (d Y V0 : ℂ) := (d-3)*(-72*Y+(8*d-3)*V0)
noncomputable def magR : ℂ := 2176613974592433213750

theorem nonzeroR : magR≠0 := by unfold magR;norm_num

theorem checkLineR : zeroCheck ((runCode walkR).plus
    (FastGe.Dual.expand scheme unitR).rate.neg)=true := by decide +kernel

theorem lineR (ms : s∈O)
    (ok : ∀ j, View p s (slots q d Y V0) (τ j) (τ' j) (scheme j)) :
    Drift p s (unitR.read τ-unitR.read τ') (magR*linR d Y V0) := by
  have z := (View.evaluate scheme ms ok unitR).atRate (nz q d Y V0) walkR checkLineR
  change Drift _ _ _ (((((19589525771331898923750:ℕ):ℂ)*V0)+(((470148618511965574170000:ℕ):ℂ)*Y))+(((-((156716206170655191390000:ℕ):ℂ))*(Y*d))+(((-((58768577313995696771250:ℕ):ℂ))*(V0*d))+(((17412911796739465710000:ℕ):ℂ)*(V0*(d^2)))))) at z
  have z' : Drift p s (unitR.read τ-unitR.read τ') (((19589525771331898923750*V0)+(470148618511965574170000*Y))+(((-156716206170655191390000)*(Y*d))+(((-58768577313995696771250)*(V0*d))+(17412911796739465710000*(V0*(d^2)))))) := by
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using z
  rw [show magR*linR d Y V0=(((19589525771331898923750*V0)+(470148618511965574170000*Y))+(((-156716206170655191390000)*(Y*d))+(((-58768577313995696771250)*(V0*d))+(17412911796739465710000*(V0*(d^2)))))) from by unfold magR linR;ring]
  exact z'

end Taylor

end QSR.Integration.Ord.AxisField.Lower.FastGg
