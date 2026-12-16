import Inv50

/-! The projected fourth derivatives share an auxiliary scale. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable {O : ValuationSubring K}

structure SecondSeed (h : Ready u m) (s : Scale O) (ξ : O)
    (U V I T A B : ResidueField O) : Prop where
  base : ConstantsIn O
  curv : Double h s ξ 0 0 (fun t => Lead.k (low m t.val)) 1 (residue O s.e)
    (residue O ξ * residue O s.w * residue O s.e * U)
  shear : Double h s ξ 0 0 (fun t => Lead.j (low m t.val)) 0 0
    (residue O ξ * residue O s.w * residue O s.e * V)
  dk : Double h s ξ 1 0 (fun t => Lead.d (low m t.val)) 1 U (residue O ξ * I)
  dj : Double h s ξ 1 0 (fun t => Lead.e (low m t.val)) 0 V (residue O ξ * T)
  ddk : Double h s ξ 2 1 (fun t => Lead.i (low m t.val)) U I A
  ddj : Double h s ξ 2 1 (fun t => Lead.f (low m t.val)) V T B

variable {h : Ready u m} {s : Scale O} {ξ : O} {U V' I T A B' : ResidueField O}

theorem SecondSeed.constant (z : SecondSeed h s ξ U V' I T A B') (x : ℝ) :
    Double h s ξ 0 0 (fun _ => x) (putConstant z.base (x:ℂ)) 0 0 :=
  Double.const h s ξ z.base x

theorem SecondSeed.number (z : SecondSeed h s ξ U V' I T A B') (x : ℕ) :
    Double h s ξ 0 0 (fun _ => (x:ℝ)) x 0 0 := by
  simpa only [Complex.ofReal_natCast,map_natCast] using z.constant (x:ℝ)

end QSR.Integration.Ord.AxisField.Fast
