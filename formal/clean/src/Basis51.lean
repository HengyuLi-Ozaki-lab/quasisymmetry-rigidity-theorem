import Assembly50

/-! Initial coordinates for a speed pole over the whole coefficient field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable {O : ValuationSubring K}

structure VelocitySeed (h : Ready u m) (s : Fast.Scale O) (ξ : O)
    (C J R I A B : ResidueField O) : Prop where
  base : ConstantsIn O
  nz : C ≠ 0
  curv : Double h s ξ 0 0 (fun t => Lead.k (low m t.val)) C (C * residue O s.e)
    (residue O ξ * residue O s.w * residue O s.e * C * R)
  shear : Double h s ξ 0 0 (fun t => Lead.j (low m t.val)) J 0 0
  dk : Double h s ξ 1 0 (fun t => Lead.d (low m t.val)) C (C*R) (residue O ξ*C*I)
  dj : Double h s ξ 1 0 (fun t => Lead.e (low m t.val)) 0 0 0
  ddk : Double h s ξ 2 1 (fun t => Lead.i (low m t.val)) (C*R) (C*I) (C*A)
  ddj : Double h s ξ 2 1 (fun t => Lead.f (low m t.val)) 0 0 B

variable {h : Ready u m} {s : Fast.Scale O} {ξ : O} {C J R I A B' : ResidueField O}

theorem VelocitySeed.constant (z : VelocitySeed h s ξ C J R I A B') (x : ℝ) :
    Double h s ξ 0 0 (fun _ => x) (putConstant z.base (x:ℂ)) 0 0 :=
  Double.const h s ξ z.base x

theorem VelocitySeed.number (z : VelocitySeed h s ξ C J R I A B') (x : ℕ) :
    Double h s ξ 0 0 (fun _ => (x:ℝ)) x 0 0 := by
  simpa only [Complex.ofReal_natCast,map_natCast] using z.constant (x:ℝ)

end QSR.Integration.Ord.AxisField.Lower
