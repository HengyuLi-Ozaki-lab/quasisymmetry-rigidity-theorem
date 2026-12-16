import LinkR0at
import Known0at
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Scale0at
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Normal0as
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
variable {s : K} {σ : ℕ→K}

variable {j : ℕ} {z : K} {I : IntermediateField ℂ K} {D : Derivation ℂ K K}
variable {q a l r t V T : ResidueField O}
theorem ringR1 : isRing partR1=true := by decide +kernel
theorem ringR2 : isRing partR2=true := by decide +kernel
theorem ringR3 : isRing partR3=true := by decide +kernel
theorem ringR4 : isRing partR4=true := by decide +kernel
theorem ringR5 : isRing partR5=true := by decide +kernel
theorem ringR6 : isRing partR6=true := by decide +kernel

theorem highR (p : Probe I O s D j z q) (g : ∀ i, Known I O D j z (σ i))
    (pm : Marked I O D j z (σ 0) 0 0)
    (zero : pval σ (assemble rowRParts)=0)
    (ref2 : Marked I O D j z (σ 2) a 0)
    (ref42 : Marked I O D j z (σ 42) (-1) (-V))
    (ref43 : Marked I O D j z (σ 43) 1 ((2-q)*V))
    (ref44 : Marked I O D j z (σ 44) (-2) ((-q^2+4*q-6)*V)) :
    256*a*(q-1)*(q-2)*V=0 := by
  have u : Marked I O D j z (pval σ (assemble tailR)) 0 0 :=
    (join (vanish p g pm ringR1) (join (vanish p g pm ringR2) (join (vanish p g pm ringR3) (join (vanish p g pm ringR4) (join (vanish p g pm ringR5) (join (vanish p g pm ringR6) (anchor p σ)))))))
  have h1 := (((p.num 256).neg).mul (ref2.mul ref43 p) p)
  have h2 := (((p.num 256).mul (ref2.mul (ref43.pow p 2) p) p).add (((((p.num 512).neg).mul ref2 p).mul (ref43.mul (ref42.pow p 2) p) p).add (((p.num 256).mul ref2 p).mul (ref44.mul ref42 p) p)))
  have v := (h1.add (h2.add (anchor p σ)))
  have val := pick (x:=headR) (y:=tailR) p v u zero
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at val
  convert val using 1
  ring

end QSR.Integration.Ord.AxisField.Lower.Scale0at
