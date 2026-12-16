import LinkH0at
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
theorem ringH1 : isRing partH1=true := by decide +kernel
theorem ringH2 : isRing partH2=true := by decide +kernel
theorem ringH3 : isRing partH3=true := by decide +kernel
theorem ringH4 : isRing partH4=true := by decide +kernel
theorem ringH5 : isRing partH5=true := by decide +kernel
theorem ringH6 : isRing partH6=true := by decide +kernel
theorem ringH7 : isRing partH7=true := by decide +kernel

theorem highH (p : Probe I O s D j z q) (g : ∀ i, Known I O D j z (σ i))
    (pm : Marked I O D j z (σ 0) 0 0)
    (zero : pval σ (assemble rowHParts)=0)
    (ref2 : Marked I O D j z (σ 2) a 0)
    (ref4 : Marked I O D j z (σ 4) l 0)
    (ref8 : Marked I O D j z (σ 8) r 0)
    (ref42 : Marked I O D j z (σ 42) (-1) 0)
    (ref43 : Marked I O D j z (σ 43) 1 0)
    (ref44 : Marked I O D j z (σ 44) (-2) 0)
    (ref45 : Marked I O D j z (σ 45) 6 0)
    (ref52 : Marked I O D j z (σ 52) t T)
    (ref53 : Marked I O D j z (σ 53) 0 (q*T))
    (ref54 : Marked I O D j z (σ 54) 0 (q*(q-1)*T))
    (ref55 : Marked I O D j z (σ 55) 0 (q*(q-1)*(q-2)*T)) :
    1536*a^2*q*(q-2)*(q-3)*T=0 := by
  have u : Marked I O D j z (pval σ (assemble tailH)) 0 0 :=
    (join (vanish p g pm ringH1) (join (vanish p g pm ringH2) (join (vanish p g pm ringH3) (join (vanish p g pm ringH4) (join (vanish p g pm ringH5) (join (vanish p g pm ringH6) (join (vanish p g pm ringH7) (anchor p σ))))))))
  have h1 := ((((p.num 1536).mul (ref54.mul (ref2.pow p 2) p) p).add (((((p.num 12288).neg).mul ref52 p).mul ((ref2.pow p 2).mul (ref42.pow p 2) p) p).add ((((p.num 6144).neg).mul ref43 p).mul (ref52.mul (ref2.pow p 2) p) p))).add ((((((p.num 3072).neg).mul ref53 p).mul (ref42.mul (ref2.pow p 2) p) p).add ((((p.num 1536).neg).mul ref2 p).mul (ref43.mul ref8 p) p)).add ((((p.num 5376).mul ref43 p).mul (ref4.mul (ref2.pow p 2) p) p).add (((p.num 6144).mul ref4 p).mul ((ref2.pow p 2).mul (ref42.pow p 2) p) p))))
  have h2 := (((((((p.num 3840).neg).mul ref4 p).mul ((ref2.pow p 2).mul (ref43.pow p 2) p) p).add (((((p.num 3072).neg).mul ref54 p).mul ((ref2.pow p 2).mul (ref42.pow p 2) p) p).add ((((p.num 1536).neg).mul ref43 p).mul (ref54.mul (ref2.pow p 2) p) p))).add ((((((p.num 1536).neg).mul ref55 p).mul (ref42.mul (ref2.pow p 2) p) p).add ((((p.num 768).neg).mul ref45 p).mul (ref4.mul (ref2.pow p 2) p) p)).add ((((p.num 1536).mul ref2 p).mul (ref8.mul (ref43.pow p 2) p) p).add (((p.num 1536).mul ref44 p).mul (ref53.mul (ref2.pow p 2) p) p)))).add ((((((p.num 1536).mul ref45 p).mul (ref52.mul (ref2.pow p 2) p) p).add (((p.num 3072).mul ref52 p).mul ((ref2.pow p 2).mul (ref43.pow p 2) p) p)).add (((((p.num 3840).neg).mul ref44 p).mul (ref4.mul (ref42.mul (ref2.pow p 2) p) p) p).add ((((p.num 3072).neg).mul ref2 p).mul (ref43.mul (ref8.mul (ref42.pow p 2) p) p) p))).add ((((((p.num 3072).neg).mul ref43 p).mul (ref53.mul (ref42.mul (ref2.pow p 2) p) p) p).add (((p.num 1536).mul ref2 p).mul (ref44.mul (ref8.mul ref42 p) p) p)).add ((((p.num 3072).mul ref44 p).mul (ref52.mul (ref42.mul (ref2.pow p 2) p) p) p).add (((p.num 4608).mul ref43 p).mul (ref4.mul ((ref2.pow p 2).mul (ref42.pow p 2) p) p) p)))))
  have v := (h1.add (h2.add (anchor p σ)))
  have val := pick (x:=headH) (y:=tailH) p v u zero
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at val
  convert val using 1
  ring

end QSR.Integration.Ord.AxisField.Lower.Scale0at
