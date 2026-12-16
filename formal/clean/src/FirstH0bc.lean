import RowH0bc
import FirstR0bc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Slow0bc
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

open Scale0at (Known vanish)
variable {j : ℕ} {z : K} {I : IntermediateField ℂ K} {D : Derivation ℂ K K}
variable {q w x t P T : ResidueField O} {L : ℕ→ResidueField O}

theorem cleanH : isRing restH=true := by decide +kernel

theorem leadingH (p : Probe I O s D j z q) (g : ∀ i, Known I O D j z (σ i))
    (pm : Marked I O D j z (σ 0) 0 0)
    (zero : pval σ rowH=0)
    (label : ∀ i, 2 ≤ i → i ≤ 16 → Marked I O D j z (σ i) (L i) 0)
    (ref41 : Marked I O D j z (σ 41) w 0)
    (ref42 : Marked I O D j z (σ 42) x 0)
    (ref43 : Marked I O D j z (σ 43) 0 0)
    (ref52 : Marked I O D j z (σ 52) t T)
    (ref53 : Marked I O D j z (σ 53) 0 (-w*(q*T)))
    (ref54 : Marked I O D j z (σ 54) 0 (-w*(q*(-w*(q*T)))))
    (sq : w^2= -(L 2*L 3)) (hx : 2*x=w) (eq0 : rootRow L w x=0)
    : -12*L 2^2*w^2*q^2*T=0 := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  have ref2 := label 2 (by decide) (by decide)
  have ref3 := label 3 (by decide) (by decide)
  have ref4 := label 4 (by decide) (by decide)
  have ref5 := label 5 (by decide) (by decide)
  have ref6 := label 6 (by decide) (by decide)
  have ref7 := label 7 (by decide) (by decide)
  have ref8 := label 8 (by decide) (by decide)
  have ref9 := label 9 (by decide) (by decide)
  have ref10 := label 10 (by decide) (by decide)
  have ref11 := label 11 (by decide) (by decide)
  have ref12 := label 12 (by decide) (by decide)
  have ref13 := label 13 (by decide) (by decide)
  have ref14 := label 14 (by decide) (by decide)
  have ref15 := label 15 (by decide) (by decide)
  have a : Marked I O D j z (pval σ firstH) _ _ := (((((((p.num 36).mul (ref2.pow p 3) p).add ((((p.num 96).neg).mul (ref9.mul (ref2.pow p 3) p) p).add (((p.num 72).neg).mul (ref6.mul (ref2.pow p 3) p) p))).add ((((p.num 12).neg).mul (ref54.mul (ref2.pow p 2) p) p).add (((p.num 36).mul (ref12.mul (ref2.pow p 3) p) p).add ((((p.num 96).neg).mul ref2 p).mul (ref11.mul (ref41.pow p 2) p) p)))).add ((((((p.num 60).neg).mul ref2 p).mul (ref8.mul (ref41.pow p 2) p) p).add (((((p.num 48).neg).mul ref4 p).mul ((ref2.pow p 2).mul (ref42.pow p 2) p) p).add ((((p.num 42).neg).mul ref43 p).mul (ref4.mul (ref2.pow p 2) p) p))).add ((((((p.num 36).neg).mul ref13 p).mul (ref41.mul (ref2.pow p 2) p) p).add ((((p.num 21).neg).mul ref4 p).mul ((ref2.pow p 2).mul (ref41.pow p 2) p) p)).add (((((p.num 18).neg).mul ref7 p).mul (ref42.mul (ref2.pow p 2) p) p).add ((((p.num 12).neg).mul ref2 p).mul ((ref3.pow p 2).mul (ref8.pow p 2) p) p))))).add (((((((p.num 12).neg).mul ref3 p).mul (ref14.mul (ref2.pow p 2) p) p).add (((((p.num 12).neg).mul ref53 p).mul (ref41.mul (ref2.pow p 2) p) p).add ((((p.num 6).neg).mul (ref2.pow p 3) p).mul ((ref3.pow p 2).mul (ref4.pow p 2) p) p))).add (((((p.num 3).neg).mul ref5 p).mul ((ref2.pow p 2).mul (ref41.pow p 2) p) p).add (((((p.num 3).neg).mul ref2 p).mul ((ref7.pow p 2).mul (ref41.pow p 2) p) p).add (((p.num 9).mul ref5 p).mul (ref3.mul (ref2.pow p 3) p) p)))).add (((((p.num 12).mul ref2 p).mul (ref43.mul ref8 p) p).add ((((p.num 12).mul ref3 p).mul (ref8.mul (ref2.pow p 2) p) p).add (((p.num 15).mul ref3 p).mul ((ref2.pow p 2).mul (ref7.pow p 2) p) p))).add (((((p.num 21).mul ref3 p).mul (ref4.mul (ref2.pow p 3) p) p).add (((p.num 24).mul ref2 p).mul (ref14.mul (ref41.pow p 2) p) p)).add ((((p.num 24).mul ref3 p).mul (ref11.mul (ref2.pow p 2) p) p).add (((p.num 24).mul ref3 p).mul ((ref8.pow p 2).mul (ref41.pow p 2) p) p)))))).add (((((((p.num 24).mul ref53 p).mul (ref42.mul (ref2.pow p 2) p) p).add ((((p.num 48).mul ref43 p).mul (ref52.mul (ref2.pow p 2) p) p).add (((p.num 48).mul ref52 p).mul ((ref2.pow p 2).mul (ref41.pow p 2) p) p))).add ((((p.num 72).mul ref7 p).mul (ref41.mul (ref2.pow p 2) p) p).add ((((p.num 96).mul ref52 p).mul ((ref2.pow p 2).mul (ref42.pow p 2) p) p).add (((p.num 108).mul ref10 p).mul (ref41.mul (ref2.pow p 2) p) p)))).add ((((((p.num 72).neg).mul ref52 p).mul (ref41.mul (ref42.mul (ref2.pow p 2) p) p) p).add (((((p.num 36).neg).mul ref2 p).mul (ref6.mul (ref8.mul (ref41.pow p 2) p) p) p).add ((((p.num 24).neg).mul ref6 p).mul (ref52.mul ((ref2.pow p 2).mul (ref41.pow p 2) p) p) p))).add ((((((p.num 24).neg).mul ref8 p).mul (ref52.mul ((ref2.pow p 2).mul (ref3.pow p 2) p) p) p).add ((((p.num 6).neg).mul ref3 p).mul (ref4.mul (ref6.mul (ref2.pow p 3) p) p) p)).add (((((p.num 6).neg).mul ref3 p).mul ((ref2.pow p 2).mul ((ref4.pow p 2).mul (ref41.pow p 2) p) p) p).add (((p.num 6).mul ref4 p).mul (ref52.mul ((ref2.pow p 3).mul (ref3.pow p 2) p) p) p))))).add ((((((p.num 12).mul ref3 p).mul (ref6.mul (ref52.mul (ref2.pow p 3) p) p) p).add ((((p.num 18).mul ref6 p).mul (ref7.mul (ref41.mul (ref2.pow p 2) p) p) p).add (((p.num 24).mul ref4 p).mul (ref8.mul ((ref2.pow p 2).mul (ref3.pow p 2) p) p) p))).add ((((p.num 30).mul ref4 p).mul (ref6.mul ((ref2.pow p 2).mul (ref41.pow p 2) p) p) p).add ((((p.num 30).mul ref4 p).mul (ref41.mul (ref42.mul (ref2.pow p 2) p) p) p).add (((p.num 36).mul ref2 p).mul (ref3.mul (ref15.mul ref41 p) p) p)))).add (((((p.num 36).mul ref2 p).mul (ref8.mul (ref41.mul ref42 p) p) p).add (((((p.num 54).neg).mul (ref2.mul ref3 p) p).mul (ref7.mul (ref8.mul ref41 p) p) p).add ((((p.num 36).neg).mul (ref3.mul ref7 p) p).mul (ref52.mul (ref41.mul (ref2.pow p 2) p) p) p))).add ((((((p.num 12).neg).mul (ref2.mul ref3 p) p).mul (ref4.mul (ref8.mul (ref41.pow p 2) p) p) p).add (((p.num 6).mul (ref3.mul ref4 p) p).mul (ref52.mul ((ref2.pow p 2).mul (ref41.pow p 2) p) p) p)).add ((((p.num 12).mul (ref2.mul ref3 p) p).mul (ref8.mul (ref52.mul (ref41.pow p 2) p) p) p).add (((p.num 36).mul (ref3.mul ref4 p) p).mul (ref7.mul (ref41.mul (ref2.pow p 2) p) p) p)))))))
  have b := a.add (vanish p g pm cleanH)
  change pval σ firstH + pval σ (.mul (.atom 0) restH)=0 at zero
  rw [zero] at b
  have e := b.unique p.zero
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,mul_zero,zero_mul,zero_add,add_zero,
    zero_sub,neg_zero,zero_pow (by decide : (2:ℕ)≠0)] at e

  have xx : x=w/2 := by linear_combination hx/2
  unfold rootRow at eq0
  rw [xx] at e eq0
  linear_combination e - 6*L 2*T*eq0 - 24*L 2^2*T*sq

end QSR.Integration.Ord.AxisField.Lower.Slow0bc
