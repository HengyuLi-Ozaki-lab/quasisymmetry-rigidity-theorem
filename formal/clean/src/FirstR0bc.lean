import RowR0bc
import Known0at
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

noncomputable def rootRow {F : Type} [_root_.Field F] (L : ℕ→F) (w x : F) : F :=
  L 2^2*L 3^2*L 4 + 2*L 2^2*L 3*L 6 - 4*L 2^2*L 3 - 4*L 2*L 3^2*L 8 +
    L 2*L 3*L 4*w^2 - 6*L 2*L 3*L 7*w - 4*L 2*L 6*w^2 - 4*L 2*w^2 +
    12*L 2*w*x + 2*L 3*L 8*w^2

theorem cleanR : isRing restR=true := by decide +kernel

theorem leadingR (p : Probe I O s D j z q) (g : ∀ i, Known I O D j z (σ i))
    (pm : Marked I O D j z (σ 0) 0 0)
    (zero : pval σ rowR=0)
    (label : ∀ i, 2 ≤ i → i ≤ 16 → Marked I O D j z (σ i) (L i) 0)
    (ref41 : Marked I O D j z (σ 41) w 0)
    (ref42 : Marked I O D j z (σ 42) x P)
    (ref43 : Marked I O D j z (σ 43) 0 (-w*(q*P)))
    : rootRow L w x=0 ∧ -4*L 2*w*(q-3)*P=0 := by
  have ref2 := label 2 (by decide) (by decide)
  have ref3 := label 3 (by decide) (by decide)
  have ref4 := label 4 (by decide) (by decide)
  have ref6 := label 6 (by decide) (by decide)
  have ref7 := label 7 (by decide) (by decide)
  have ref8 := label 8 (by decide) (by decide)
  have a : Marked I O D j z (pval σ firstR) _ _ := ((((((p.num 4).neg).mul (ref2.mul (ref41.pow p 2) p) p).add (((p.num 4).neg).mul (ref3.mul (ref2.pow p 2) p) p)).add (((p.num 4).mul (ref2.mul ref43 p) p).add ((ref4.mul ((ref2.pow p 2).mul (ref3.pow p 2) p) p).add ((((p.num 4).neg).mul ref2 p).mul (ref6.mul (ref41.pow p 2) p) p)))).add ((((((p.num 4).neg).mul ref2 p).mul (ref8.mul (ref3.pow p 2) p) p).add ((((p.num 2).mul ref3 p).mul (ref6.mul (ref2.pow p 2) p) p).add (((p.num 2).mul ref3 p).mul (ref8.mul (ref41.pow p 2) p) p))).add ((((p.num 12).mul ref2 p).mul (ref41.mul ref42 p) p).add (((ref2.mul ref3 p).mul (ref4.mul (ref41.pow p 2) p) p).add ((((p.num 6).neg).mul ref2 p).mul (ref3.mul (ref7.mul ref41 p) p) p)))))
  have b := a.add (vanish p g pm cleanR)
  change pval σ firstR + pval σ (.mul (.atom 0) restR)=0 at zero
  rw [zero] at b
  have e := b.unique p.zero
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,mul_zero,zero_mul,zero_add,add_zero,
    zero_sub,neg_zero,zero_pow (by decide : (2:ℕ)≠0)] at e

  have c := b.rx.unique (Reduces.zero O)
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,mul_zero,zero_mul,zero_add,add_zero] at c
  constructor
  · unfold rootRow
    linear_combination c
  · linear_combination e

end QSR.Integration.Ord.AxisField.Lower.Slow0bc
