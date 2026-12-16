import Res1B
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack EulerAV
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 680000000
set_option maxRecDepth 184000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {i j k : ℤ} {n p : ℕ} {x y a b c d f r s : ResidueField O}

variable {L M R S F z Q v e u₁ : ResidueField O}
theorem diffs (h₁ : Pair74 h O η 1 x a) (h₂ : Pair74 h O η 1 y b) :
    Pair74 h O η 1 (x-y) (a-b) := by
  rw [sub_eq_add_neg,sub_eq_add_neg];exact h₁.add (negPair74 h₂)

theorem square (h₁ : Pair74 h O η 1 x a) :
    Pair74 h O η 1 (x^2) (2*x*a) := by
  convert h₁.times h₁ using 1 <;> ring

theorem int (h : Ready u m) (O : ValuationSubring K) (η : K) (n : ℕ) [n.AtLeastTwo] :
    Pair74 h O η 1 (OfNat.ofNat n : ResidueField O) 0 :=
  CubicI.pn _ _ _ n

theorem findF (co : ConstantsIn O) (g : LogW1e h O η)
    (hc : Pair74 h O η 1 c 0) (hF : Pair74 h O η 1 F 0)
    (hL : Pair74 h O η 1 L 0) (hM : Pair74 h O η 1 M 0)
    (hR : Pair74 h O η 1 R 0) (hS : Pair74 h O η 1 S 0)
    (hz : Pair74 h O η 1 z (4*Q)) (hv : Pair74 h O η 1 v e)
    (g1 : z*e=2*c*v-c*F*z) (nQ : Q≠0) (nc : c≠0) (iQ : Q=z+c)
    (p : (18*z-6*c)*v^2+(-2*F*z^2+L*z)*v+(F*M*z^2+R*z+S)=0) :
    F=0 := by
  have hQ : Eigen h O η 1 Q := by
    unfold Eigen
    simpa only [iQ,add_zero,Int.cast_one,mul_one] using hz.add hc
  refine elim co g (.cst hc) (.cst hF) (.cst hL) (.cst hM) (.cst hR) (.cst hS)
    hQ nQ nc (by rw [iQ,add_sub_cancel_right]) p ?_
  have a := diffs ((int h O η 18).times hz) ((int h O η 6).times hc)
  have b := (((negPair74 (int h O η 2)).times hF).times (square hz)).add (hL.times hz)
  have d := (((hF.times hM).times (square hz)).add (hR.times hz)).add hS
  have t := (((a.times (square hv)).add (b.times hv)).add d).zeroLogW1e g p
  linear_combination z*t-(2*(18*z-6*c)*v+(-2*F*z^2+L*z))*g1

end QSR.Integration.Ord.AxisField.Lower.Bounded1
