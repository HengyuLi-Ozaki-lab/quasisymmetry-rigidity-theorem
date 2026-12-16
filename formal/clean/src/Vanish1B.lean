import Energy1B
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

variable {L M R S F z Q v e : ResidueField O}
theorem finite (co : ConstantsIn O) (g : LogW1e h O η)
    (hc : Pair74 h O η 1 c 0) (hF : Pair74 h O η 1 F 0)
    (hL : Pair74 h O η 1 L 0) (hM : Pair74 h O η 1 M 0)
    (hR : Pair74 h O η 1 R 0) (hS : Pair74 h O η 1 S 0)
    (hz : Pair74 h O η 1 z (4*Q)) (hv : Pair74 h O η 1 v e)
    (g1 : z*e=2*c*v-c*F*z) (nQ : Q≠0) (nc : c≠0) (nz : z≠0) (iQ : Q=z+c)
    (p : (18*z-6*c)*v^2+(-2*F*z^2+L*z)*v+(F*M*z^2+R*z+S)=0) :
    F=0 ∧ v=0 ∧ R=0 ∧ S=0 := by
  have h0 := findF co g hc hF hL hM hR hS hz hv g1 nQ nc iQ p
  simp only [h0,mul_zero,zero_mul,zero_add,sub_zero] at p g1
  have hQ : Pair74 h O η 1 Q (4*Q) := by
    rw [iQ] at hz ⊢
    simpa only [add_zero] using hz.add hc
  have t := divPair79 (hQ.times (square hv)) hz nz
  have hy : Pair74 h O η 1 (Q*v^2/z) 0 := by
    convert t using 1
    symm
    apply div_eq_zero_iff.mpr
    left
    linear_combination 2*Q*v*g1-4*Q*v^2*iQ
  have u := shadow co g hc hy hL hR hS hz nc iQ (by field_simp) p
  have nv : v=0 := by
    by_contra nev
    exact div_ne_zero (mul_ne_zero nQ (pow_ne_zero 2 nev)) nz u
  simp only [nv,zero_pow (by decide : 2≠0),mul_zero,zero_add] at p
  exact ⟨h0,nv,tail co g hR hS hz nQ p⟩

end QSR.Integration.Ord.AxisField.Lower.Bounded1
