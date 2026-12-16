import Null2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {p : ResidueField O}

theorem rates2g (a : Tangent69 h O (X h)⁻¹) (curv : Reduces O ((X h)⁻¹^2*δ (X h)) p)
    {z : K} (mz : z ∈ intrinsic h) (nz : z ≠ 0) (mem : z⁻¹ ∈ O) :
    let η := (X h)⁻¹
    ∃ l d g i : ResidueField O,
      Reduces O z⁻¹ l ∧ Reduces O (z⁻¹*z) 1 ∧ Reduces O (z⁻¹*η*δ z) d ∧
      Reduces O (z⁻¹*η^2*δ (δ z)) g ∧ Reduces O (z⁻¹*η^3*δ (δ (δ z))) i ∧
      Pair74 h O η 1 l (-l*d) ∧ Pair74 h O η 1 d (g-(p+d)*d) ∧
      Pair74 h O η 1 g (i-(2*p+d)*g) := by
  intro η
  have red (w : K) (mw : w ∈ O) : ∃ t, Reduces O w t := ⟨_,Reduces.self (⟨_,mw⟩ : O)⟩
  have unit : Reduces O (z⁻¹*z) 1 := by rw [inv_mul_cancel₀ nz];exact Reduces.one O
  have integ := mult_jet70 h a mz (as_member unit)
  obtain ⟨l,hl⟩ := red _ mem
  obtain ⟨d,hd⟩ := red _ (integ 1)
  obtain ⟨g,hg⟩ := red _ (integ 2)
  obtain ⟨i,hi⟩ := red _ (integ 3)
  change Reduces O (z⁻¹*η^1*δ z) d at hd
  change Reduces O (z⁻¹*η^2*δ (δ z)) g at hg
  change Reduces O (z⁻¹*η^3*δ (δ (δ z))) i at hi
  rw [pow_one] at hd
  have dz : δ z⁻¹ = -(z⁻¹^2*δ z) := by
    rw [Derivation.leibniz_inv,smul_eq_mul];ring
  have dx : δ η = -(η^2*δ (X h)) := by
    unfold η
    rw [Derivation.leibniz_inv,smul_eq_mul];ring
  have two : Reduces O (2:K) 2 :=
    ⟨(2:O),map_ofNat O.subtype 2,map_ofNat _ 2⟩
  refine ⟨l,d,g,i,hl,unit,hd,hg,hi,?_,?_,?_⟩
  · refine ⟨_,inv_mem mz,by rw [one_mul];exact hl,?_⟩
    rw [one_mul,dz]
    convert hl.neg.mul hd using 1
    ring
  · refine ⟨_,mul_mem (mul_mem (inv_mem mz) a.inside) (intrinsic_stable h _ mz),
      by rw [one_mul];exact hd,?_⟩
    rw [one_mul,Derivation.leibniz,Derivation.leibniz,dz,dx]
    simp only [smul_eq_mul]
    convert hg.sub ((curv.add hd).mul hd) using 1
    unfold η
    ring
  · refine ⟨_,mul_mem (mul_mem (inv_mem mz) (pow_mem a.inside 2))
      (intrinsic_stable h _ (intrinsic_stable h _ mz)),by rw [one_mul];exact hg,?_⟩
    rw [one_mul,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz_pow,dz,dx]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one]
    convert hi.sub (((two.mul curv).add hd).mul hg) using 1
    unfold η
    ring

end QSR.Integration.Ord.AxisField.Lower
