import Assembly94
/-! On the large isotropic coordinate the curvature factor has
zero logarithmic rate in residue. Compare the actual lifts. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem rate95 (h : Ready u m) {O : ValuationSubring K} {η Z : K}
    (g : Tangent69 h O η) (sx : Reduces O (η*X h) 0) (mZ : Z ∈ intrinsic h)
    {x d : ResidueField O} (nx : x ≠ 0) (rZ : Reduces O ((k h)⁻¹^2*Z) x)
    (dx : Pair74 h O η 1 x (x*d)) : Reduces O (η*δ Z/Z) d := by
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have nz : Z ≠ 0 := right_ne_zero_of_mul (rZ.nonzero nx)
  obtain ⟨l,rl⟩ : ∃ l, Reduces O (η*δ Z/Z) l :=
    ⟨_,Reduces.self (⟨_,g.log Z mZ⟩ : O)⟩
  have p : Pair74 h O η 1 x (x*l) := by
    refine ⟨_,mul_mem (pow_mem (inv_mem mk) 2) mZ,by rw [one_mul];exact rZ,?_⟩
    have q := rZ.mul (rl.sub (sx.add sx))
    rw [zero_add,sub_zero,mul_assoc ((k h)⁻¹^2) Z,mul_sub Z,mul_div_cancel₀ _ nz] at q
    rw [one_mul,Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_inv]
    convert q using 1
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,X,div_eq_mul_inv]
    ring
  rw [← mul_left_cancel₀ nx (p.unique79 g dx)]
  exact rl

end QSR.Integration.Ord.AxisField.Lower
