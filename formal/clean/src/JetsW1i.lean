import JointCases145
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

theorem jetW1i (still : Still75 h O η)
    {γ z : K} (mg : γ ∈ intrinsic h) (ng : γ ≠ 0) (mz : z ∈ intrinsic h)
    {y w : ResidueField O} (dg : Reduces O (η*δ γ/γ) (-y))
    (vz : Reduces O (γ*z) w) : Reduces O (γ*η*δ z) (y*w) := by
  have zero := still _ (mul_mem mg mz) (as_member vz)
  have a := zero.sub (dg.mul vz)
  rw [neg_mul,zero_sub,neg_neg] at a
  convert a using 1
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,←mul_assoc _ γ z,div_mul_cancel₀ _ ng]
  ring

theorem jet2W1i (still : Still75 h O η) (me : η∈intrinsic h) (ne : η ≠ 0)
    {γ z : K} (mg : γ ∈ intrinsic h) (ng : γ ≠ 0) (mz : z ∈ intrinsic h)
    {r y w : ResidueField O} (de : Reduces O (δ η) (-r))
    (dg : Reduces O (η*δ γ/γ) (-y))
    (vz : Reduces O (γ*z) w) :
    Reduces O (γ*η*δ z) (y*w) ∧ Reduces O (γ*η^2*δ (δ z)) ((y+r)*y*w) := by
  have j1 := jetW1i h still mg ng mz dg vz
  have de' : Reduces O (η*δ (γ*η)/(γ*η)) (-(y+r)) := by
    rw [neg_add]
    convert dg.add de using 1
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    field_simp
    ring
  have j2 := jetW1i h still (mul_mem mg me) (mul_ne_zero ng ne)
    (intrinsic_stable h _ mz) de' j1
  refine ⟨j1,?_⟩
  rwa [mul_assoc γ η η,←sq,←mul_assoc (y+r)] at j2

theorem xjetsW1i (still : Still75 h O η) (me : η∈intrinsic h) (ne : η≠0)
    (p : η*X h=1) {r : ResidueField O} (de : Reduces O (δ η) (-r)) :
    Reduces O (η^2*δ (X h)) r ∧ Reduces O (η^3*δ (δ (X h))) (2*r^2) := by
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := low (first_coords h).2.2.2
  have dp : Reduces O (η*δ η/η) (-r) := by rw [mul_div_cancel_left₀ _ ne];exact de
  obtain ⟨v,w⟩ := jet2W1i h still me ne me ne mx de dp
    (show Reduces O (η*X h) 1 by rw [p];exact Reduces.one O)
  rw [←sq,mul_one] at v
  rw [←pow_succ',mul_one,←two_mul,mul_assoc,←sq] at w
  exact ⟨v,w⟩

end QSR.Integration.Ord.AxisField.Lower
