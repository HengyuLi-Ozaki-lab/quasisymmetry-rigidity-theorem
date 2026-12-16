import FastZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace FaceZ


def ratio (h : Ready u m) (n j : ℕ) := torque h^n/k h^j

private theorem derivative_power (z : K) (nz : z ≠ 0) (n : ℕ) :
    δ (z^n) = z^n * ((n:K)*(δ z/z)) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul,mul_zero]
    simpa only [map_one] using δ.map_algebraMap (1:ℂ)
  | succ i ih =>
    rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ih,Nat.cast_succ]
    field_simp
    ring

theorem derivative_ratio (nt : torque h ≠ 0) (n j : ℕ) :
    δ (ratio h n j)=ratio h n j*((n:K)*speed h-(j:K)*X h) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have rel : ratio h n j*k h^j=torque h^n := div_mul_cancel₀ _ (pow_ne_zero _ nk)
  have d := congrArg δ rel
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_power _ nt,
    derivative_power _ nk,←rel] at d
  apply mul_left_cancel₀ (pow_ne_zero j nk)
  unfold speed X
  linear_combination d

def Free (h : Ready u m) (co : ConstantsIn O) : Prop :=
  ∀ n j : ℕ, 0<n → ∀ v : ResidueField O, Reduces O (ratio h n j) v → v≠0 →
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    Transcendental ℂ v

theorem free (co : ConstantsIn O) (tng : TangentT1 h O)
    (tw : Transcendental ℂ (W h)) (base : ∀ z ∈ FW1g h, z∈O)
    (nt : torque h≠0) {w x y : ResidueField O}
    (rw : Reduces O (W h) w) (rx : Reduces O (X h) x) (ry : Reduces O (speed h) y)
    (eq : Formula (constant h co) w x y) : Free h co := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have tr : Transcendental ℂ w := transN1r co tw base rw
  have nc : (m.a:ℂ)*(m.b:ℂ) ≠ 0 := by
    rw [←Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr m.laws.elliptic.ne'
  intro n j hn v rv nv
  intro alg
  obtain ⟨u,hu⟩ := rootN1o alg
  change putConstant co u=v at hu
  have hl : ratio h n j - algebraMap ℂ K u ∈ intrinsic h :=
    sub_mem (div_mem (pow_mem (torsion_mem h) n) (pow_mem (intrinsic_jets h 0).1 j))
      ((intrinsic h).algebraMap_mem u)
  have zero := rv.sub (co.specialize u)
  rw [hu,sub_self] at zero
  have sm : Reduces O (δ (ratio h n j-algebraMap ℂ K u)) 0 := (tng.2.2.2 _ hl 1).2 zero
  rw [map_sub,Derivation.map_algebraMap,sub_zero,derivative_ratio nt] at sm
  have eq0 := (rv.mul (((num O n).mul ry).sub ((num O j).mul rx))).unique sm
  have rel : algebraMap ℂ (ResidueField O) (-(j:ℂ))*x+
      algebraMap ℂ (ResidueField O) (n:ℂ)*y=0 := by
    rw [map_neg,map_natCast,map_natCast]
    linear_combination (mul_eq_zero.mp eq0).resolve_left nv
  exact (Nat.cast_ne_zero.mpr hn.ne') (independent nc tr eq _ _ rel).2


end FaceZ
end QSR.Integration.Ord.AxisField.Lower
