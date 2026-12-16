import TableAQ
import LiftAQ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FourthAQ
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 680000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [_root_.Field F]


theorem changeCD (i u b l p q r w : F) (ii : i^2 = -1) (nu : u≠0) :
    corrC u i b l p q r w = constC (i*u) b l p q r w ∧
    corrD u i b l p q r w = constD (i*u) b (2*u) l p q r w := by
  have hi : -i=i⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [neg_mul,←sq,ii,neg_neg]
  have a : 2*b*r/(i*u) = -(2*b*r*i/u) := by
    rw [div_eq_mul_inv,mul_inv,←hi]
    ring
  have d : 6*(2*u)*q/(i*u) = -12*i*q := by
    rw [div_eq_mul_inv,mul_inv,←hi]
    field_simp
    <;>ring
  unfold corrC corrD constC constD
  rw [a,d]
  constructor <;> ring

theorem actual_spec {σ : ℕ → K} (e : Env O σ) {a S : K}
    (ha : σ 1*σ 2=a) (hs : 2*σ 2=S) :
    actual σ = f (σ 6) (σ 0) (σ 10) (S/σ 0^2)
      (σ 1*(σ 14-4*σ 13)/2) (σ 1*σ 13/2) (a*σ 12)
      (constC a (σ 12) (σ 13) (σ 15) (σ 16) (σ 17) (σ 10))
      (constD a (σ 12) S (σ 13) (σ 15) (σ 16) (σ 17) (σ 10)) := by
  have nu := right_ne_zero_of_mul (show σ 0*σ 2 ≠ 0 from e.nz)
  obtain ⟨h₁,h₂⟩ := changeCD _ (σ 2) (σ 12) (σ 13) (σ 15) (σ 16) (σ 17) (σ 10) e.sq nu
  dsimp only [actual]
  rw [h₁,h₂,ha,hs]

end QSR.Integration.Ord.AxisField.Lower.FourthAQ
