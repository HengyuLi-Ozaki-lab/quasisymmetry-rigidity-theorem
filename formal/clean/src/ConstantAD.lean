import LimitAD
import PackAD
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace EqualAD
open FaceZ




variable {F : Type} [Field F] [Algebra ℂ F] {V : ValuationSubring F}
    {L : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ t : F}


variable [CharZero F] {w x y t : F}
theorem rigid {a b l p q r k0 k1 k2 k3 k4 k5 k6 : ℂ} (na : a≠0) (nb : b≠0)
    (nt : t≠0) (one : RankOne D w) (dw : D w= -algebraMap ℂ F (a*b)-w^2)
    (dt : D t=t*(y-x))
    (init : Leading (algebraMap ℂ F a) (algebraMap ℂ F b) (algebraMap ℂ F l) (algebraMap ℂ F p) (algebraMap ℂ F q) (algebraMap ℂ F r) (algebraMap ℂ F k0) (algebraMap ℂ F k1) (algebraMap ℂ F k2) (algebraMap ℂ F k3) (algebraMap ℂ F k4) (algebraMap ℂ F k5) (algebraMap ℂ F k6) w x y t (D x) (D y)) :
    y=x ∧ ∃ Z : ℂ, Z≠0 ∧ algebraMap ℂ F Z*t^2=1 := by
  let z := (t^2)⁻¹
  have rel : z*t^2=1 := inv_mul_cancel₀ (pow_ne_zero _ nt)
  have dz : D z=2*z*(x-y) := by
    unfold z
    rw [Derivation.leibniz_inv,smul_eq_mul,pow_two t,Derivation.leibniz D t,smul_eq_mul,dt]
    field_simp
    <;> ring
  have b0 := algebraicPack na nt rel dz init
  obtain ⟨Z,hZ⟩ := constant one (mul_ne_zero na nb) dw b0
  have nz : z≠0 := inv_ne_zero (pow_ne_zero _ nt)
  have v := dz
  rw [←hZ,Derivation.map_algebraMap] at v
  have nz' : algebraMap ℂ F Z≠0 := by rwa [hZ]
  have eq := (mul_eq_zero.mp v.symm).resolve_left
    (mul_ne_zero (by norm_num) nz')
  exact ⟨(sub_eq_zero.mp eq).symm,Z,(map_ne_zero _).mp nz',by rwa [hZ]⟩

end EqualAD
end QSR.Integration.Ord.AxisField.Lower
