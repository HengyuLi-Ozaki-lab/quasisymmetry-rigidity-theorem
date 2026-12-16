import Cert0ao
import Locus0ao
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Finite0ao
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}

variable {α r N η : ℝ} {z : K}

theorem Balance.finish (g : Balance h O z r α N η)
    (l p5 p6 p7 p8 : ℝ)
    (eq : let Y := mass h
          let a := realInclusion m.a
          let c := q68 h
          let R := realInclusion r
          4*a^2*z^2 + U₀ h*(z*first Y a (realInclusion l) (realInclusion p7) R z +
            U₀ h*second Y a c (realInclusion l) (realInclusion p5) (realInclusion p6)
             (realInclusion p7) (realInclusion p8) R z (U₀ h))=0) : False := by
  let Y : O := ⟨_,g.y⟩
  let t : O := ⟨_,as_member g.su⟩
  let u : O := ⟨_,as_member g.sz⟩
  let c : O := ⟨_,c_mem h g.co⟩
  let φ : ℝ → O := fun x => ⟨_,real_mem g.co x⟩
  let A := first (mass h) (realInclusion m.a) (realInclusion l) (realInclusion p7)
    (realInclusion r) z
  let B := second (mass h) (realInclusion m.a) (q68 h)
    (realInclusion l) (realInclusion p5) (realInclusion p6) (realInclusion p7)
    (realInclusion p8) (realInclusion r) z (U₀ h)
  have ma : A∈O := by
    have t0 := (first Y (φ m.a) (φ l) (φ p7) (φ r) u).property
    change O.subtype (first Y (φ m.a) (φ l) (φ p7) (φ r) u)∈O at t0
    simp only [first,map_add,map_mul,map_pow,map_ofNat,map_sub] at t0
    exact t0
  have mb : B∈O := by
    have t0 := (second Y (φ m.a) c (φ l) (φ p5) (φ p6) (φ p7) (φ p8) (φ r) u t).property
    change O.subtype (second Y (φ m.a) c (φ l) (φ p5) (φ p6) (φ p7) (φ p8) (φ r) u t)∈O at t0
    simp only [second,map_add,map_mul,map_pow,map_ofNat,map_sub,map_neg] at t0
    exact t0
  change 4*(realInclusion m.a)^2*z^2+U₀ h*(z*A+U₀ h*B)=0 at eq
  have clean : realInclusion (4*m.a^2*α)= -(z*A+U₀ h*B) := by
    apply mul_left_cancel₀ (NZ h)
    rw [g.sq] at eq
    rw [map_mul,map_mul,map_pow,map_ofNat]
    linear_combination eq
  have z0 : 4*m.a^2*α=0 := by
    apply constant_zero g.co
    rw [clean]
    simpa only [zero_add,neg_zero] using ((smulW1f g.sz ma).add (smulW1f g.su mb)).neg
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 m.a_ne)) g.na z0

end QSR.Integration.Ord.AxisField.Lower.Finite0ao
