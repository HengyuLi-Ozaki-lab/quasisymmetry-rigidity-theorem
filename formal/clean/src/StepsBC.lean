import PinnedBC
import DefsAV
import RestBAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PivotBC
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M ξ : ResidueField O} {s : ℂ}
open TestAL RawAP JointAR StationAV

variable {z U₀ Z₀ K₁ P₀ c₀ a R S h₁ k₁ r d e₁ : K}

noncomputable def remB (z U₀ Z₀ : K) :=
  -(2*(z+2)*U₀+(z+8)*Z₀)/4

noncomputable def middle (η P₀ c₀ a r S R : K) :=
  (η*δ c₀+(8-P₀)*c₀+a*r-S+4*R)/4

noncomputable def lag (η z r U₀ Z₀ K₁ : K) :=
  (η*δ r+(8-z)*r+2*U₀+Z₀+4*K₁)/4

theorem fromB (hb : Bx z*U₀+By z*(Z₀+4*U₀)=16*η*c₀) :
    Z₀-4*U₀=η*c₀+(z-2)*remB z U₀ Z₀ := by
  unfold Bx By at hb
  unfold remB
  linear_combination hb/16

theorem shift (de : δ η= -P₀) (dz : η*δ z=z*(2-z)+η*a)
    (eb : Z₀-4*U₀=η*c₀+(z-2)*r)
    (du : η*δ U₀=Z₀+(z-2)*K₁+η*R)
    (ds : η*δ Z₀= -2*z*U₀-(z+2)*Z₀+4*K₁+η*S) :
    K₁-9*U₀=η*middle η P₀ c₀ a r S R+(z-2)*lag η z r U₀ Z₀ K₁ := by
  have eq := congrArg δ eb
  simp only [map_sub,map_add,Derivation.leibniz,smul_eq_mul,de,Fast.derivative_numeral δ 2,
    Fast.derivative_numeral δ 4] at eq
  unfold middle lag
  linear_combination (-ds+4*du+η*eq+8*eb+r*dz)/4

theorem eliminate (de : δ η= -P₀) (dz : η*δ z=z*(2-z)+η*a)
    (eb : Z₀-4*U₀=η*c₀+(z-2)*r)
    (ek : K₁-9*U₀=η*d+(z-2)*e₁)
    (du : η*δ U₀=Z₀+(z-2)*K₁+η*R)
    (dk : η*δ K₁=4*K₁+(z-2)*h₁+η*k₁) :
    (z-2)*(h₁-9*K₁-9*r-η*δ e₁+(z+4)*e₁)=
      η*(η*δ d-(P₀+4)*d+a*e₁-k₁+9*R+9*c₀) := by
  have eq := congrArg δ ek
  simp only [map_sub,map_add,Derivation.leibniz,smul_eq_mul,de,Fast.derivative_numeral δ 2,
    Fast.derivative_numeral δ 9] at eq
  linear_combination η*eq-dk+9*du-4*ek+9*eb+e₁*dz

theorem rate (ne : η≠0) (de : δ η= -P₀) (dz : η*δ z=z*(2-z)+η*a) :
    η*δ ((z-2)/η)=(P₀-z)*((z-2)/η)+a := by
  have ez : z-2=η*((z-2)/η) := (mul_div_cancel₀ _ ne).symm
  have eq := congrArg δ ez
  rw [map_sub,Fast.derivative_numeral,Derivation.leibniz,smul_eq_mul,smul_eq_mul,de] at eq
  apply mul_left_cancel₀ ne
  linear_combination -η*eq+dz-z*ez

end QSR.Integration.Ord.AxisField.Lower.PivotBC
