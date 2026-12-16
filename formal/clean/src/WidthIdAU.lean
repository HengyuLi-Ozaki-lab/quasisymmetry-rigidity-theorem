import WaveAU
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAU
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK RawAP


noncomputable def offset (η P W T S N Z : K) :=
  ((N-P-2)*Z+2*S*W-S*η*δ W)/T-2*W*δ W

theorem identityW (η P W T S A N Z : K) (nt : T≠0)
    (e : T*(δ W+W^2+A)=S+η*(Z-S*W))
    (de : δ η = -P) (dt : η*δ T=(2-P)*T) (ds : δ S=0) (da : δ A=0)
    (dz : η*δ Z=Z*(N-P)) :
    δ W-(S/T-W^2-A)=η*((Z-S*W)/T) ∧
    η*δ (δ W)=(P-2)*(S/T)+η*offset η P W T S N Z ∧
    η^2*δ (δ (δ W))=(η*δ P+2*P^2-6*P+4)*(S/T)+η*(η*δ (offset η P W T S N Z)) := by
  have derivative := congrArg (fun x => η*δ x) e
  simp only [sq,Derivation.leibniz,map_add,map_sub,smul_eq_mul,de,ds,da] at derivative
  have second : T*(η*δ (δ W))=(P-2)*S+η*T*offset η P W T S N Z := by
    unfold offset
    rw [mul_sub, mul_assoc η T, mul_div_cancel₀ _ nt]
    linear_combination derivative - (δ W+W^2+A)*dt - (2-P)*e + η*dz
  refine ⟨?_,?_,?_⟩
  · field_simp
    linear_combination e
  · apply mul_left_cancel₀ nt
    rw [mul_add,mul_left_comm T (P-2),mul_div_cancel₀ _ nt]
    linear_combination second
  · let R := offset η P W T S N Z
    have third := congrArg (fun x => η*δ x) second
    simp only [Derivation.leibniz,map_add,map_sub,smul_eq_mul,de,ds,Fast.derivative_numeral δ 2] at third
    apply mul_left_cancel₀ nt
    rw [mul_add,mul_left_comm T (η*δ P+2*P^2-6*P+4),mul_div_cancel₀ _ nt]
    linear_combination third - (2-2*P)*second - (η*δ (δ W)-η*R)*dt

end QSR.Integration.Ord.AxisField.Lower.RawAU
