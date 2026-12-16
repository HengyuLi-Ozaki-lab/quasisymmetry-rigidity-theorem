import Data110
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {O : ValuationSubring K} {ρ E T V U F L G N σ : K} {e t g : ResidueField O}
variable {C : K}

theorem exact111 (s : Seed110 O ρ E T V U F L G σ e t g)
    (dt : ρ*δ T=U-T^2-(V-1)*T)
    (dv : ρ*δ V=F-(1+2*(V-1))*V)
    (du : ρ*δ U=L-(T+2*(V-1))*U)
    (dg : ρ*δ G=(-(V-1+T)+E*C)*G) :
    let B := V+T+G
    let M := 2*B+G*T+2*T*(T+1)
    let p := (V+2*T+U+G)/E
    let w := (F-L+V*T-U+G*V)/E
    let f := (T*F+2*V*U+L)/E
    let y := (ρ*δ B+(1+T+2*(V-1))*B)/E
    let x := ρ*δ p+(2-V)*p-C*G
    (2*y=x+w+(T+2*V-1)*p+2*C*G) ∧
    (2*((V-1)*(M/E))=(1+T)*x+(T-1)*w+(T^2+2*T*V-2*T+6*V-5)*p-2*f) := by
  intro B M p w f y x
  have ne := s.ne
  have dx : x=((F-(1+2*(V-1))*V) + 2*(U-T^2-(V-1)*T) +
       (L-(T+2*(V-1))*U) - (V-1+T)*G)/E := by
    unfold x p
    rw [deriv_div δ _ _ ne]
    have a : δ (2*T)=2*δ T := by
      rw [Derivation.leibniz,show δ 2 = 0 from derivative_numeral δ 2,
          smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
    simp only [map_add,a]
    rw [← mul_div_assoc, show ρ*((δ V+2*δ T+δ U+δ G)*E-(V+2*T+U+G)*δ E)/E^2 =
      ((ρ*δ V+2*(ρ*δ T)+ρ*δ U+ρ*δ G)*E-(V+2*T+U+G)*(ρ*δ E))/E^2 by ring] <;>
      try rw [dv,dt,du,dg,s.rate]
    field_simp [ne]
    ring
  rw [dx]
  constructor
  · unfold y B w p
    rw [map_add,map_add,mul_add ρ,mul_add ρ,dv,dt,dg]
    field_simp [ne]
    ring
  · unfold M B w f p
    ring

end QSR.Integration.Ord.AxisField.Lower

