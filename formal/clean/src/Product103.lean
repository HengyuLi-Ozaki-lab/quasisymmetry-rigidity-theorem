import Assembly100

/-! Differentiating the unscaled product first retains the term involving
the two leading factors even at their common zero. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000

theorem product103 {T B G V E ρ : K} (hb : B=V+T+G) (ne : E ≠ 0) :
    let P := V-1
    let M := 2*B+G*T+2*T*(T+1)
    let x := (ρ*δ T-(-(1+T)*B+T*G))/E
    let y := (ρ*δ B-(-(1+T+2*P)*B))/E
    let z := (ρ*δ G-(-(P+T)*G))/E
    G*P*(B+T)/E = (y-x-z)*M+P*(2*y+z*T+(G+4*T+2)*x)-
      (4*B-3*G)*(P*M/E)-ρ*δ (P*M)/E := by
  intro P M x y z
  have one : δ (1:K) = 0 := by simpa only [Nat.cast_one] using δ.map_natCast 1
  have sx : E*x = ρ*δ T-(-(1+T)*B+T*G) := mul_div_cancel₀ _ ne
  have sy : E*y = ρ*δ B-(-(1+T+2*P)*B) := mul_div_cancel₀ _ ne
  have sz : E*z = ρ*δ G-(-(P+T)*G) := mul_div_cancel₀ _ ne
  have p' : E*(y-x-z) = ρ*δ P+(2*B-G)*P := by
    rw [mul_sub,mul_sub,sy,sx,sz]
    dsimp only [P]
    rw [hb,map_add,map_add,map_sub,one]
    ring
  have m' : E*(2*y+z*T+(G+4*T+2)*x) =
      ρ*δ M+(2*B-2*G)*M+G*(B+T) := by
    rw [show E*(2*y+z*T+(G+4*T+2)*x) = 2*(E*y)+(E*z)*T+(G+4*T+2)*(E*x) by ring,
      sy,sz,sx]
    have two : δ (2:K) = 0 := by simpa only [Nat.cast_ofNat] using δ.map_natCast 2
    dsimp only [M,P]
    rw [hb]
    simp only [map_add,Derivation.leibniz,smul_eq_mul,two,one]
    ring
  apply mul_left_cancel₀ ne
  rw [mul_div_cancel₀ _ ne,mul_sub E,mul_sub E,mul_add E,← mul_assoc E _ M,p',
    mul_left_comm E P,m',mul_left_comm E (4*B-3*G),mul_div_cancel₀ _ ne,
    mul_div_cancel₀ _ ne,Derivation.leibniz δ P M,smul_eq_mul,smul_eq_mul]
  ring

end QSR.Integration.Ord.AxisField.Lower
