import Assembly118
import Estimate120
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem residual120 {co : ConstantsIn O} {μ : ResidueField O} {v b d w t : ResidueField O} {i : ℂ}
    (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := a*ρ/(2*A*J)
    let c := algebraMap ℂ K i*a^2*A/Z
    let n := a^2/(A*Z^2)
    let C := 2*ρ*X h/E
    let N := 1+J/Z-a*W h/Z+c
    let I := algebraMap ℂ K i
    Seed110 O ρ E T V U F L G G 0 t 1 → G ≠ 0 → Reduces O (G^2/E) μ →
    Reduces O C 1 →
    Reduces O ((J/Z)*G/E) 0 →
    Mode114 h O ρ E G 1 c → Mode114 h O ρ E G 2 n →
    Mode114 h O ρ E G 1 (a*W h/Z) →
    Mode114 h O ρ E G 1 (I*a/Z*read55 h r part101H2) →
    Mode114 h O ρ E G 1 (a/Z*read55 h r part101H5) →
    Top114 h O ρ E G Z (disc94 h r) a I (read55 h r topP106) (read55 h r topH106)
      (read55 h r topG106) →
    Reduces O ((V+2*T+G)/E) ((1-μ*t*(1+2*t))/2) ∧
    ∃ p₀ p₁ h₀, Shift114 h O ρ E G 0 p₀ ∧ Shift114 h O ρ E G 1 p₁ ∧
      Shift114 h O ρ E G 0 h₀ ∧
      Reduces O (((V+2*T+U+G)/E-(N+T+p₀+p₁))/E) 0 ∧
      Reduces O (((F-L+V*T-U+G*V)/E-(-1+3*T+4*G+h₀))/E) (μ*t*(1+2*t)) ∧
      Reduces O (((T*F+2*V*U+L)/E-(-8*T-4*G+3*E))/E) (-5*μ*t*(1+2*t)) := by
  intro a A Z J ρ E T V U F L G c n C N I s ng tiny _ sy rc rn rw0 q2 q5 top
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨_,_,mt,_,_,mg⟩ := memory102 h r chart
  have hb := chart.2.2.2.2.2.1
  have slots := slots81 h r co st tan hw hu nx hb chart.2.2.1
  obtain ⟨_,_,g3,g5,g9,adjH,adjG⟩ := coeff106 h r co st sm slots
  obtain ⟨p₀,p₁,h₀,sp,sq,sh,hP,hH,hG⟩ := top
  rw [projectP107 h r chart] at hP
  rw [projectH107 h r chart adjH] at hH
  rw [projectG107 h r chart adjG] at hG
  obtain ⟨_,_,_,nx0,_,_,_,_,_,_,_,_,rz,rj,_⟩ := id chart
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have ri := co.specialize i
  have nA : (k h)⁻¹^2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have az := ((st.pow 2).mul ra).div rz (mul_ne_zero two_ne_zero nx0)
  rw [mul_div_mul_left _ _ nA,zero_pow (by decide:2≠0),zero_mul,zero_div] at az
  have ry := rj.div rz (mul_ne_zero two_ne_zero nx0)
  rw [mul_div_mul_left _ _ nA,zero_div] at ry
  have small {x : K} (hx : x ∈ O) : Reduces O (realInclusion m.a/big95 h i*x) 0 := by
    have e := az.mul (Reduces.self (⟨_,hx⟩:O))
    rw [zero_mul] at e
    exact e
  have q9 := ri.mul (small g9)
  rw [mul_zero,mul_left_comm] at q9
  exact estimate120 h co s ng tiny mt mg ry sy rc rn rw0 q2 q5 (small g3) (small g5) q9
    sp sq sh hP hH hG

end QSR.Integration.Ord.AxisField.Lower
