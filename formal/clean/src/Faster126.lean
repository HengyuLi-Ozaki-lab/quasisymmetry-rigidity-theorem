import Assembly125
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7600000
set_option maxRecDepth 13000

theorem faster126 {O : ValuationSubring K} {ρ E T V U F L G N C : K} {t μ : ResidueField O}
    (co : ConstantsIn O) (s : Seed110 O ρ E T V U F L G G 0 t 1)
    (ng : G ≠ 0) (nu : μ ≠ 0) (tiny : Reduces O (G^2/E) μ) (rc : Reduces O C 1)
    (dt : ρ*δ T=U-T^2-(V-1)*T) (dg : ρ*δ G=(-(V-1+T)+E*C)*G)
    (cp : Reduces O (((V+2*T+U+G)/E-N)/G) t)
    (cm : Reduces O (((2*(V+T+G)+G*T+2*T*(T+1))/E-2*N+1)/G) (-2*t)) :
    let x:=T/G
    let y:=G^2/E
    let z:=E/G^2
    Reduces O ((ρ*δ x/G-(z+x+2*x^2)/2)/G) (t/μ) ∧
    Reduces O ((ρ*δ y/G-y)/G) ((3+μ*t*(1+2*t))/2) := by
  intro x y z
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have ne := s.ne
  constructor
  · have dx : ρ*δ x/G=z*(U/E-T*C) := by
      unfold x z
      rw [deriv_div δ _ _ ng,← mul_div_assoc,mul_sub,← mul_assoc,dt,
        mul_left_comm ρ T,dg]
      field_simp
      ring
    have a : z+x+2*x^2 = z*(1+(G*T+2*T^2)/E) := by
      have h1 : z*(G*T/E) = x := by unfold z x; field_simp; ring
      have h2 : z*(T^2/E) = x^2 := by unfold z x; field_simp; ring
      linear_combination -h1 - 2*h2
    rw [dx,a]
    convert ((cp.sub (cm.div two two_ne_zero)).sub (s.st.mul rc)).div tiny nu using 1
    · rw [div_eq_mul_inv (_ - T/G*C) (G^2/E),inv_div]
      unfold z
      ring
    · ring
  · have dy : ρ*δ y/G=y*(-V-2*T+2*E*C)/G := by
      unfold y
      rw [deriv_div δ _ _ ne,← mul_div_assoc,mul_sub,mul_left_comm ρ (G^2),s.rate,
        Derivation.leibniz_pow]
      simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one]
      rw [← mul_assoc ρ, mul_left_comm ρ (2:K), mul_left_comm ρ G, dg]
      field_simp
      ring
    have dy' : (ρ*δ y/G-y)/G = 2*C-(V+2*T+G)/E := by
      rw [dy,show y*(-V-2*T+2*E*C)/G-y=y*(-V-2*T+2*E*C-G)/G by
        rw [mul_sub y _ G,sub_div,mul_div_cancel_right₀ _ ng]]
      unfold y
      field_simp
      ring
    rw [dy']
    have q := (tiny.mul s.st).mul ((Reduces.one O).add (two.mul s.st))
    convert (two.mul rc).sub (((jets110 co s).m.sub q).div two two_ne_zero) using 1
    · have fac : G^2/E*(T/G)*(1+2*(T/G))=(G*T+2*T^2)/E := by
        field_simp
        ring
      rw [fac]
      ring
    · ring

end QSR.Integration.Ord.AxisField.Lower
