import Assembly118
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000

variable {O : ValuationSubring K} {E T G V ρ : K} {t μ : ResidueField O}

private theorem diff122 (ne : E ≠ 0) (rate : ρ*δ E=(1-(V-1))*E) :
    let L := G+2*T
    let Q := G*T*L/E
    let X := (2*(ρ*δ T-T))/E
    let Y := (ρ*δ G-G)/E
    2*((ρ*δ Q-Q)/E)=2*(V*G/E)*(T*L/E)+2*Y*(T*L/E)+X*(G*L/E)+2*(Y+X)*(G*T/E) := by
  intro L Q X Y
  have d2 : δ (2:K) = 0 := derivative_numeral δ 2
  have dq : ρ*δ Q=(ρ*δ (G*T*L))/E-(2-V)*Q := by
    unfold Q
    rw [deriv_div δ _ _ ne,← mul_div_assoc,mul_sub,← mul_assoc,mul_left_comm ρ (G*T*L),rate]
    field_simp [ne]
    ring
  rw [dq]
  unfold Q L X Y
  simp only [map_add,Derivation.leibniz,smul_eq_mul,d2]
  ring

/-- Products at scale G retain their full second-order contribution. -/
private theorem pair122 {X Y : K} {x y : ResidueField O} (ng : G ≠ 0)
    (tiny : Reduces O (G^2/E) μ) (rx : Reduces O (X/G) x) (ry : Reduces O (Y/G) y) :
    Reduces O (X*Y/E) (x*y*μ) := by
  have q := (rx.mul ry).mul tiny
  rwa [div_mul_div_comm,← pow_two,div_mul_div_cancel₀ (pow_ne_zero 2 ng)] at q

/-- Derivative of the full cubic correction. The polynomial here has
not been reduced by the leading cubic equation. -/
theorem bound122 (co : ConstantsIn O)
    (ng : G ≠ 0) (tiny : Reduces O (G^2/E) μ)
    (st : Reduces O (T/G) t) (sg : Reduces O (G/G) 1)
    (dt : Reduces O ((ρ*δ T-T)/E) ((1+μ*t*(3+4*t))/2))
    (dg : Reduces O ((ρ*δ G-G)/E) ((1+t)*μ))
    (vg : Reduces O (V/G) (-2*t-1)) (rv : Reduces O V 0)
    (ne : E ≠ 0) (rate : ρ*δ E=(1-(V-1))*E) :
    let Q := G*T*(G+2*T)/E
    let R := Q+11*G+32*T-13*E
    Reduces O ((ρ*δ R-R)/E)
      ((6+μ*(23+122*t+128*t^2)+μ^2*(5*t+16*t^2+12*t^3))/2) := by
  intro Q R
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have one := Reduces.one O
  have x : Reduces O (2*(ρ*δ T-T)/E) (1+μ*t*(3+4*t)) := by
    have z := two.mul dt
    rwa [← mul_div_assoc,mul_div_cancel₀ _ two_ne_zero] at z
  have l : Reduces O ((G+2*T)/G) (1+2*t) := by
    convert sg.add (two.mul st) using 1
    ring
  have v := pair122 ng tiny vg sg
  have a := pair122 ng tiny st l
  have b := pair122 ng tiny sg l
  have c := pair122 ng tiny sg st
  have dq : Reduces O ((ρ*δ Q-Q)/E) ((μ*(1+4*t)+μ^2*(5*t+16*t^2+12*t^3))/2) := by
    have z := ((((two.mul v).mul a).add ((two.mul dg).mul a)).add (x.mul b)).add
      ((two.mul (dg.add x)).mul c)
    have u := diff122 (T:=T) (G:=G) ne rate
    dsimp only at u
    rw [← u] at z
    have z1 := z.div two two_ne_zero
    rw [mul_div_cancel_left₀ _ two_ne_zero] at z1
    convert z1 using 1
    ring
  have de : Reduces O ((ρ*δ E-E)/E) 1 := by
    rw [rate,sub_div,mul_div_cancel_right₀ _ ne,div_self ne]
    convert (one.sub (rv.sub one)).sub one using 1
    ring
  have a11 : Reduces O 11 11 := by simpa only [map_ofNat] using co.specialize (11:ℂ)
  have a16 : Reduces O 16 16 := by simpa only [map_ofNat] using co.specialize (16:ℂ)
  have a13 : Reduces O 13 13 := by simpa only [map_ofNat] using co.specialize (13:ℂ)
  unfold R
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,
    show δ 11=0 from derivative_numeral δ 11,show δ 32=0 from derivative_numeral δ 32,
    show δ 13=0 from derivative_numeral δ 13]
  convert ((dq.add (a11.mul dg)).add (a16.mul x)).sub (a13.mul de) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower

