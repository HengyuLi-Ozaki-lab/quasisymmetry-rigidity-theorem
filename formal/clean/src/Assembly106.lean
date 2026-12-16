import Assembly105
import Normal106
import Coeff106
import Jets106
import Est106
import Ratio106
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem estimates106 {co : ConstantsIn O} {v b d w z g : ResidueField O} {i : ℂ} {σ : K}
    (rows : FieldRows h r) (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d) (ns : σ ≠ 0) (ts : Reduces O σ 0) :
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
    let D := disc94 h r
    Seed105 O ρ E T V G σ z g → Base105 O ρ E T V G σ z g →
    Reduces O ((V+2*T+U+G)/E) 0 → Reduces O ((F-L+V*T-U+G*V)/E) (-2) →
    Est106 O σ T V U F L c n (J/Z) z g ∧ Reduces O (a/Z) 0 ∧
    Reduces O ((ρ^1*read55 h r topP106/D/Z)/σ) 0 ∧
    Reduces O ((ρ^2*read55 h r topH106/D/Z)/σ) 0 ∧
    Reduces O ((ρ^3*read55 h r topG106/D/Z)/σ) 0 ∧
    read55 h r part101H2 ∈ O ∧ read55 h r part101H5 ∈ O ∧
    read55 h r part101G3 ∈ O ∧ read55 h r part101G5 ∈ O ∧ read55 h r part101G9 ∈ O ∧
    read55 h r part101H3 = read55 h r part101H2 + 2*a*A ∧
    read55 h r part101G8 = read55 h r part101G9 - a*A := by
  intro a A Z J ρ E T V U F L G c n D s b0 p w1
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨_,_,nb,nx0,_,hb,_,_,_,_,_,_,rz,_,_,rate,_⟩ := id chart
  have slots := slots81 h r co st tan hw hu nx hb nb
  have coeff := coeff106 h r co st sm slots
  have scale : Reduces O (η/ρ) d := by
    unfold ρ
    rw [div_div_eq_mul_div]
    exact rate
  obtain ⟨se,den,sy⟩ := ratio106 h r st chart scale s b0
  obtain ⟨lp,lh,lg⟩ := rows106 h r rows st tan hw hu nx sm chart se den
  have dv := (rates102 h r chart).2.2.1
  obtain ⟨su,sf,sl⟩ := jets106 co s b0 dv p w1
  have ru := su.mul ts
  rw [div_mul_cancel₀ _ ns,mul_zero] at ru
  have ru1 := ru.add (Reduces.one O)
  rw [sub_add_cancel,zero_add] at ru1
  have ry := sy.mul ts
  rw [div_mul_cancel₀ _ ns,mul_zero] at ry
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have nA : (k h)⁻¹^2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have az := ((st.pow 2).mul ra).div rz (mul_ne_zero two_ne_zero nx0)
  rw [mul_div_mul_left _ _ nA,zero_pow (by decide:2≠0),zero_mul,zero_div] at az
  have rc : Reduces O c 0 := by
    unfold c A Z
    convert ((((co.specialize i).mul ra).mul (st.pow 2)).mul az) using 1 <;> ring
  have rn : Reduces O n 0 := by
    unfold n A Z
    convert ((ra.div rz (mul_ne_zero two_ne_zero nx0)).mul az) using 1 <;> ring
  exact ⟨⟨s.rt,s.rv,ru1,s.sz,b0.sp,su,sf,sl,rc,rn,sy,ry⟩,az,
    normal106 h r chart 1 _ lp,normal106 h r chart 2 _ lh,normal106 h r chart 3 _ lg,coeff⟩

end QSR.Integration.Ord.AxisField.Lower

