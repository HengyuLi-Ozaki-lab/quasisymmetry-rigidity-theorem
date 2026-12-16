import Assembly109
import Jets110
import Residual110
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem center110 {co : ConstantsIn O} {v b d w e t g : ResidueField O} {i : ℂ} {σ : K}
    (rows : FieldRows h r) (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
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
    let N := 1+J/Z-a*W h/Z+c
    Seed110 O ρ E T V U F L G σ e t g →
    N ∈ intrinsic h ∧ Center110 O ρ E T V U F L G N σ e t g := by
  intro a A Z J ρ E T V U F L G c n N s
  letI : CharZero (ResidueField O) := co.characteristic
  have j := jets110 co s
  obtain ⟨mn,rn0,dn⟩ := offset109 h r st tan hw hu nx sm chart s.se s.st
  have hb := chart.2.2.2.2.2.1
  have slots := slots81 h r co st tan hw hu nx hb chart.2.2.1
  obtain ⟨h2,h5,g3,g5,g9,adjH,adjG⟩ := coeff106 h r co st sm slots
  obtain ⟨hP,hH,hG⟩ := full109 h r rows st tan hw hu nx sm chart s.ne s.re s.rt s.rv
    j.u s.se s.sg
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
  have rc : Reduces O c 0 := by
    unfold c A Z
    convert ((((co.specialize i).mul ra).mul (st.pow 2)).mul az) using 1 <;> ring
  have rn : Reduces O n 0 := by
    unfold n A Z
    convert ((ra.div rz (mul_ne_zero two_ne_zero nx0)).mul az) using 1 <;> ring
  have rw0 := az.mul hw
  rw [zero_mul,div_mul_eq_mul_div] at rw0
  have small {x : K} (hx : x ∈ O) : Reduces O (realInclusion m.a/big95 h i*x) 0 := by
    have u := az.mul (Reduces.self (⟨_,hx⟩:O))
    rw [zero_mul] at u
    exact u
  have q2 := ri.mul (small h2)
  rw [mul_zero,← mul_assoc,← mul_div_assoc] at q2
  have q9 := ri.mul (small g9)
  rw [mul_zero,mul_left_comm] at q9
  exact ⟨mn,residual110 co s j rc rn ry rw0 q2 (small h5) (small g3) (small g5) q9
    rn0 dn hP hH hG⟩

end QSR.Integration.Ord.AxisField.Lower

