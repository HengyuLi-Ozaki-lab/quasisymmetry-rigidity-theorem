import Assembly121
import Bound122
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem quartic122 {co : ConstantsIn O} {v b d w t μ : ResidueField O} {i : ℂ}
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
    let C := 2*ρ*X h/E
    let N := 1+J/Z-a*W h/Z+c
    let I := algebraMap ℂ K i
    Seed110 O ρ E T V U F L G G 0 t 1 → G ≠ 0 → Reduces O (G^2/E) μ →
    Reduces O C 1 →
    11+32*t+μ*t*(1+2*t)=0 ∧ 6+μ*(45+268*t+316*t^2)+μ^2*(7*t+24*t^2+20*t^3)=0 := by
  intro a A Z J ρ E T V U F L G c n C N I s ng tiny rc
  letI : CharZero (ResidueField O) := co.characteristic
  let Q := G*T*(G+2*T)/E
  let R := Q+11*G+32*T-13*E
  have val : Reduces O (R/E) (-19*μ*t-30*μ*t^2) :=
    value121 h r rows st tan hw hu nx sm chart s ng tiny rc
  have cub : 11+32*t+μ*t*(1+2*t)=0 := by
    have e : Reduces O (E/G) 0 := by simpa only [mul_zero] using s.se
    have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
    have r11 : Reduces O 11 11 := by simpa only [map_ofNat] using co.specialize (11:ℂ)
    have r13 : Reduces O 13 13 := by simpa only [map_ofNat] using co.specialize (13:ℂ)
    have r32 : Reduces O 32 32 := by simpa only [map_ofNat] using co.specialize (32:ℂ)
    have r := val.mul e
    rw [div_mul_div_cancel₀ s.ne,mul_zero] at r
    have gt := prod119 ng tiny s.sg s.st
    have q := gt.mul (s.sg.add (two.mul s.st))
    have x : Reduces O (R/G) (11+32*t+μ*t*(1+2*t)) := by
      unfold R Q
      convert ((q.add (r11.mul s.sg)).add (r32.mul s.st)).sub (r13.mul e) using 1 <;> ring
    exact x.unique r
  obtain ⟨_,me,mt,_,_,mg⟩ := memory102 h r chart
  have nd := chart.2.2.2.2.1
  have scale : Reduces O (η/ρ) d := by
    unfold ρ
    rw [div_div_eq_mul_div]
    exact chart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have m2 : (2:K) ∈ intrinsic h := natCast_mem _ 2
  have m11 : (11:K) ∈ intrinsic h := natCast_mem _ 11
  have m32 : (32:K) ∈ intrinsic h := natCast_mem _ 32
  have m13 : (13:K) ∈ intrinsic h := natCast_mem _ 13
  have mq : Q ∈ intrinsic h :=
    div_mem (mul_mem (mul_mem mg mt) (add_mem mg (mul_mem m2 mt))) me
  have mr : R ∈ intrinsic h :=
    sub_mem (add_mem (add_mem mq (mul_mem m11 mg)) (mul_mem m32 mt)) (mul_mem m13 me)
  obtain ⟨dt,dg⟩ := small119 co ng tiny s.st s.sg s.rv s.rt s.rg s.sol
  have vg := (jets110 co s).sv
  rw [zero_sub,← neg_mul] at vg
  have dr := bound122 co ng tiny s.st s.sg dt dg vg s.rv s.ne s.rate
  have der := (quad121 h co tan nd scale ng tiny mt mg s.rt s.rg dt dg s.st s.sg mr val
    19 30 (by push_cast <;> ring)).sub val
  rw [← sub_div] at der
  have eq := dr.unique der
  refine ⟨cub,?_⟩
  linear_combination 2*eq + μ*(2+4*t)*cub

end QSR.Integration.Ord.AxisField.Lower

