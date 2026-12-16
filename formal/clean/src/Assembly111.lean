import Assembly110
import Calc111
import Outer111
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 54000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem cubic111 {co : ConstantsIn O} {v b d w e t g : ResidueField O} {i : ℂ} {σ : K}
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
    Seed110 O ρ E T V U F L G σ e t g → Reduces O (2*ρ*X h/E) 1 →
    e=0 ∧ Reduces O ((G*T*(G+2*T)/E)/σ) (-11*g-32*t+26*e) := by
  intro a A Z J ρ E T V U F L G s nc
  have nd := chart.2.2.2.2.1
  have scale : Reduces O (η/ρ) d := by
    unfold ρ
    rw [div_div_eq_mul_div]
    exact chart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨mn,c⟩ := center110 h r rows st tan hw hu nx sm chart s
  obtain ⟨_,me,mt,mv,mu,mg⟩ := memory102 h r chart
  obtain ⟨_,dt,dv,du,dg,_⟩ := rates102 h r chart
  have j := jets110 co s
  have mp := pmem102 h mt mv mu mg me
  have dp := drift111 h tan nd scale s j c mt mn mp
  obtain ⟨sy,sm₁⟩ := inner111 co s j c nc dt dv du dg ns ts dp
  have m2 : (2:K) ∈ intrinsic h := natCast_mem _ 2
  have mm := div_mem (add_mem (add_mem (mul_mem m2 (add_mem (add_mem mv mt) mg))
    (mul_mem mg mt)) (mul_mem (mul_mem m2 mt) (add_mem mt (one_mem _)))) me
  have dm := carry111 h co tan nd scale s j c me mt mn mm sm₁
  have sq := outer111 co s j c nc dt dg sy sm₁ dm
  exact ⟨vanish111 h co tan nd scale s j me mt mg sq,sq⟩


end QSR.Integration.Ord.AxisField.Lower

