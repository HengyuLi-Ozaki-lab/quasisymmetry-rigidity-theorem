import Project126
import Faster126
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem next126 {co : ConstantsIn O} {v b d w t μ : ResidueField O} {i : ℂ}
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
    μ ≠ 0 →
    Reduces O (ρ*δ (test126 G (T/G) (G^2/E) (E/G^2))/G^2) (expected126 t μ) →
    Reduces O (pol124 (T/G) (G^2/E)/G) (lift124 t μ) := by
  intro a A Z J ρ E T V U F L G c n C N I s ng tiny rc nu pred
  have nd := chart.2.2.2.2.1
  have scale : Reduces O (η/ρ) d := by
    unfold ρ
    rw [div_div_eq_mul_div]
    exact chart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨mn,cent⟩ := center110 h r rows st tan hw hu nx sm chart s
  obtain ⟨_,me,mt,mv,mu,mg⟩ := memory102 h r chart
  obtain ⟨_,dt,dv,du,dg,_⟩ := rates102 h r chart
  have j := jets110 co s
  have mp := pmem102 h mt mv mu mg me
  have dp := drift111 h tan nd scale s j cent mt mn mp
  obtain ⟨_,sm₁⟩ := inner111 co s j cent rc dt dv du dg ng s.rg dp
  rw [mul_zero,add_zero] at sm₁
  obtain ⟨sx,sy⟩ := faster126 co s ng nu tiny rc dt dg cent.p sm₁
  obtain ⟨dr,ds⟩ := small119 co ng tiny s.st s.sg s.rv s.rt s.rg s.sol
  have vg := j.sv
  rw [zero_sub,← neg_mul] at vg
  obtain ⟨dx,dy⟩ := ratios124 co ng s.ne nu s.st tiny dr ds vg s.rate
  have val := value121 h r rows st tan hw hu nx sm chart s ng tiny rc
  obtain ⟨yz,sz,dz,sg,red⟩ := input126 co ng s.ne nu tiny ds dy val
  obtain ⟨cub,qp⟩ := quartic122 h r rows st tan hw hu nx sm chart s ng tiny rc
  exact project126 co ng nu yz cub qp s.st tiny sz dx dz sg sx sy red pred

end QSR.Integration.Ord.AxisField.Lower

