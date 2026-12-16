import Bound113
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 43000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


/-- A necessary obstruction at any measured zero corner in the
chart in which σ²/E reduces to zero. -/
theorem obstruction113 {co : ConstantsIn O} {i : ℂ} {σ : K}
    {v b d u₁ z₂ u₂ γ t g : ResidueField O}
    (tan : Tangent69 h O η)
    (chart : Chart95 h r O co v η i b d) (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (drive : Drive100 h r O η i b d u₁)
    (sol : InChart102 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ)
    (v0 : z₂/d^2=0) (t0 : u₁/d=0) (g0 : putConstant co (m.a:ℂ)*γ/(2*d)=0)
    (ns : σ ≠ 0) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let G := a*ρ/(2*A*J)
    let Q := G*T*(G+2*T)/E
    let R := Q+11*G+32*T-13*E
    Reduces O (T/σ) t → Reduces O (G/σ) g → Reduces O (σ^2/E) 0 →
      Reduces O ((ρ*δ Q-Q)/E) 0 ∧ Reduces O ((ρ*δ R-R)/E) 3 ∧
      ¬ Reduces O (R/E) 0 := by
  intro a A Z J ρ E T G Q R st sg tiny
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨scale,rt,rv,_,rg,_⟩ := lifts102 h r chart pt
  rw [v0] at rv
  rw [t0] at rt
  rw [g0] at rg
  unfold InChart102 at sol
  dsimp only at sol
  rw [v0,t0,g0] at sol
  obtain ⟨dq,dr⟩ := defect113 co ns tiny st sg rv rt rg sol drive.2.2.1 (rates102 h r chart).1
  refine ⟨dq,dr,?_⟩
  intro zero
  have nd := chart.2.2.2.2.1
  obtain ⟨_,me,mt,_,_,mg⟩ := memory102 h r chart
  have m2 : (2:K) ∈ intrinsic h := natCast_mem _ 2
  have m11 : (11:K) ∈ intrinsic h := natCast_mem _ 11
  have m32 : (32:K) ∈ intrinsic h := natCast_mem _ 32
  have m13 : (13:K) ∈ intrinsic h := natCast_mem _ 13
  have mq : Q ∈ intrinsic h :=
    div_mem (mul_mem (mul_mem mg mt) (add_mem mg (mul_mem m2 mt))) me
  have mr : R ∈ intrinsic h :=
    sub_mem (add_mem (add_mem mq (mul_mem m11 mg)) (mul_mem m32 mt)) (mul_mem m13 me)
  have dz := (rate105 h tan nd scale mr zero).sub zero
  rw [← sub_div,sub_zero] at dz
  have bad := dr.unique dz
  norm_num at bad


end QSR.Integration.Ord.AxisField.Lower

