import Assembly120
import Cancel121
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem value121 {co : ConstantsIn O} {v b d w t μ : ResidueField O} {i : ℂ}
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
    Reduces O ((G*T*(G+2*T)/E+11*G+32*T-13*E)/E) (-19*μ*t-30*μ*t^2) := by
  intro a A Z J ρ E T V U F L G c n C N I s ng tiny rc
  obtain ⟨mn,mc,rn,dn,dc,sv,p₀,p₁,h₀,sp₀,sp₁,sh₀,p,w1,f⟩ :=
    observed120 h r rows st tan hw hu nx sm chart s ng tiny rc
  obtain ⟨_,me,mt,mv,mu,mg⟩ := memory102 h r chart
  obtain ⟨_,dt,dv,du,dg,_⟩ := rates102 h r chart
  have nd := chart.2.2.2.2.1
  have scale : Reduces O (η/ρ) d := by
    unfold ρ
    rw [div_div_eq_mul_div]
    exact chart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dp₀ := sp₀.rate
  have dp₁ := sp₁.rate
  have dh₀ := sh₀.rate
  rw [zero_mul,add_zero] at dp₀ dh₀
  rw [one_mul] at dp₁
  exact cancel121 h co tan nd scale s ng tiny dt dv du dg me mt mv mu mg mn mc
    sp₀.mem sp₁.mem sh₀.mem rn rc dn dc sp₀.red sp₁.red sh₀.red dp₀ dp₁ dh₀ sv p w1 f

end QSR.Integration.Ord.AxisField.Lower

