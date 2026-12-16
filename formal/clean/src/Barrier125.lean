import Assembly124
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 56000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem barrier125 {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ : ResidueField O} {i : ℂ}
    (rows : FieldRows h r) (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (drive : Drive100 h r O η i b d u₁)
    (drifts : Drifts101 h O i d u₁ z₂ u₂)
    (sol : InChart102 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ)
    (v0 : z₂/d^2=0) (t0 : u₁/d=0) (g0 : putConstant co (m.a:ℂ)*γ/(2*d)=0) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let G := a*ρ/(2*A*J)
    ∀ (t μ : ResidueField O), G ≠ 0 → Reduces O (T/G) t → Reduces O (E/G) 0 →
      Reduces O (G^2/E) μ → μ ≠ 0 →
      Reduces O (ρ*δ (pol124 (T/G) (G^2/E))/G) (speed124 t μ) ∧
      ¬ Reduces O (pol124 (T/G) (G^2/E)/G) (lift124 t μ) := by
  intro a A Z J ρ E T G
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro t μ ng st1 se tiny nμ
  obtain ⟨cub,q⟩ := step123 h r rows st tan hw hu nx sm chart pt drive drifts sol v0 t0 g0
    t μ ng st1 se tiny
  have non : fifth124 t μ ≠ 0 := (finite123 t μ cub q).2.2
  have sg : Reduces O (G/G) 1 := by rw [div_self ng]; exact Reduces.one O
  have ne := drive.2.2.1
  obtain ⟨scale,nt,nv,_,nG,_⟩ := lifts102 h r chart pt
  rw [t0] at nt
  rw [v0] at nv
  rw [g0] at nG
  unfold InChart102 at sol
  dsimp only at sol
  rw [v0,t0,g0] at sol
  obtain ⟨dt,dg⟩ := small119 co ng tiny st1 sg nv nt nG sol
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  let V := ρ^2*δ^[2] Z/Z
  have vg : Reduces O (V/G) (-2*t-1) := by
    have pm := sol.2.2.2.div (nv.sub (Reduces.one O))
      (show (0:ResidueField O)-1 ≠ 0 by norm_num)
    have p := pm.mul se
    rw [mul_zero] at p
    have num : Reduces O ((2*(V+T+G)+G*T+2*T*(T+1))/G) 0 := by
      rw [mul_div_assoc,mul_div_cancel_left₀ _ ((nv.sub (Reduces.one O)).nonzero
        (show (0:ResidueField O)-1 ≠ 0 by norm_num)),div_mul_div_cancel₀ ne] at p
      exact p
    change Reduces O G 0 at nG
    change Reduces O T 0 at nt
    have r0 := ((num.sub (nG.mul st1)).sub ((two.mul st1).mul (nt.add (Reduces.one O)))).div
      two two_ne_zero
    convert (r0.sub st1).sub sg using 1 <;> ring
  have d1 : Reduces O (ρ*δ G/G) 1 := by
    have s := dg.mul se
    rw [div_mul_div_cancel₀ ne,mul_zero] at s
    convert s.add sg using 1 <;> ring
  obtain ⟨_,me,mt,_,_,mg⟩ := memory102 h r chart
  have nd := chart.2.2.2.2.1
  obtain ⟨flow,imp⟩ := fifthTest124 h co tan nd scale ng ne nμ mg me mt nG st1 tiny dt dg d1 vg
    (rates102 h r chart).1
  exact ⟨flow.der,fun value => non (imp value)⟩

end QSR.Integration.Ord.AxisField.Lower

