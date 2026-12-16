import PullBF
import AttachBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
namespace CornerBF
open OriginAG
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R : K}
variable {σ : ℕ → K} {s : ℂ} {r : Remaining} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O}
theorem source
    (a : Physical h s O r σ)
    (rows : FieldRows h r) (st0 : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O (X h)⁻¹) (chart : Chart h O s)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e)
    (mz : z2g h s∈intrinsic h) (nz : z2g h s≠0) (hs : putConstant co s≠0)
    (ha : Tiny134 O ((originE h s)^2) (originA h s))
    (hz : Tiny134 O ((originE h s)^2) (shift h s))
    (rx : Reduces O (originX h/originE h s) (1/8)) :
    let τ := liftJet h s σ
    let ρ := originE h s
    Stage O (ρ^2) τ ∧ DeepMotion h O (X h)⁻¹ τ ∧
    Reduces O (τ 10/ρ) (1/8) ∧ Reduces O (coreBB τ/ρ) (1/8) ∧
    Reduces O (τ 12/ρ^2) 0 ∧ Reduces O ((τ 9*τ 14)/ρ^2) 0 ∧
    ∀ θ, Error O τ ρ θ → Force O (θ*ρ^8) τ := by
  intro τ ρ
  letI : CharZero (ResidueField O) := co.characteristic
  have nr : ρ≠0 := chart.nzE
  have sr : Reduces O ρ 0 := chart.redE
  have ry : Reduces O (originE h s/ρ) 1 := by rw [show originE h s=ρ from rfl,div_self nr]; exact Reduces.one O
  have wh := sr.pow 2
  rw [zero_pow (by decide : 2≠0)] at wh
  have t1 := as_member (rx.pow 2)
  have t2 := as_member (rx.mul ry)
  have t3 := as_member (ry.pow 2)
  rw [div_pow] at t1 t3
  rw [div_mul_div_comm,←pow_two] at t2
  obtain ⟨st,mv,rb⟩ := a.octStage rows st0 g chart hw hu face mz nz hs (ρ^2)
    ⟨ρ,rfl,nr,sr⟩ (pow_ne_zero _ nr) wh t1 t2 t3 (as_member hz) (as_member ha)
  let T := (X h)⁻¹*k h^2
  let S := algebraMap ℂ K s
  have law := a.law
  have sg : 2*τ 2*τ 0=S := law.ext.sign
  have a9 : τ 9=originA h s/(S*T) := rfl
  have a12 : τ 12=shift h s/4 := by
    change S*T*(z2g h s)⁻¹/4-centre h s=(S*T*(z2g h s)⁻¹-4*centre h s)/4
    ring
  have a14 : τ 14=T := law.ext.temp
  have img : coreBB τ=originE h s/8 := by
    change τ 2*τ 0*τ 14*((z2g h s)⁻¹/4)=S*T*(z2g h s)⁻¹/8
    rw [a14,←sg];ring
  have ax : τ 9*τ 14=originA h s/S := by
    rw [a9,a14,←div_div,div_mul_cancel₀ _ law.nt]
  refine ⟨st,mv,rx,?_,?_,?_,?_⟩
  · rw [img,div_right_comm]
    exact ry.div (CubicI.num O 8) (by norm_num)
  · rw [a12,div_right_comm]
    have z := Reduces.div hz (CubicI.num O 4) (by norm_num)
    rwa [zero_div] at z
  · rw [ax,div_right_comm]
    have z := Reduces.div ha (co.specialize s) hs
    rwa [zero_div] at z
  intro θ er
  have link : τ 9*ρ=(X h)⁻¹ := by
    change τ 9*(S*T*(z2g h s)⁻¹)=(X h)⁻¹
    rw [a9,←mul_assoc,div_mul_cancel₀ _ (mul_ne_zero law.ns law.nt)]
    exact law.az
  have cut := physicalErr st er nr (as_member ry) sr link
  have sub : (fun j => (substJet j).eval τ)=σ := law.ext.read law.ns law.nt
  refine ⟨?_,?_,?_,rb.sh⟩
  · rw [evalMap,sub]
    exact passDen (pow_ne_zero _ g.ne) (order4P a rows co st0 g (as_member hw) (as_member hu) face.speed face.nt) cut
  · rw [evalMap,sub]
    exact passDen (pow_ne_zero _ g.ne) (order4H a rows co st0 g (as_member hw) (as_member hu) face.speed face.nt) cut
  · rw [evalMap,sub]
    exact passDen (pow_ne_zero _ g.ne) (order4G a rows co st0 g (as_member hw) (as_member hu) face.speed face.nt) cut

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
