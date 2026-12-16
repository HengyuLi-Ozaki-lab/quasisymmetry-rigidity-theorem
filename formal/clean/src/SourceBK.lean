import CutBK
import Jet11BG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000

namespace ExactBH
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}


variable {h : Ready u m} {O : ValuationSubring K} {η ρ θ : K} {σ : ℕ → K}
variable {s : ℂ} {r : Remaining} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O}

theorem sourceBK
    (a : Physical h s O r σ)
    (rows : FieldRows h r) (st0 : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O (X h)⁻¹) (chart : Chart h O s)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e)
    (mz : z2g h s∈intrinsic h) (nz : z2g h s≠0) (hs : putConstant co s≠0)
    (inside : InteriorBB h O s) (refined : RefinedBG h O s) (vel : Jet11BG h O s)
    (nw : w≠0) : Incoming h O (X h)⁻¹ (liftJet h s σ) := by
  letI : CharZero (ResidueField O) := co.characteristic
  let τ := liftJet h s σ
  let ρ := originX h
  let T := (X h)⁻¹*k h^2
  let S := algebraMap ℂ K s
  let A := (originA h s/S)/ρ^2
  have law := a.law
  obtain ⟨nr,t₀,nt₀,rt,rz,ry⟩ := inside
  obtain ⟨ra,ε,ζ⟩ := refined
  have sr : Reduces O ρ 0 := chart.redX
  have rx : Reduces O (ρ/ρ) 1 := by rw [div_self nr];exact Reduces.one O
  have wh := sr.pow 2
  rw [zero_pow (by decide : 2≠0)] at wh
  have t1 := as_member (rx.pow 2)
  have t2 := as_member (rx.mul ry)
  have t3 := as_member (ry.pow 2)
  rw [div_pow] at t1 t3
  rw [div_mul_div_comm,←pow_two] at t2
  have t4 := as_member (ra.mul (co.specialize s))
  change (originA h s/S)/ρ^2*S∈O at t4
  rw [div_right_comm,div_mul_cancel₀ _ law.ns] at t4
  obtain ⟨st,mv,rb⟩ := a.octStage rows st0 g chart hw hu face mz nz hs (ρ^2)
    ⟨ρ,rfl,nr,sr⟩ (pow_ne_zero _ nr) wh t1 t2 t3 (as_member rz) t4
  have sg : 2*τ 2*τ 0=S := law.ext.sign
  have a9 : τ 9=originA h s/(S*T) := rfl
  have a12 : τ 12=shift h s/4 := by
    change S*T*(z2g h s)⁻¹/4-centre h s=(S*T*(z2g h s)⁻¹-4*centre h s)/4
    ring
  have a14 : τ 14=T := law.ext.temp
  have a1 : τ 1 = W h := a.old.w
  have img : originE h s=8*(τ 0*τ 2*τ 14*τ 13) := by
    change S*T*(z2g h s)⁻¹=8*(τ 0*τ 2*τ 14*((z2g h s)⁻¹/4))
    rw [a14,←sg];ring
  have ax : τ 9*τ 14/ρ^2=A := by
    rw [a9,a14,←div_div,div_mul_cancel₀ _ law.nt]
  have nu : τ 13≠0 := div_ne_zero (inv_ne_zero nz) (by norm_num : (4:K)≠0)
  have wt : Reduces O (τ 1) w := by rw [a1];exact hw
  refine ⟨st,mv,nr,nu,⟨_,wt,nw⟩,?_,?_,?_,?_,?_⟩
  · change Reduces O (τ 9*τ 14/ρ^2) (1/4)
    rw [ax];exact ra
  · change (τ 0*τ 2*τ 14*τ 13/ρ-(1-4*(τ 9*τ 14/ρ^2))/2-4*ρ*(τ 9*τ 14/ρ^2))/ρ^2∈O
    rw [ax];exact epsBK co img ε
  · change (τ 12/ρ^2-2*(τ 9*τ 14/ρ^2)+4*ρ*(τ 9*τ 14/ρ^2)^2+
      10*ρ*(τ 9*τ 14/ρ^2)*(1-4*(τ 9*τ 14/ρ^2))*τ 1/τ 14)/ρ^2∈O
    rw [ax,a14,a1];exact etaBK co a12 ζ
  · change (τ 11/ρ^2+1+8*(τ 9*τ 14/ρ^2)-32*ρ*(τ 9*τ 14/ρ^2)^2)/ρ^2∈O
    rw [ax];exact vel
  intro θ _ small
  have link : τ 9*originE h s=(X h)⁻¹ := by
    change τ 9*(S*T*(z2g h s)⁻¹)=(X h)⁻¹
    rw [a9,←mul_assoc,div_mul_cancel₀ _ (mul_ne_zero law.ns law.nt)]
    exact law.az
  rw [←mul_assoc 8] at img
  have ip := O.toSubring.mul_mem (ofNat_mem O.toSubring 8)
    (O.toSubring.mul_mem (O.toSubring.mul_mem (st.mem 0) (st.mem 2)) (st.mem 14))
  have cut := cutBK st.frame.ic st.nz (as_member ry) sr nr link (transferBK ip img small)
  have sub : (fun j => (substJet j).eval τ)=σ := law.ext.read law.ns law.nt
  change ZeroBE.Inputs O τ (θ*ρ^9)
  refine ⟨?_,?_,?_,rb.sh⟩
  · rw [evalMap,sub]
    exact passDen (pow_ne_zero _ g.ne) (order4P a rows co st0 g (as_member hw) (as_member hu) face.speed face.nt) cut
  · rw [evalMap,sub]
    exact passDen (pow_ne_zero _ g.ne) (order4H a rows co st0 g (as_member hw) (as_member hu) face.speed face.nt) cut
  · rw [evalMap,sub]
    exact passDen (pow_ne_zero _ g.ne) (order4G a rows co st0 g (as_member hw) (as_member hu) face.speed face.nt) cut

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
