import TerminalBE
import ScalesBE
import InitialBE
import RelativeBE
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
namespace ZeroBE

open CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R S T : K} {σ : ℕ → K}

variable {s : ℂ} {r : Remaining} {co : ConstantsIn O}
variable {v t p c₀ q e Q w n b₀ M : ResidueField O}

theorem rawInputs (a : Physical h s O r σ) (rows : FieldRows h r)
    (st0 : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c₀ q e) (sh : Shear8 (liftJet h s σ))
    (img : ρ=originE h s/8) (b : Bound O (liftJet h s σ) ρ R S) :
    Inputs O (liftJet h s σ) (ρ^9*(R^2*S)) := by
  let η := (X h)⁻¹
  let z := z2g h s
  let S₀ := algebraMap ℂ K s
  let T₀ := η*k h^2
  let τ := liftJet h s σ
  have law := a.law
  have nS : S₀≠0 := law.ns
  have nT : T₀≠0 := law.nt
  have link : τ 9*(8*ρ)=η := by
    rw [img,mul_div_cancel₀ _ (by norm_num : (8:K)≠0)]
    change (originA h s/(S₀*T₀))*(S₀*T₀*z⁻¹)=η
    rw [←mul_assoc,div_mul_cancel₀ _ (mul_ne_zero nS nT)]
    exact law.az
  have cut := cut9 b link
  have sub : (fun j => (substJet j).eval τ)=σ := law.ext.read nS nT
  refine ⟨?_,?_,?_,sh⟩
  · rw [evalMap,sub]
    exact passDen (pow_ne_zero _ g.ne) (order4P a rows co st0 g
      (as_member hw) (as_member hu) face.speed face.nt) cut
  · rw [evalMap,sub]
    exact passDen (pow_ne_zero _ g.ne) (order4H a rows co st0 g
      (as_member hw) (as_member hu) face.speed face.nt) cut
  · rw [evalMap,sub]
    exact passDen (pow_ne_zero _ g.ne) (order4G a rows co st0 g
      (as_member hw) (as_member hu) face.speed face.nt) cut

theorem physical (a : Physical h s O r σ)
    (rows : FieldRows h r) (st0 : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O (X h)⁻¹) (chart : Chart h O s)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c₀ q e)
    (mz : z2g h s∈intrinsic h) (nz : z2g h s≠0) (hs : putConstant co s≠0)
    (nw : w≠0)
    (hx : Reduces O (originX h/originE h s) 0)
    (ha : Tiny134 O ((originE h s)^2) (originA h s))
    (hh : Tiny134 O ((originE h s)^2) (shift h s)) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  let τ := liftJet h s σ
  let T := (X h)⁻¹*k h^2
  let S := algebraMap ℂ K s
  let ρ := coreBB τ
  have law := a.law
  have sg : 2*τ 2*τ 0=S := law.ext.sign
  have a9 : τ 9=originA h s/(S*T) := rfl
  have a12 : τ 12=shift h s/4 := by
    change S*T*(z2g h s)⁻¹/4-centre h s=(S*T*(z2g h s)⁻¹-4*centre h s)/4
    ring
  have a14 : τ 14=T := law.ext.temp
  have img : ρ=originE h s/8 := by
    change τ 2*τ 0*τ 14*((z2g h s)⁻¹/4)=S*T*(z2g h s)⁻¹/8
    rw [a14,←sg];ring
  have ax : τ 9*τ 14=originA h s/S := by
    rw [a9,a14,←div_div,div_mul_cancel₀ _ law.nt]
  have v0 := initial co chart hx ha hh img
  obtain ⟨st,mv,rb⟩ := a.octStage rows st0 g chart hw hu face mz nz hs (ρ^2)
    ⟨ρ,rfl,v0.np,v0.sp⟩ (pow_ne_zero _ v0.np) v0.zz v0.xx v0.xe v0.ee
    (as_member v0.sh) (as_member v0.sa)
  have rz : Reduces O (τ 12/ρ^2) 0 := by
    rw [a12,div_right_comm]
    simpa only [zero_div,Nat.cast_ofNat] using v0.sh.div (CubicI.num O 4) (by norm_num)
  have rv : Reduces O (τ 9*τ 14/ρ^2) 0 := by
    rw [ax,div_right_comm]
    simpa only [zero_div] using v0.sa.div (co.specialize s) hs
  obtain ⟨R,S',v,sr,sm,α,β,γ,ω,θ,ε,z⟩ :=
    scales st mv g v0.np v0.sp v0.sx v0.sy rz rv
  have i := rawInputs a rows st0 g hw hu face rb.sh img v
  have q := relative st mv g i (defects st v)
  have w1 : Reduces O (τ 1) w := by
    change Reduces O (σ 1) w
    rw [a.old.w]
    exact hw
  exact impossible st w1 nw z v sr sm rfl (toReduced v q)

theorem noZero (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c₀ q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b₀ M) (pole : z2g h s ∉ O ↔ b₀=0)
    (hp : p= -2) (hq : q=0) (hn : n=0)
    (nw : w≠0)
    (hx : Reduces O (originX h/originE h s) 0)
    (ha : Tiny134 O ((originE h s)^2) (originA h s))
    (hh : Tiny134 O ((originE h s)^2) (shift h s)) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  have a := OriginAG.chart r rows st g hw hu face dq data pole hp hq hn
  obtain ⟨σ,d⟩ := dataOf r rows st g hw hu face dq data a
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have hs : putConstant co s≠0 := by
    rw [data.sign];exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  exact physical d rows st g a hw hu face mz data.nonzero hs nw hx ha hh

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
