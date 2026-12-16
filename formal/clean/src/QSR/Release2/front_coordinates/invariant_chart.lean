import QSR.Release2.front_coordinates.invariant_scalar
import QSR.Release2.front_coordinates.invariant_band
import QSR.Release2.front_coordinates.marked_box

/-! Actual angular Killing component and radial derivative of the same Cartesian
invariant, on the same normalized chart as the magnetic/transverse components. -/
noncomputable section
namespace QSR.FrontInvariant
open QSR.Target QSR.LocalJet QSR.FrontMark QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.TokamakTaylor QSR.CircleElimination QSR.FrontCoordinates
open Matrix Set Filter Function Metric
open scoped Topology ContDiff Interval

def killTheta (X : Cyl→V) (a o : V) (q : Cyl) : ℝ :=
  ((fderiv ℝ X q).inverse (K a o (X q))).1

def radial (X : Cyl→V) (S : Scalar) (q : Cyl) : ℝ :=
  fderiv ℝ (S ∘ X) q (0,1,0)

theorem marked_chart_with_orbit {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {z : V} (iz : z∈Ω) (pos : 0 < |ψ z-α|)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ z-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (nonconstant : ∃ y∈closure Ω, ψ y=ψ z ∧ strength B y≠strength B z)
    (pure : ∀ y∈closure Ω, ψ y=ψ z → B y ⬝ᵥ u y=0) :
    ∃ y∈Ω, ψ y=ψ z ∧ alongB B y≠0 ∧ ∃ J r H F, ActualChart Ω B u p ψ y J r H F ∧
      (fun t : ℝ => F (t,0)) '' J=range (fun s => rotate a o s y) := by
  obtain ⟨y,iy,lv,g,d,gn,dn,marks⟩ := regular_pure_mark_rotation dom eq qs axisValue iz pos covered nonconstant pure
  have gy : alongB B y≠0 := by simpa [rotate] using (marks 0).2.2.1.trans_ne gn
  obtain ⟨J,r,F,R,rp,patch,sf,sr,ret,lab,img,inj,alive,regular⟩ :=
    marked_physical_flow_return dom eq qs ax axisValue iy (lv.symm ▸ pos) gy (lv.symm ▸ covered)
  obtain ⟨H,sh,profile⟩ := return_depends_on_flux rp sr fun w hw =>
    (mul_eq_zero.mp (return_derivative_constraints dom eq qs patch sr (fun b hb => (ret b hb).2) lab
      (fun q hq => (regular q hq).1) hw).1).resolve_left (alive w hw)
  have hret (w : Plane) (hw : w∈ball 0 r) : 0<H w.1 ∧ H w.1∈J ∧ F (H w.1,w)=F (0,w) :=
    profile w hw ▸ ret w hw
  refine ⟨y,iy,lv,gy,J,r,H,F,⟨rp,patch,sf,sh,hret,lab,fun q hq => (regular q hq).1,?_,?_,?_,?_⟩,img⟩
  · intro t ht
    obtain ⟨s,e⟩ := (show F (t,0)∈range (fun s => rotate a o s y) from img ▸ ⟨t,ht,rfl⟩)
    rw [←e]
    exact ⟨(marks s).2.2.1.trans_ne gn,(marks s).2.2.2.1.trans_ne dn⟩
  · have m : ((0:ℝ),(0:Plane))∈J ×ˢ ball 0 r := ⟨patch.zeroMem,mem_ball_self rp⟩
    have l := congrArg Prod.fst (lab _ m)
    exact pure _ (subset_closure (patch.inside _ m)) ((sub_eq_zero.mp l).trans lv)
  · rintro ⟨b,w⟩ ⟨hb,hw⟩ ⟨c,v⟩ ⟨hc,hv⟩ same
    have member {s : ℝ} {k : Plane} (hs : s∈Ico 0 1) (hk : k∈ball 0 r) :
        (s*H k.1,k)∈{q : Cyl | q.2∈ball 0 r ∧ q.1∈Ico 0 (R q.2)} := by
      refine ⟨hk,mul_nonneg hs.1 (hret k hk).1.le,?_⟩
      rw [profile k hk]
      exact (mul_lt_mul_of_pos_right hs.2 (hret k hk).1).trans_eq (one_mul _)
    have e := inj (pure y (subset_closure iy) lv) (member hb hw) (member hc hv) same
    obtain rfl : w=v := congrArg Prod.snd e
    exact Prod.ext (mul_right_cancel₀ (hret w hw).1.ne' (congrArg Prod.fst e)) rfl
  · intro w hw
    simpa only [normalized,one_mul,zero_mul] using (hret w hw).2.2

/-- The radial derivative of the matching invariant is exactly one on the entire
central circle; the true angular component of the Killing generator is nonzero. -/
theorem central_frame {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
    {H : ℝ→ℝ} {F : Cyl→V} (ch : ActualChart Ω B u p ψ y J r H F) (qs : StrongQS Ω B p ψ u)
    {a o : V} {c d : ℝ} (orbit : (fun t : ℝ => F (t,0)) '' J=range (fun s => rotate a o s y))
    (jets : ∀ t : ℝ, let x := rotate a o t y
      grad (invariant a o c d) x=grad ψ x ∧ ∃ b : ℝ, b≠0 ∧ K a o x=b • u x) :
    let X := normalized F H
    (∀ q∈Icc 0 1 ×ˢ ball (0:Plane) r, ContDiffAt ℝ ∞ (killTheta X a o) q ∧
      ContDiffAt ℝ ∞ (radial X (invariant a o c d)) q) ∧
    ∀ t∈Icc (0:ℝ) 1, killTheta X a o (t,0)≠0 ∧ radial X (invariant a o c d) (t,0)=1 := by
  intro X
  let S := invariant a o c d
  have inv (q : Cyl) (hq : q∈Icc 0 1 ×ˢ ball (0:Plane) r) : (fderiv ℝ X q).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (fderiv ℝ X q).toLinearMap (ch.normalized_differential hq).2).toContinuousLinearEquiv,rfl⟩
  have sk : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have ss := invariant_smooth a o c d
  refine ⟨?_,?_⟩
  · intro q hq
    have sx := (ch.normalized_differential hq).1
    have iv := (inv q hq).contDiffAt_map_inverse.comp q (sx.fderiv_right (m:=∞) (by simp))
    exact ⟨contDiffAt_fst.comp q (iv.clm_apply (sk.contDiffAt.comp q sx)),
      ((ss.contDiffAt.comp q sx).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const⟩
  intro t ht
  have hw : (0:Plane)∈ball 0 r := mem_ball_self ch.positive
  have hit : (t,(0:Plane))∈Icc 0 1 ×ˢ ball (0:Plane) r := ⟨ht,hw⟩
  let q : Cyl := (t,(0:Plane))
  let w : Plane := 0
  let R := fun z : Plane => H z.1
  let arg := fun z : Cyl => (z.1*R z.2,z.2)
  have m : arg q∈J ×ˢ ball (0:Plane) r := ⟨ch.at_normalized_time hit,hw⟩
  have hs := ch.return_smoothAt hw
  have asmooth : ContDiffAt ℝ ∞ arg q :=
    (contDiffAt_fst.mul (hs.comp q contDiffAt_snd)).prodMk contDiffAt_snd
  have xo : X q∈range (fun h => rotate a o h y) := orbit ▸ ⟨(arg q).1,m.1,rfl⟩
  obtain ⟨τ,key⟩ := xo
  change rotate a o τ y=X q at key
  obtain ⟨matching,b,bn,bk⟩ := jets τ
  change grad S (rotate a o τ y)=grad ψ (rotate a o τ y) at matching
  rw [key] at matching bk
  have dx := ((ch.normalized_differential hit).1.differentiableAt (by simp)).hasFDerivAt
  have clock := (ch.returns w hw).1
  have angle : fderiv ℝ X q (1,0)=H w.1 • u (X q) := by
    have push := ch.normalized_push_of_no_shear hw m.1 ((H w.1,0):Cyl) (by exact map_zero _)
    rw [div_self clock.ne'] at push
    rw [push,show ((H w.1,0):Cyl)=H w.1 • ((1,0):Cyl) by simp,map_smul,ch.patch.velocity _ m]
    rfl
  have mult : fderiv ℝ X q ((b/H w.1) • ((1,0):Cyl))=K a o (X q) := by
    rw [map_smul,angle,smul_smul,div_mul_cancel₀ _ clock.ne',bk]
  have comp := (inv q hit).inverse_apply_eq.mpr mult.symm
  constructor
  · change ((fderiv ℝ X q).inverse (K a o (X q))).1≠0
    rw [comp]
    simpa using div_ne_zero bn clock.ne'
  · have inside := ch.patch.inside _ m
    have ψd := (smoothAt_of_near qs.flux.smoothFlux (subset_closure inside)).differentiableAt (by simp)
    have label : (fun z => (ψ ∘ X) z-ψ y) =ᶠ[𝓝 q] (fun z : Cyl => z.2.1) := by
      filter_upwards [asmooth.continuousAt.preimage_mem_nhds ((ch.patch.timeOpen.prod isOpen_ball).mem_nhds m)] with z hz
      exact congrArg Prod.fst (ch.labels _ hz)
    have grad := label.fderiv_eq (𝕜:=ℝ)
    let rd := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)
    have hrd : fderiv ℝ (fun z : Cyl => z.2.1) q=rd := rd.fderiv
    rw [((ψd.hasFDerivAt.comp q dx).sub_const (ψ y)).fderiv,hrd] at grad
    have v := DFunLike.congr_fun grad ((0,1,0):Cyl)
    change fderiv ℝ ψ (X q) (fderiv ℝ X q (0,1,0))=1 at v
    change fderiv ℝ (S ∘ X) q (0,1,0)=1
    rw [fderiv_comp _ (ss.differentiable (by simp) _) dx.differentiableAt,ContinuousLinearMap.comp_apply,←eval_grad,
      matching,eval_grad,v]

#print axioms marked_chart_with_orbit
#print axioms central_frame
end QSR.FrontInvariant
