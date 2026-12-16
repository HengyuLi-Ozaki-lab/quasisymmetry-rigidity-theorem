import QSR.Release2.front_coupling.marked_profile

/-! One physical, injective normalized generator chart at a pure regular stopping level. -/
noncomputable section
namespace QSR.FrontMark
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.TokamakTaylor
open Matrix Set Function Filter Metric
open scoped Topology ContDiff

/-- One and the same chart supplies the original time flow, the flux-only
return period, angular injectivity, the periodic seam and the normal-pressure
mark everywhere on its central circle. -/
theorem pure_stopping_flow_chart {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {z : V} (iz : z∈Ω) (pos : 0 < |ψ z-α|)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ z-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (nonconstant : ∃ y∈closure Ω, ψ y=ψ z ∧ strength B y≠strength B z)
    (pure : ∀ y∈closure Ω, ψ y=ψ z → B y ⬝ᵥ u y=0) :
    ∃ y∈Ω, ψ y=ψ z ∧ ∃ (J : Set ℝ) (r : ℝ) (H : ℝ→ℝ) (F : Cyl→V), 0<r ∧
      GeneratorFlowPatch Ω u J (ball 0 r) F ∧ ContDiffOn ℝ ∞ F (J ×ˢ ball 0 r) ∧
      ContDiffOn ℝ ∞ H (Ioo (-r) r) ∧
      (∀ w∈ball (0:ℝ×ℝ) r, 0<H w.1 ∧ H w.1∈J ∧ F (H w.1,w)=F (0,w)) ∧
      (∀ q∈J ×ˢ ball 0 r, (ψ (F q)-ψ y,totalPressure p B (F q)-totalPressure p B y)=q.2 ∧
        Function.Bijective (fderiv ℝ F q)) ∧
      (∀ t∈J, alongB B (F (t,0))≠0 ∧ fderiv ℝ (totalPressure p B) (F (t,0)) (grad ψ (F (t,0)))≠0) ∧
      let X := fun q : Cyl => F (q.1*H q.2.1,q.2)
      InjOn X (Ico 0 1 ×ˢ ball 0 r) ∧
      (∀ w∈ball (0:ℝ×ℝ) r, X (1,w)=X (0,w)) ∧
      ∀ q∈Icc 0 1 ×ˢ ball 0 r, ContDiffAt ℝ ∞ X q ∧ X q∈Ω ∧
        (ψ (X q)-ψ y,totalPressure p B (X q)-totalPressure p B y)=q.2 ∧
        HasDerivAt (fun θ => X (θ,q.2)) (H q.2.1 • u (X q)) q.1 := by
  obtain ⟨y,iy,lv,g,d,gn,dn,mark⟩ := regular_pure_mark_rotation dom eq qs axisValue iz pos covered nonconstant pure
  have gy : alongB B y≠0 := by
    have e := (mark 0).2.2.1
    simpa [rotate] using e.trans_ne gn
  obtain ⟨J,r,F,R,rp,patch,sf,sr,ret,lab,img,inj,alive,regular⟩ :=
    marked_physical_flow_return dom eq qs ax axisValue iy (lv.symm ▸ pos) gy (lv.symm ▸ covered)
  obtain ⟨H,sh,profile⟩ := return_depends_on_flux rp sr fun w hw =>
    (mul_eq_zero.mp (return_derivative_constraints dom eq qs patch sr (fun b hb => (ret b hb).2) lab
      (fun q hq => (regular q hq).1) hw).1).resolve_left (alive w hw)
  have hret (w : ℝ×ℝ) (hw : w∈ball 0 r) : 0<H w.1 ∧ H w.1∈J ∧ F (H w.1,w)=F (0,w) :=
    profile w hw ▸ ret w hw
  let X := fun q : Cyl => F (q.1*H q.2.1,q.2)
  refine ⟨y,iy,lv,J,r,H,F,rp,patch,sf,sh,hret,fun q hq => ⟨lab q hq,(regular q hq).1⟩,?_,?_,?_,?_⟩
  · intro t ht
    have mem : F (t,0)∈range (fun s => rotate a o s y) := img ▸ (show F (t,0)∈(fun b : ℝ => F (b,0)) '' J from ⟨t,ht,rfl⟩)
    obtain ⟨s,e⟩ := mem
    rw [←e]
    exact ⟨(mark s).2.2.1.trans_ne gn,(mark s).2.2.2.1.trans_ne dn⟩
  · rintro ⟨b,w⟩ ⟨hb,hw⟩ ⟨c,v⟩ ⟨hc,hv⟩ same
    have member {s : ℝ} {k : ℝ×ℝ} (hs : s∈Ico 0 1) (hk : k∈ball 0 r) :
        (s*H k.1,k)∈{q : Cyl | q.2∈ball 0 r ∧ q.1∈Ico 0 (R q.2)} := by
      refine ⟨hk,mul_nonneg hs.1 (hret k hk).1.le,?_⟩
      rw [profile k hk]
      exact (mul_lt_mul_of_pos_right hs.2 (hret k hk).1).trans_eq (one_mul _)
    have e := inj (pure y (subset_closure iy) lv) (member hb hw) (member hc hv) same
    obtain rfl : w=v := congrArg Prod.snd e
    exact Prod.ext (mul_right_cancel₀ (hret w hw).1.ne' (congrArg Prod.fst e)) rfl
  · intro w hw
    simpa only [one_mul,zero_mul] using (hret w hw).2.2
  · intro q hq
    obtain ⟨ht,hw⟩ := hq
    have m : (q.1*H q.2.1,q.2)∈J ×ˢ ball 0 r := by
      refine ⟨patch.timeConvex.ordConnected.out patch.zeroMem (hret q.2 hw).2.1 ⟨mul_nonneg ht.1 (hret q.2 hw).1.le,?_⟩,hw⟩
      exact (mul_le_mul_of_nonneg_right ht.2 (hret q.2 hw).1.le).trans (one_mul _).le
    have dist : q.2.1∈Ioo (-r) r := by
      rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff] at hw
      exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using hw.1)
    have shake := (sh.contDiffAt (isOpen_Ioo.mem_nhds dist)).comp q (contDiffAt_fst.comp q contDiffAt_snd)
    have posF := sf.contDiffAt ((patch.timeOpen.prod isOpen_ball).mem_nhds m)
    have st : ContDiffAt ℝ ∞ X q := posF.comp q ((contDiffAt_fst.mul shake).prodMk contDiffAt_snd)
    refine ⟨st,patch.inside _ m,lab _ m,?_⟩
    have der := (posF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f:=fun t : ℝ => (t*H q.2.1,q.2)) q.1 (((hasDerivAt_id q.1).mul_const _).prodMk (hasDerivAt_const _ _))
    have dir : ((1*H q.2.1,0):Cyl)=H q.2.1 • ((1,0):Cyl) := by simp
    rw [dir,map_smul,patch.velocity _ m] at der
    exact der

#print axioms pure_stopping_flow_chart
end QSR.FrontMark
