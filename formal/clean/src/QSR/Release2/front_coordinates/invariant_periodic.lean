import QSR.Release2.front_coordinates.invariant_chart
import QSR.Release2.front_coordinates.transverse_periodic

/-! The three Killing components and the two invariant coefficients on the all-angle
periodic representative. Gradients are always taken before any label cutoff. -/
noncomputable section
namespace QSR.FrontInvariant
open QSR.Target QSR.LocalJet QSR.FrontMark QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.TokamakTaylor QSR.CircleElimination QSR.FrontCoordinates QSR.TransverseFlux
open Matrix Set Filter Function Metric
open scoped Topology ContDiff Interval
open private wrapped_derivative from QSR.Release2.front_coordinates.transverse_periodic
open private total_smooth from QSR.Release2.front_coupling.marked_tube

def pressure (E : Cyl→V) (S : Scalar) (q : Cyl) := fderiv ℝ (S ∘ E) q (0,0,1)

theorem actual_rotation_components {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o y : V} {J : Set ℝ} {r : ℝ} {H : ℝ→ℝ} {F : Cyl→V} (ch : ActualChart Ω B u p ψ y J r H F)
    {q : Cyl} (hw : q.2∈ball 0 r) :
    let E := periodicPosition F H
    let z := E q
    let L := fderiv ℝ E q
    L.IsInvertible ∧
    K a o z=act (K a o) ψ z • L (0,1,0)+act (K a o) (totalPressure p B) z • L (0,0,1)+
      killTheta E a o q • L (1,0,0) := by
  intro E z L
  let s := toIcoMod (p:=(1:ℝ)) zero_lt_one 0 q.1
  have rep : s∈Ico (0:ℝ) 1 := toIcoMod_mem_Ico' zero_lt_one q.1
  have inw : (s,q.2)∈Icc 0 1 ×ˢ ball (0:Plane) r := ⟨Ico_subset_Icc_self rep,hw⟩
  have sr : ContDiffOn ℝ ∞ (fun w : Plane => H w.1) (ball 0 r) := fun w h => (ch.return_smoothAt h).contDiffWithinAt
  have su x (hx : x∈Ω) := (smoothAt_of_near qs.smoothU (subset_closure hx)).of_le (by simp : (1:WithTop ℕ∞)≤∞)
  obtain ⟨_,_,germs,_⟩ := QSR.FrontPeriodic.normalized_flow_extension ch.patch su ch.smooth sr ch.returns
  have derEq : L=fderiv ℝ (normalized F H) (s,q.2) :=
    (wrapped_derivative (F:=normalized F H) q).trans ((germs _ inw).1.fderiv_eq (𝕜:=ℝ))
  have inv : L.IsInvertible := ⟨(LinearEquiv.ofBijective L.toLinearMap
    (derEq.symm ▸ (ch.normalized_differential inw).2)).toContinuousLinearEquiv,rfl⟩
  have data := ch.periodic_fields dom eq qs (q:=q) hw
  have dx := data.2.1.differentiableAt (by simp)
  have inside := data.1
  have ψd := (smoothAt_of_near qs.flux.smoothFlux (subset_closure inside)).differentiableAt (by simp)
  have td := (total_smooth eq inside).differentiableAt (by simp)
  have label : (fun z => ((ψ ∘ E) z-ψ y,(totalPressure p B ∘ E) z-totalPressure p B y)) =ᶠ[𝓝 q] Prod.snd := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hw)] with z hz
    exact (ch.periodic_fields dom eq qs (q:=z) hz).2.2.1
  have ds := ((ψd.hasFDerivAt.comp q dx.hasFDerivAt).sub_const (ψ y)).prodMk
    ((td.hasFDerivAt.comp q dx.hasFDerivAt).sub_const (totalPressure p B y))
  have dl := label.fderiv_eq (𝕜:=ℝ)
  rw [ds.fderiv,fderiv_snd] at dl
  let v := L.inverse (K a o z)
  have recover : L v=K a o z := (inv.inverse_apply_eq.mp rfl).symm
  have co := DFunLike.congr_fun dl v
  change (fderiv ℝ ψ z (L v),fderiv ℝ (totalPressure p B) z (L v))=v.2 at co
  rw [recover] at co
  have decomp : v=(act (K a o) ψ z) • ((0,1,0):Cyl)+(act (K a o) (totalPressure p B) z) • ((0,0,1):Cyl)+
      (killTheta E a o q) • ((1,0,0):Cyl) := by
    apply Prod.ext
    · simp [v,L,E,z,killTheta]
    · simpa [act] using co.symm
  exact ⟨inv,by conv_lhs => rw [←recover,decomp,map_add,map_add,map_smul,map_smul,map_smul]⟩

/-- All-angle smoothness and compact-label nondegeneracy for one fixed observable. -/
structure PeriodicFrame (E : Cyl→V) (S : Scalar) (a o : V) (r ε : ℝ) : Prop where
  smooth : ∀ q : Cyl, q.2∈ball 0 r →
    ContDiffAt ℝ ∞ (killTheta E a o) q ∧ ContDiffAt ℝ ∞ (radial E S) q ∧ ContDiffAt ℝ ∞ (pressure E S) q
  nonzero : ∀ q : Cyl, q.2∈ball 0 r → killTheta E a o q≠0 ∧ 0<radial E S q
  center : ∀ t : ℝ, radial E S (t,0)=1
  mean : ∀ w∈ball (0:Plane) r, ε≤|∫ t in (0:ℝ)..1, radial E S (t,w)/killTheta E a o (t,w)|

theorem periodic_frame_from_orbit {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o y : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    (iy : y∈Ω) (pos : 0 < |ψ y-α|) (gy : alongB B y≠0)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    {J : Set ℝ} {r : ℝ} {H : ℝ→ℝ} {F : Cyl→V} (ch : ActualChart Ω B u p ψ y J r H F)
    (orbit : (fun t : ℝ => F (t,0)) '' J=range (fun s => rotate a o s y)) :
    ∃ c d b ε : ℝ, 0<b ∧ b≤r ∧ 0<ε ∧
      PeriodicFrame (periodicPosition F H) (invariant a o c d) a o b ε := by
  obtain ⟨c,d,phy⟩ := physical_orbit_invariant dom eq qs ax axisValue iy pos gy covered
  obtain ⟨sc,center⟩ := central_frame ch qs orbit phy
  let S := invariant a o c d
  let X := normalized F H
  let E := periodicPosition F H
  obtain ⟨b,ε,bp,br,ep,good,mn⟩ := uniform_signed_mean ch.positive
    (fun q hq => ⟨(sc q hq).1.continuousAt,(sc q hq).2.continuousAt⟩) center
  have sk : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have ss := invariant_smooth a o c d
  have sr : ContDiffOn ℝ ∞ (fun w : Plane => H w.1) (ball 0 r) := fun w h => (ch.return_smoothAt h).contDiffWithinAt
  have su x (hx : x∈Ω) := (smoothAt_of_near qs.smoothU (subset_closure hx)).of_le (by simp : (1:WithTop ℕ∞)≤∞)
  obtain ⟨_,_,germs,_⟩ := QSR.FrontPeriodic.normalized_flow_extension ch.patch su ch.smooth sr ch.returns
  have strip (q : Cyl) (m : q∈Icc 0 1 ×ˢ ball (0:Plane) r) :
      killTheta E a o q=killTheta X a o q ∧ radial E S q=radial X S q := by
    have germ : E =ᶠ[𝓝 q] X := (germs _ m).1
    exact ⟨by simp only [killTheta,germ.fderiv_eq,germ.self_of_nhds],
      DFunLike.congr_fun ((germ.fun_comp S).fderiv_eq (𝕜:=ℝ)) _⟩
  have reduce (q : Cyl) (hw : q.2∈ball 0 r) :
      let s := toIcoMod (p:=(1:ℝ)) zero_lt_one 0 q.1
      killTheta E a o q=killTheta X a o (s,q.2) ∧ radial E S q=radial X S (s,q.2) := by
    intro s
    have rep : s∈Ico (0:ℝ) 1 := toIcoMod_mem_Ico' zero_lt_one q.1
    have m : (s,q.2)∈Icc 0 1 ×ˢ ball (0:Plane) r := ⟨Ico_subset_Icc_self rep,hw⟩
    have dmatch : fderiv ℝ E q=fderiv ℝ X (s,q.2) :=
      (wrapped_derivative (F:=X) q).trans ((germs _ m).1.fderiv_eq (𝕜:=ℝ))
    have zmatch : E q=X (s,q.2) := rfl
    have se := (ch.periodic_fields dom eq qs (q:=q) hw).2.1.differentiableAt (by simp)
    have sx := (ch.normalized_differential m).1.differentiableAt (by simp)
    change DifferentiableAt ℝ E q at se
    change DifferentiableAt ℝ X (s,q.2) at sx
    have sd : Differentiable ℝ S := ss.differentiable (by simp)
    exact ⟨by simp only [killTheta,dmatch,zmatch],by
      rw [radial,radial,fderiv_comp q (sd _) se,fderiv_comp (s,q.2) (sd _) sx,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,dmatch,zmatch]⟩
  refine ⟨c,d,b,ε,bp,br,ep,⟨?_,?_,?_,?_⟩⟩
  · intro q hw
    have h := ball_subset_ball br hw
    have sx := (ch.periodic_fields dom eq qs (q:=q) h).2.1
    have inv := (actual_rotation_components (a:=a) (o:=o) dom eq qs ch (q:=q) h).1
    have di := (inv.contDiffAt_map_inverse.comp q (sx.fderiv_right (m:=∞) (by simp))).clm_apply (sk.contDiffAt.comp q sx)
    have ds := (ss.contDiffAt.comp q sx).fderiv_right (m:=∞) (by simp)
    exact ⟨contDiffAt_fst.comp q di,ds.clm_apply contDiffAt_const,ds.clm_apply contDiffAt_const⟩
  · intro q hw
    obtain ⟨k,j⟩ := reduce q (ball_subset_ball br hw)
    rw [k,j]
    exact good _ ⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' zero_lt_one q.1),hw⟩
  · intro t
    rw [(reduce (t,0) (mem_ball_self ch.positive)).2]
    exact (center _ (Ico_subset_Icc_self (toIcoMod_mem_Ico' zero_lt_one t))).2
  · intro w hw
    have same := intervalIntegral.integral_congr (μ:=MeasureTheory.volume) (a:=(0:ℝ)) (b:=1) (f:=fun t => radial E S (t,w)/killTheta E a o (t,w))
      (g:=fun t => radial X S (t,w)/killTheta X a o (t,w)) fun t ht => by
        have m : t∈Icc (0:ℝ) 1 := by simpa [uIcc_of_le (zero_le_one : (0:ℝ)≤1)] using ht
        have e := strip (t,w) ⟨m,ball_subset_ball br hw⟩
        exact congrArg₂ (·/·) e.2 e.1
    rw [same]
    exact mn w hw

theorem physical_marked_mean_frame {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {z : V} (iz : z∈Ω) (pos : 0 < |ψ z-α|)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ z-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (nonconstant : ∃ y∈closure Ω, ψ y=ψ z ∧ strength B y≠strength B z)
    (pure : ∀ y∈closure Ω, ψ y=ψ z → B y ⬝ᵥ u y=0) :
    ∃ y∈Ω, ψ y=ψ z ∧ ∃ J r H F, ActualChart Ω B u p ψ y J r H F ∧
    ∃ c d b ε : ℝ, 0<b ∧ b≤r ∧ 0<ε ∧ PeriodicFrame (periodicPosition F H) (invariant a o c d) a o b ε := by
  obtain ⟨y,iy,lv,gy,J,r,H,F,ch,orbit⟩ := marked_chart_with_orbit dom eq qs ax axisValue iz pos covered nonconstant pure
  exact ⟨y,iy,lv,J,r,H,F,ch,periodic_frame_from_orbit dom eq qs ax axisValue iy (lv.symm ▸ pos) gy (lv.symm ▸ covered) ch orbit⟩

#print axioms actual_rotation_components
#print axioms physical_marked_mean_frame
end QSR.FrontInvariant
