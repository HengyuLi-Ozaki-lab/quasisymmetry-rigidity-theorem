import QSR.Release2.front_coordinates.transverse_coordinates

/-! Smooth and quantitatively nonzero angular coefficient of the original transverse field. -/
noncomputable section
namespace QSR.FrontCoordinates
open QSR.Target QSR.LocalJet QSR.FrontMark QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.TransverseFlux QSR.TokamakTaylor Matrix Set Filter Metric Function
open scoped Topology ContDiff

def sectionSpeed (F : Cyl→V) (B : Field) (w : ℝ×ℝ) := alongB B (F (0,w))
def sectionPairing (F : Cyl→V) (B u : Field) (w : ℝ×ℝ) := pairing B u (F (0,w))
def angularCoefficient (F : Cyl→V) (H : ℝ→ℝ) (B : Field) (p : Scalar) (w : ℝ×ℝ) : ℝ :=
  -(normComponents F H (transverse B p) w).1/sectionSpeed F B w

namespace ActualChart
variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ} {H : ℝ→ℝ} {F : Cyl→V}
variable (ch : ActualChart Ω B u p ψ y J r H F)
include ch

theorem normalized_components_smooth {Y : Field} (sy : ∀ x∈Ω,ContDiffAt ℝ ∞ Y x) :
    ContDiffOn ℝ ∞ (normComponents F H Y) (ball 0 r) := by
  have inv w hw := ch.nonsingular (0,w) (ch.base_mem hw)
  have sp := (pullBase_data ch.patch ch.smooth sy inv).1
  intro w hw
  have reg := sp.contDiffAt (isOpen_ball.mem_nhds hw)
  exact (((contDiffAt_fst.comp w reg).div (ch.return_smoothAt hw) (ch.returns w hw).1.ne').prodMk
    (contDiffAt_snd.comp w reg)).contDiffWithinAt

theorem section_data_smooth (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) :
    ContDiffOn ℝ ∞ (sectionSpeed F B) (ball 0 r) ∧ ContDiffOn ℝ ∞ (sectionPairing F B u) (ball 0 r) := by
  have data (w : ℝ×ℝ) (hw : w∈ball 0 r) :
      ContDiffAt ℝ ∞ (sectionSpeed F B) w ∧ ContDiffAt ℝ ∞ (sectionPairing F B u) w := by
    have m := ch.base_mem hw
    have cl := subset_closure (ch.patch.inside (0,w) m)
    have fs := ch.smooth.contDiffAt ((ch.patch.timeOpen.prod isOpen_ball).mem_nhds m)
    have sectionMap : ContDiffAt ℝ ∞ (fun z : ℝ×ℝ => ((0:ℝ),z)) w := contDiffAt_const.prodMk contDiffAt_id
    have bs := smoothAt_of_near eq.smoothB cl
    have us := smoothAt_of_near qs.smoothU cl
    have ff := fs.comp w sectionMap
    exact ⟨(QSR.VacuumRank.data_smooth bs).2.1.comp w ff,
      ((dotCLM.contDiff.contDiffAt.comp w (bs.comp (g:=B) w ff)).clm_apply (us.comp (g:=u) w ff))⟩
  exact ⟨fun w hw => (data w hw).1.contDiffWithinAt, fun w hw => (data w hw).2.contDiffWithinAt⟩

/-- The actual central angular coefficient, with the period and magnetic speed
in the denominator. This fixes its sign and rules out cancellation at the mark. -/
theorem coefficient_at_center (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) :
    let x := F (0,0)
    angularCoefficient F H B p 0 =
      fderiv ℝ (totalPressure p B) x (grad ψ x)/((u x ⬝ᵥ u x)*H 0*sectionSpeed F B 0) ∧
      angularCoefficient F H B p 0≠0 := by
  let x := F (0,0)
  have hw : (0:ℝ×ℝ)∈ball 0 r := mem_ball_self ch.positive
  have m := ch.base_mem hw
  have ip := ch.patch.inside (0,0) m
  have mark := ch.mark 0 ch.patch.zeroMem
  have g : sectionSpeed F B 0≠0 := mark.1
  have f := pure_characteristic dom eq qs ip ch.pureCenter
  have un : u x≠0 := fun e => (show et≠(0:Cyl) by simp [et])
    ((ch.nonsingular (0,0) m).1 ((ch.patch.velocity (0,0) m).trans (e.trans (map_zero (fderiv ℝ F (0,0))).symm)))
  have un2 := dotProduct_self_eq_zero.not.mpr un
  have h0 : H 0≠0 := (ch.returns 0 hw).1.ne'
  let v := pullBase F (transverse B p) 0
  have zv := (ch.raw_components dom eq qs hw).2.2 0 ch.patch.zeroMem |>.2
  have eqn : (u x ⬝ᵥ u x) • v=-(fderiv ℝ (totalPressure p B) x (grad ψ x)) • et := by
    apply (ch.nonsingular (0,0) m).1
    rw [map_smul,map_smul,show fderiv ℝ F (0,0) v=transverse B p x from zv,
      show fderiv ℝ F (0,0) et=u x from ch.patch.velocity (0,0) m]
    exact f
  have first := congrArg Prod.fst eqn
  change (u x ⬝ᵥ u x)*v.1=-(fderiv ℝ (totalPressure p B) x (grad ψ x))*1 at first
  have val : angularCoefficient F H B p 0 =
      fderiv ℝ (totalPressure p B) x (grad ψ x)/((u x ⬝ᵥ u x)*H 0*sectionSpeed F B 0) := by
    change -(v.1/H 0)/sectionSpeed F B 0=_
    field_simp [un2,h0,g]
    linear_combination -(H 0*sectionSpeed F B 0)*first
  exact ⟨val,val.trans_ne (div_ne_zero mark.2 (mul_ne_zero (mul_ne_zero un2 h0) g))⟩

/-- Uniform lower bounds for both factors on a closed disk lying strictly inside
the actual chart. The coefficient is smooth on an open neighborhood of this disk. -/
theorem nonzero_coefficient_band (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) :
    ∃ ε>0, 2*ε<r ∧ ∃ δ>0,
      ContDiffOn ℝ ∞ (angularCoefficient F H B p) (ball 0 (2*ε)) ∧
      ∀ w∈closedBall (0:ℝ×ℝ) ε, δ≤|angularCoefficient F H B p w| ∧ δ≤|sectionSpeed F B w| := by
  let a := angularCoefficient F H B p
  let g := sectionSpeed F B
  have hw : (0:ℝ×ℝ)∈ball 0 r := mem_ball_self ch.positive
  have g0 : g 0≠0 := (ch.mark 0 ch.patch.zeroMem).1
  have a0 : a 0≠0 := (ch.coefficient_at_center dom eq qs).2
  have gs := (ch.section_data_smooth eq qs).1
  have zs := ch.normalized_components_smooth (Y:=transverse B p) (fun _ hx => transverse_smooth eq hx)
  have aSmooth (w : ℝ×ℝ) (hw : w∈ball 0 r) (gn : g w≠0) : ContDiffAt ℝ ∞ a w :=
    ((contDiffAt_fst.comp w (zs.contDiffAt (isOpen_ball.mem_nhds hw))).neg).div
      (gs.contDiffAt (isOpen_ball.mem_nhds hw)) gn
  let δ := min |a 0| |g 0|/2
  have ap := abs_pos.mpr a0
  have gp := abs_pos.mpr g0
  have dp : 0<δ := div_pos (lt_min ap gp) (by norm_num)
  have alp : δ < |a 0| := by dsimp only [δ]; linarith [min_le_left |a 0| |g 0|]
  have glp : δ < |g 0| := by dsimp only [δ]; linarith [min_le_right |a 0| |g 0|]
  have near : ∀ᶠ w in 𝓝 (0:ℝ×ℝ), δ < |a w| ∧ δ < |g w| := ( (aSmooth 0 hw g0).continuousAt.abs.eventually
    (Ioi_mem_nhds alp)).and ((gs.contDiffAt (isOpen_ball.mem_nhds hw)).continuousAt.abs.eventually (Ioi_mem_nhds glp))
  obtain ⟨ρ,ρp,ball⟩ := Metric.mem_nhds_iff.mp near
  let ε := min r ρ/4
  have ep : 0<ε := div_pos (lt_min ch.positive ρp) (by norm_num)
  have er : 2*ε<r := by dsimp only [ε]; linarith [min_le_left r ρ,ch.positive]
  have eρ : 2*ε<ρ := by dsimp only [ε]; linarith [min_le_right r ρ]
  refine ⟨ε,ep,er,δ,dp,?_,?_⟩
  · intro w hw
    have h := ball (ball_subset_ball eρ.le hw)
    exact (aSmooth w (ball_subset_ball er.le hw) (abs_pos.mp (dp.trans h.2))).contDiffWithinAt
  · intro w hw
    have h := ball (closedBall_subset_ball (show ε<ρ by linarith) hw)
    exact ⟨h.1.le,h.2.le⟩

/-- The radial and angular columns of a fixed total-pressure slice push back to
the original vector, with the exact sign used by ProjectedTransport.Chart. -/
theorem physical_Z_components (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {q : Cyl} (hw : q.2∈ball 0 r) (ht : q.1*H q.2.1∈J) (gn : sectionSpeed F B q.2≠0) :
    let X := normalized F H
    let g := sectionSpeed F B q.2
    let C := sectionPairing F B u q.2
    let a := angularCoefficient F H B p q.2
    transverse B p (X q) = (-(C*g)) • fderiv ℝ X q ex + (-(a*g)) • fderiv ℝ X q et ∧
      act B (totalPressure p B) (X q)=g ∧ pairing B u (X q)=C ∧
      u (X q)=(H q.2.1)⁻¹ • fderiv ℝ X q et := by
  let k := normComponents F H (transverse B p) q.2
  let g := sectionSpeed F B q.2
  let C := sectionPairing F B u q.2
  let a := angularCoefficient F H B p q.2
  have aeq : -(a*g)=k.1 := by dsimp only [a,angularCoefficient,g,k]; rw [div_mul_cancel₀ _ gn,neg_neg]
  have lab := (ch.raw_components dom eq qs hw).2.1
  change k.2=(-(C)*g,0) at lab
  have coords : k=(-(C*g)) • ex+(-(a*g)) • et := by
    rw [aeq]
    exact Prod.ext (by simp [ex,et]) (by simp [ex,et,lab,neg_mul])
  have push := (ch.normalized_fields dom eq qs hw ht).2.symm
  change transverse B p (normalized F H q)=fderiv ℝ (normalized F H) q k at push
  have inside := ch.patch.inside (q.1*H q.2.1,q.2) ⟨ht,hw⟩
  have vel := ch.normalized_push_of_no_shear hw ht et (by change fderiv ℝ _ _ 0=0; exact map_zero _)
  have ucl : (((et:Cyl).1/H q.2.1,et.2):Cyl)=(H q.2.1)⁻¹ • et := by simp [et,one_div]
  rw [ucl,map_smul,show fderiv ℝ F (q.1*H q.2.1,q.2) et=u (normalized F H q) from
    ch.patch.velocity _ ⟨ht,hw⟩] at vel
  refine ⟨by rw [push,coords,map_add,map_smul,map_smul],?_,?_,vel.symm⟩
  · exact (total_along_field eq inside).trans (strongQS_generator_flow_observations dom eq qs ch.patch ht hw).2.1
  · exact strongQS_generator_flow_magnetic_dot_generator dom eq qs ch.patch hw ht

#print axioms coefficient_at_center
#print axioms normalized_components_smooth
#print axioms section_data_smooth
#print axioms nonzero_coefficient_band
#print axioms physical_Z_components
end ActualChart
end QSR.FrontCoordinates
