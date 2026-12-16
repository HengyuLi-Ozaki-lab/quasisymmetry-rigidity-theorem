import QSR.TokamakPolarPhase
import QSR.TokamakInverseDisk
import QSR.TokamakRelabel

/-! A single open physical label disk for a given actual time average, its genuine
smooth inverse, and the scalar phase of that same section. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.CircleElimination QSR.Rotation Set Filter Function Matrix Metric
open scoped ContDiff Topology

theorem tokamak_open_section {b o : V} {R₂ T r : ℝ} {F : Cyl → V}
    (bn : b ≠ 0) (rp : 0 < R₂) (hr : 0 < r) :
    let U := tokamakTurnEquiv b
    let A := tokamakFlowAverage T U o F
    let m := tokamakFlowMean T U o F
    let P := fun w : Plane => tokamakPhysicalNormal b o R₂ (A (0,w))
    let d := tokamakAngularSpeed b
    let R := Real.sqrt R₂
    (∀ w ∈ ball (0:Plane) r, ContDiffAt ℝ ∞ A (0,w)) →
    Surjective (fderiv ℝ A (0,0)) → b ⬝ᵥ (A (0,0)-o) = 0 →
    (A (0,0)-o) ⬝ᵥ (A (0,0)-o) = R₂ →
    ∃ (f : TokamakPolarFrame) (S : Plane → Plane) (ρ : ℝ), 0 < ρ ∧
      b = d • f.n ∧ m 0 = R • f.e1 ∧ f.phase m 0 = 0 ∧ P 0 = 0 ∧ S 0 = 0 ∧
      ∀ p ∈ ball (0:Plane) ρ,
        S p ∈ ball (0:Plane) r ∧ ContDiffAt ℝ ∞ S p ∧ ContDiffAt ℝ ∞ P (S p) ∧
        ContDiffAt ℝ ∞ (f.phase m) (S p) ∧ P (S p) = p ∧
        (S ∘ P =ᶠ[𝓝 (S p)] id) ∧ 0 < R+p.1 ∧
        ∀ φ : ℝ, f.cylinder o R (φ,p) = A (tokamakToLabels d (f.phase m) S (φ,p)) := by
  intro U A m P d R sm onto perp radius
  let W := ball (0:Plane) r
  have w₀ : 0 ∈ W := mem_ball_self hr
  have nW : W ∈ 𝓝 (0:Plane) := isOpen_ball.mem_nhds w₀
  have dn : d ≠ 0 := (tokamak_angular_speed_pos bn).ne'
  have rs : 0 < R := Real.sqrt_pos.mpr rp
  have da := sm 0 w₀
  have sector : (fun w : Plane => A (0,w)-o) = m := by
    funext w
    change (o+tokamakTurn b 0 (m w))-o = m w
    rw [add_sub_cancel_left,tokamakTurn_zero]
    rfl
  have ds (w : Plane) (hw : w ∈ W) : ContDiffAt ℝ ∞ m w := by
    rw [← sector]
    exact ((sm w hw).comp w (contDiffAt_const.prodMk contDiffAt_id)).sub contDiffAt_const
  obtain ⟨f,hb,hx,hphase,_,chart⟩ := tokamak_actual_average_polar_phase (T := T) (F := F)
    bn rp da perp radius
  change m 0 = R • f.e1 at hx
  have tangent : fderiv ℝ A (0,0) et = K b o (A (0,0)) := by
    have arg : HasDerivAt (fun t : ℝ => (t,(0:Plane))) et 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (0:Plane))
    have path : HasDerivAt (fun t : ℝ => o+tokamakTurn b t (m 0)) (fderiv ℝ A (0,0) et) 0 :=
      (da.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t,(0:Plane))) 0 arg
    have result := path.unique ((tokamakTurn_path b (m 0) 0).const_add o)
    change fderiv ℝ A (0,0) et = b ×₃ ((o+tokamakTurn b 0 (m 0))-o)
    rw [add_sub_cancel_left]
    exact result
  obtain ⟨n₀,ns,_,S₀,s₀,ss,sl,sr⟩ := tokamak_orbit_labels_local_inverse da onto bn rp perp radius
    ⟨1,by simpa using tangent⟩
  obtain ⟨p₀,_,S,zero,smooth₀,left,right⟩ :=
    tokamak_physical_normal_inverse_of_orbit_inverse n₀ ns s₀ ss sl sr rs dn
  change P 0 = 0 at p₀
  change S ∘ P =ᶠ[𝓝 (0:Plane)] id at left
  change P ∘ S =ᶠ[𝓝 (0:Plane)] id at right
  let z := fun w : Plane => (b ⬝ᵥ m w)/d
  let sq := fun w : Plane => m w ⬝ᵥ m w - (z w)^2
  have sz (w : Plane) (hw : w ∈ W) : ContDiffAt ℝ ∞ z w :=
    ((dotCLM b).contDiff.contDiffAt.comp w (ds w hw)).div_const d
  have sr₂ (w : Plane) (hw : w ∈ W) : ContDiffAt ℝ ∞ sq w :=
    ((dotCLM.contDiff.contDiffAt.comp w (ds w hw)).clm_apply (ds w hw)).sub ((sz w hw).pow 2)
  have mark := congrFun sector (0:Plane)
  change A (0,0)-o = m 0 at mark
  have sqPos : 0 < sq 0 := by
    change 0 < m 0 ⬝ᵥ m 0 - ((b ⬝ᵥ m 0)/d)^2
    rw [← mark,perp,radius,zero_div]
    simpa using rp
  have form : P = fun w => (Real.sqrt (sq w) - R,z w) := by
    funext w
    change tokamakPhysicalNormal b o R₂ (A (0,w)) = _
    rw [tokamak_physical_normal_formula b o rp.le]
    change (Real.sqrt ((A (0,w)-o) ⬝ᵥ (A (0,w)-o) - ((b ⬝ᵥ (A (0,w)-o)) / d)^2)-R,
      (b ⬝ᵥ (A (0,w)-o))/d) = _
    rw [show A (0,w)-o = m w from congrFun sector w]
  have smoothP : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ P w := by
    filter_upwards [nW,(sr₂ 0 w₀).continuousAt (Ioi_mem_nhds sqPos)] with w hw pos
    rw [form]
    exact (((sr₂ w hw).sqrt (ne_of_gt pos)).sub contDiffAt_const).prodMk (sz w hw)
  have xx : f.e1 ⬝ᵥ m 0 = R := by rw [hx,dotProduct_smul,f.unit1,smul_eq_mul,mul_one]
  have dxx := (dotCLM f.e1).contDiff.contDiffAt.comp 0 (ds 0 w₀)
  have xpos : 0 < f.e1 ⬝ᵥ m 0 := xx.symm ▸ rs
  have smoothDelta : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ (f.phase m) w := by
    filter_upwards [nW,dxx.continuousAt (Ioi_mem_nhds xpos)] with w hw pos
    exact Real.contDiff_arctan.contDiffAt.comp w
      (((dotCLM f.e2).contDiff.contDiffAt.comp w (ds w hw)).div
        ((dotCLM f.e1).contDiff.contDiffAt.comp w (ds w hw)) (ne_of_gt pos))
  obtain ⟨rS,rs₀,ssDisk⟩ := tokamak_normal_inverse_smooth_disk zero smoothP
    (smooth₀.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)) left right
  have tS : Tendsto S (𝓝 0) (𝓝 0) := by simpa only [zero] using smooth₀.continuousAt.tendsto
  have same : ∀ᶠ p in 𝓝 (0:Plane),
      S p ∈ W ∧ ContDiffAt ℝ ∞ S p ∧ ContDiffAt ℝ ∞ P (S p) ∧
      ContDiffAt ℝ ∞ (f.phase m) (S p) ∧ P (S p) = p ∧
      (S ∘ P =ᶠ[𝓝 (S p)] id) ∧ 0 < R+p.1 ∧
      ∀ φ : ℝ, f.cylinder o R (φ,p) = A (tokamakToLabels d (f.phase m) S (φ,p)) := by
    filter_upwards [tS nW,isOpen_ball.mem_nhds (mem_ball_self rs₀),tS.eventually smoothP,
      tS.eventually smoothDelta,right,tS.eventually left.eventuallyEq_nhds,
      tS.eventually chart] with p hp hs sp sd fixp germ rot
    change P (S p) = p at fixp
    have rpos : 0 < R+(P (S p)).1 := rot.1
    refine ⟨hp,ssDisk p hs,sp,sd,fixp,germ,fixp ▸ rpos,?_⟩
    intro φ
    let ts := (φ-f.phase m (S p))/d
    have angle : d*ts + f.phase m (S p) = φ := by dsimp [ts]; field_simp
    have eqn : f.cylinder o R (d*ts+f.phase m (S p),P (S p)) = A (ts,S p) := rot.2 ts
    rwa [angle,fixp] at eqn
  obtain ⟨ρ,positive,small⟩ := Metric.mem_nhds_iff.mp same
  exact ⟨f,S,ρ,positive,hb,hx,hphase,p₀,zero,fun _ h => small h⟩

#print axioms tokamak_open_section
end QSR.Target
