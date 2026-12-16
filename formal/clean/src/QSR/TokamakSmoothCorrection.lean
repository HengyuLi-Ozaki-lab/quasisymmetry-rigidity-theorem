import QSR.TokamakCircleTheorem
import QSR.RotationCurl

/-! All-order flatness of the pressure-corrected rotation fields on the circle,
obtained by differentiating the original equilibrium force balance. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.RotationCurl QSR.Current QSR.FluxTransport
open Matrix Filter Set Function
open scoped Topology ContDiff
open private jets_pair jets_comp jets_of_germ jets_value jets_derivative from QSR.TokamakChartJet
open private curlL current_eq from QSR.Current

section Taylor
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem jet_map {f g : E → F} {x : E} (sf : ContDiffAt ℝ ∞ f x) (sg : ContDiffAt ℝ ∞ g x)
    (eqn : ftaylorSeries ℝ f x = ftaylorSeries ℝ g x) {A : F → G} (sA : ContDiffAt ℝ ∞ A (f x)) :
    ftaylorSeries ℝ (A ∘ f) x = ftaylorSeries ℝ (A ∘ g) x := by
  have same := jets_value eqn
  exact jets_comp sf sg sA (same ▸ sA) eqn (congrArg (ftaylorSeries ℝ A) same)

private theorem flat_iff_jet {f : E → F} {x : E} :
    (∀ n : ℕ, iteratedFDeriv ℝ n f x = 0) ↔ ftaylorSeries ℝ f x = ftaylorSeries ℝ (0 : E → F) x := by
  constructor
  · intro h
    funext n
    change iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n (fun _ : E => (0:F)) x
    rw [h,iteratedFDeriv_zero_fun]
    rfl
  · intro h n
    have eqn := congrFun h n
    change iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n (fun _ : E => (0:F)) x at eqn
    simpa only [iteratedFDeriv_zero_fun,Pi.zero_apply] using eqn
end Taylor

/-- The pressure-variation gradient in a genuine open equilibrium region.
Only the differentiability of the input fields and force balance are used. -/
theorem tokamak_pressure_rotation_gradient {Ω : Set V} {B : Field} {p : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (a o : V) {x : V} (hx : x ∈ Ω) :
    grad (act (K a o) p) x = current (variation (K a o) B) x ×₃ B x +
      current B x ×₃ variation (K a o) B x := by
  have two : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hp := (smoothAt_of_near he.smoothP (subset_closure hx)).of_le two
  have hb := smoothAt_of_near he.smoothB (subset_closure hx)
  have force : grad p =ᶠ[𝓝 x] fun y => current B y ×₃ B y :=
    Filter.mem_of_superset (ho.isOpen.mem_nhds hx) fun y hy => (he.force y hy).symm
  have Vforce : variation (K a o) (grad p) x = variation (K a o) (fun y => current B y ×₃ B y) x := by
    simp only [variation,force.fderiv_eq,force.self_of_nhds]
  rw [← rotation_grad hp a o,Vforce,variation_cross (current_smoothAt hb |>.differentiableAt (by simp))
    (hb.differentiableAt (by simp)),curl_variation (hb.of_le two) a o]

/-- If the true magnetic commutator is flat and the pressure rotation has zero
value, its pressure correction and the scalar 2 B·U have zero complete jets. -/
theorem tokamak_flat_corrected_of_flat_rotation {Ω : Set V} {B : Field} {p : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (a o : V) {x : V} (hx : x ∈ Ω)
    (mark : act (K a o) p x = 0) (flat : ∀ n, iteratedFDeriv ℝ n (variation (K a o) B) x = 0) :
    (∀ n, iteratedFDeriv ℝ n (act (K a o) p) x = 0) ∧
    (∀ n, iteratedFDeriv ℝ n (corrected (K a o) B p) x = 0) ∧
    (∀ n, iteratedFDeriv ℝ n (scalarVariation (K a o) B p) x = 0) ∧
    ∀ n, iteratedFDeriv ℝ n (fun y => 2 * (B y ⬝ᵥ corrected (K a o) B p y)) x = 0 := by
  let X := K a o
  let W := variation X B
  let y := act X p
  let U := corrected X B p
  let J := current B
  let h := strength B
  have sB := smoothAt_of_near he.smoothB (subset_closure hx)
  have sp := smoothAt_of_near he.smoothP (subset_closure hx)
  have sX : ContDiffAt ℝ ∞ X x := (crossCLM a).contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  have sW : ContDiffAt ℝ ∞ W x := ((sB.fderiv_right (m := ∞) (by simp)).clm_apply sX).sub
    ((sX.fderiv_right (m := ∞) (by simp)).clm_apply sB)
  have sy : ContDiffAt ℝ ∞ y x := (sp.fderiv_right (m := ∞) (by simp)).clm_apply sX
  have sJ : ContDiffAt ℝ ∞ J x := current_smoothAt sB
  have scW := current_smoothAt sW
  have s0 : ContDiffAt ℝ ∞ (0 : Field) x := contDiffAt_const
  have W0 : ftaylorSeries ℝ W x = ftaylorSeries ℝ (0 : Field) x := flat_iff_jet.mp flat
  have cW0 : ftaylorSeries ℝ (current W) x = ftaylorSeries ℝ (0 : Field) x := by
    have h' := jet_map (sW.fderiv_right (m := ∞) (by simp)) (s0.fderiv_right (m := ∞) (by simp))
      (jets_derivative W0) curlL.contDiff.contDiffAt
    rw [current_eq W]
    simpa only [fderiv_zero, map_zero,Function.comp_def,Pi.zero_apply] using h'
  let fields := fun z => ((current W z,B z),(J z,W z))
  let clean := fun z => (((0:V),B z),(J z,(0:V)))
  let crossSum := fun v : (V × V) × (V × V) => v.1.1 ×₃ v.1.2 + v.2.1 ×₃ v.2.2
  have A := jets_pair scW s0 sB sB cW0 rfl
  have C := jets_pair sJ sJ sW s0 rfl W0
  have args := jets_pair (scW.prodMk sB) (s0.prodMk sB) (sJ.prodMk sW) (sJ.prodMk s0) A C
  have sarg : ContDiffAt ℝ ∞ fields x := (scW.prodMk sB).prodMk (sJ.prodMk sW)
  have scl : ContDiffAt ℝ ∞ clean x := (s0.prodMk sB).prodMk (sJ.prodMk s0)
  have sc : ContDiff ℝ ∞ crossSum := ((crossCLM.contDiff.comp contDiff_fst.fst).clm_apply contDiff_fst.snd).add
    ((crossCLM.contDiff.comp contDiff_snd.fst).clm_apply contDiff_snd.snd)
  have e : grad y =ᶠ[𝓝 x] crossSum ∘ fields :=
    Filter.mem_of_superset (ho.isOpen.mem_nhds hx) fun w hw => tokamak_pressure_rotation_gradient ho he a o hw
  have clean0 : crossSum ∘ clean = (0 : Field) := by funext w; simp [crossSum,clean]
  have gradFlat : ftaylorSeries ℝ (grad y) x = ftaylorSeries ℝ (0 : Field) x := by
    exact (jets_of_germ e).trans ((jet_map sarg scl args sc.contDiffAt).trans (congrArg (fun f : Field => ftaylorSeries ℝ f x) clean0))
  have sg : ContDiffAt ℝ ∞ (grad y) x := (sc.contDiffAt.comp x sarg).congr_of_eventuallyEq e
  have dual : fderiv ℝ y = dotCLM ∘ grad y := by
    funext w
    apply ContinuousLinearMap.ext
    intro v
    exact (eval_grad y w v).symm.trans (dotProduct_comm ..)
  have dflat : ftaylorSeries ℝ (fderiv ℝ y) x = ftaylorSeries ℝ (0 : V → V →L[ℝ] ℝ) x := by
    rw [dual]
    simpa only [Function.comp_def,Pi.zero_apply,map_zero] using jet_map sg s0 gradFlat dotCLM.contDiff.contDiffAt
  have yflat : ∀ n, iteratedFDeriv ℝ n y x = 0 := by
    intro n
    cases n with
    | zero => ext v; exact mark
    | succ n =>
      ext v
      rw [iteratedFDeriv_succ_apply_right,(flat_iff_jet.mpr dflat) n]
      rfl
  have sh : ContDiffAt ℝ ∞ h x := (dotCLM.contDiff.contDiffAt.comp x sB).clm_apply sB
  have hn : h x ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero x (subset_closure hx))
  let b := fun w : V => (h w)⁻¹ • B w
  have sb : ContDiffAt ℝ ∞ b x := (sh.inv hn).smul sB
  have joined := jets_pair sy (contDiffAt_const (c := (0:ℝ))) sb sb (flat_iff_jet.mp yflat) rfl
  have mul : ContDiff ℝ ∞ (fun v : ℝ × V => v.1 • v.2) := contDiff_fst.smul contDiff_snd
  have mjet := jet_map (sy.prodMk sb) ((contDiffAt_const (c := (0:ℝ))).prodMk sb) joined mul.contDiffAt
  have M0 : ftaylorSeries ℝ (fun w => y w • b w) x = ftaylorSeries ℝ (0 : Field) x := by
    simpa [Function.comp_def] using mjet
  have pair := jets_pair sW s0 (sy.smul sb) s0 W0 M0
  have add : ContDiff ℝ ∞ (fun v : V × V => v.1+v.2) := contDiff_fst.add contDiff_snd
  have Udef : U = fun w => W w + y w • b w := by
    funext w
    simp only [U,corrected,W,y,b,h,div_eq_mul_inv,smul_smul]
  have su : ContDiffAt ℝ ∞ U x := Udef ▸ sW.add (sy.smul sb)
  have ujet : ftaylorSeries ℝ U x = ftaylorSeries ℝ (0 : Field) x := by
    rw [Udef]
    simpa [Function.comp_def] using jet_map (sW.prodMk (sy.smul sb)) (s0.prodMk s0) pair add.contDiffAt
  have dot : ContDiff ℝ ∞ (fun v : V × V => 2*(v.1 ⬝ᵥ v.2)) :=
    contDiff_const.mul ((dotCLM.contDiff.comp contDiff_fst).clm_apply contDiff_snd)
  have dotJet : ftaylorSeries ℝ (fun w => 2*(B w ⬝ᵥ U w)) x = ftaylorSeries ℝ (0 : Scalar) x := by
    have args' := jets_pair sB sB su s0 rfl ujet
    simpa [Function.comp_def] using jet_map (sB.prodMk su) (sB.prodMk s0) args' dot.contDiffAt
  have scalar : scalarVariation X B p =ᶠ[𝓝 x] fun w => 2*(B w ⬝ᵥ U w) :=
    Filter.mem_of_superset (ho.isOpen.mem_nhds hx) fun w hw => scalar_eq_dot he hw a o
  exact ⟨yflat,flat_iff_jet.mpr ujet,flat_iff_jet.mpr ((jets_of_germ scalar).trans dotJet),flat_iff_jet.mpr dotJet⟩

/-- Every critical axis point of a smooth circular Revision 4 input is an
all-order Cartesian zero of the pressure rotation, corrected magnetic field,
and scalar variation, including its literal expression 2 B·U. -/
theorem strongQS_circle_axis_flat_correction {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔ a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂) :
    ∀ x ∈ closure Ω, grad ψ x = 0 →
      (∀ n, iteratedFDeriv ℝ n (act (K a o) p) x = 0) ∧
      (∀ n, iteratedFDeriv ℝ n (corrected (K a o) B p) x = 0) ∧
      (∀ n, iteratedFDeriv ℝ n (scalarVariation (K a o) B p) x = 0) ∧
      ∀ n, iteratedFDeriv ℝ n (fun y => 2*(B y ⬝ᵥ corrected (K a o) B p y)) x = 0 := by
  intro x hx hc
  obtain ⟨_,_,inside,axis,_⟩ := hq.flux.axis
  have mark : act (K a o) p x = 0 := by
    rw [act,← eval_grad,axis_pressure_gradient_zero ho he.smoothP hq.flux hx hc,dotProduct_zero]
  exact tokamak_flat_corrected_of_flat_rotation ho he a o (inside ((axis _ hx).mp hc)) mark
    (strongQS_circle_axis_flat_rotation ho he hq an rp circle x hx hc)

#print axioms tokamak_pressure_rotation_gradient
#print axioms tokamak_flat_corrected_of_flat_rotation
#print axioms strongQS_circle_axis_flat_correction
end QSR.Target
