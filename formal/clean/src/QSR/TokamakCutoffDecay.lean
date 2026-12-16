import QSR.TokamakSmoothCorrection
import Mathlib.Analysis.Calculus.MeanValue

/-! Pointwise power decay of all derivatives at a flat point, and the common
interior ball controlling the physical fields used in the inner cutoff. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport Filter Set Metric Asymptotics Matrix
open scoped Topology ContDiff

/-- At one C∞ point with zero full jet, every Fréchet derivative decays faster
than each power of the distance to that point. The neighbourhood may depend on
the derivative order, the power, and the desired small constant. -/
theorem tokamak_flat_iterated_decay {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (sm : ContDiffAt ℝ ∞ f x)
    (flat : ∀ j, iteratedFDeriv ℝ j f x = 0) (N j : ℕ) :
    iteratedFDeriv ℝ j f =o[𝓝 x] fun y => ‖y-x‖^N := by
  have regular (i : ℕ) : ContDiffAt ℝ 1 (iteratedFDeriv ℝ i f) x :=
    sm.iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top)
  induction N generalizing j with
  | zero =>
    simp only [pow_zero]
    apply (isLittleO_one_iff ℝ).mpr
    simpa only [flat] using (regular j).continuousAt.tendsto
  | succ N ih =>
    have dn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (iteratedFDeriv ℝ j f) y :=
      ((regular j).eventually (by simp)).mono fun _ h => h.differentiableAt le_rfl
    obtain ⟨r,hr,good⟩ := Metric.mem_nhds_iff.mp dn
    have member := mem_ball_self (x := x) hr
    have filt : 𝓝[ball x r] x = 𝓝 x := nhdsWithin_eq_nhds.mpr (ball_mem_nhds x hr)
    have prior : fderiv ℝ (iteratedFDeriv ℝ j f) =o[𝓝[ball x r] x] fun y => ‖y-x‖^N := by
      rw [filt]
      apply isLittleO_iff.mpr
      intro c hc
      simpa only [norm_fderiv_iteratedFDeriv] using (ih (j+1)).bound hc
    have step := (convex_ball x r).isLittleO_pow_succ member (fun y hy => (good hy).hasFDerivAt.hasFDerivWithinAt) prior
    simpa only [filt,flat,sub_zero] using step

/-- One physical interior ball simultaneously controls derivatives up to any
chosen cutoff order, including orders zero through three, of both true unknowns.
The radius is positive for every prescribed power and positive constant. -/
theorem strongQS_circle_axis_cutoff_decay {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔ a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂)
    {x : V} (hx : x ∈ closure Ω) (crit : grad ψ x = 0) (N k : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ r > 0, ball x r ⊆ Ω ∧ ∀ y ∈ ball x r, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (corrected (K a o) B p) y‖ ≤ ε * ‖y-x‖^N ∧
      ‖iteratedFDeriv ℝ j (scalarVariation (K a o) B p) y‖ ≤ ε * ‖y-x‖^N := by
  let X := K a o
  let U := corrected X B p
  let s := scalarVariation X B p
  obtain ⟨_,_,inside,axis,_⟩ := hq.flux.axis
  have intx := inside ((axis x hx).mp crit)
  have sB := smoothAt_of_near he.smoothB hx
  have sp := smoothAt_of_near he.smoothP hx
  have sX : ContDiffAt ℝ ∞ X x := (crossCLM a).contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  have sW : ContDiffAt ℝ ∞ (variation X B) x := ((sB.fderiv_right (m := ∞) (by simp)).clm_apply sX).sub
    ((sX.fderiv_right (m := ∞) (by simp)).clm_apply sB)
  have sh : ContDiffAt ℝ ∞ (strength B) x := (dotCLM.contDiff.contDiffAt.comp x sB).clm_apply sB
  have sy : ContDiffAt ℝ ∞ (act X p) x := (sp.fderiv_right (m := ∞) (by simp)).clm_apply sX
  have hn : strength B x ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero x hx)
  have sU : ContDiffAt ℝ ∞ U x := sW.add ((sy.div sh hn).smul sB)
  have ss : ContDiffAt ℝ ∞ s x := ((sh.fderiv_right (m := ∞) (by simp)).clm_apply sX).add (contDiffAt_const.mul sy)
  obtain ⟨_,uFlat,sFlat,_⟩ := strongQS_circle_axis_flat_correction ho he hq an rp circle x hx crit
  have one (j : Fin (k+1)) : ∀ᶠ y in 𝓝 x, ‖iteratedFDeriv ℝ j.val U y‖ ≤ ε * ‖y-x‖^N ∧
      ‖iteratedFDeriv ℝ j.val s y‖ ≤ ε * ‖y-x‖^N := by
    have hu := (tokamak_flat_iterated_decay sU uFlat N j.val).bound pos
    have hs := (tokamak_flat_iterated_decay ss sFlat N j.val).bound pos
    simpa only [norm_pow,norm_norm] using hu.and hs
  have interior : ∀ᶠ y in 𝓝 x, y ∈ Ω := ho.isOpen.mem_nhds intx
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp (interior.and (Filter.eventually_all.mpr one))
  refine ⟨r,hr,fun _ hy => (small hy).1,?_⟩
  intro y hy j hj
  exact (small hy).2 ⟨j,Nat.lt_succ_of_le hj⟩

private theorem physical_norm_bounds (v : V) : ‖v‖ ≤ cartLength v ∧ cartLength v ≤ 3*‖v‖ := by
  have nn : 0 ≤ cartLength v := Real.sqrt_nonneg _
  have sq : cartLength v ^ 2 = (v 0)^2+(v 1)^2+(v 2)^2 := by
    unfold cartLength
    rw [Real.sq_sqrt (show 0 ≤ v ⬝ᵥ v from Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))]
    simp [dotProduct,Fin.sum_univ_three,pow_two]
  constructor
  · apply (pi_norm_le_iff_of_nonneg nn).mpr
    intro i
    apply abs_le_of_sq_le_sq _ nn
    calc
      (v i)^2 ≤ ∑ j : Fin 3, (v j)^2 := Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      _ = _ := by rw [Fin.sum_univ_three,sq]
  · have h (i : Fin 3) : (v i)^2 ≤ ‖v‖^2 := sq_le_sq.mpr (by
      simpa only [abs_of_nonneg (norm_nonneg v)] using norm_le_pi_norm v i)
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [h 0,h 1,h 2]

/-- Euclidean form on a true Euclidean ball, uniform over all unit Cartesian
directions and all j ≤ k, in the project's explicit Cartesian realization. -/
theorem strongQS_circle_axis_euclidean_cutoff_decay {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔ a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂)
    {x : V} (hx : x ∈ closure Ω) (crit : grad ψ x = 0) (N k : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ r > 0, ∀ y : V, cartLength (y-x) < r → y ∈ Ω ∧
      ∀ j ≤ k, ∀ v : Fin j → V, (∀ i, cartLength (v i) ≤ 1) →
        cartLength (iteratedFDeriv ℝ j (corrected (K a o) B p) y v) ≤ ε * cartLength (y-x)^N ∧
        |iteratedFDeriv ℝ j (scalarVariation (K a o) B p) y v| ≤ ε * cartLength (y-x)^N := by
  obtain ⟨r,hr,intR,est⟩ := strongQS_circle_axis_cutoff_decay ho he hq an rp circle hx crit N k
    (show 0 < ε / 3 by positivity)
  refine ⟨r,hr,?_⟩
  intro y hy
  have mem : y ∈ ball x r := by rw [mem_ball,dist_eq_norm]; exact (physical_norm_bounds _).1.trans_lt hy
  refine ⟨intR mem,?_⟩
  intro j hj v hv
  obtain ⟨uBound,sBound⟩ := est y mem j hj
  have dirs (i : Fin j) : ‖v i‖ ≤ 1 := (physical_norm_bounds _).1.trans (hv i)
  have direction {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : V [×j]→L[ℝ] F) :
      ‖A v‖ ≤ ‖A‖ := by simpa using A.le_opNorm_mul_prod_of_le dirs
  have power : ‖y-x‖^N ≤ cartLength (y-x)^N := pow_le_pow_left₀ (norm_nonneg _) (physical_norm_bounds _).1 _
  have bu := (direction _).trans uBound
  have bs := (direction _).trans sBound
  constructor
  · apply (physical_norm_bounds _).2.trans
    calc
      _ ≤ 3*(ε/3 * ‖y-x‖^N) := by gcongr
      _ = ε * ‖y-x‖^N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left power pos.le
  · exact bs.trans (mul_le_mul (by linarith : ε/3 ≤ ε) power (pow_nonneg (norm_nonneg _) _) pos.le)

#print axioms tokamak_flat_iterated_decay
#print axioms strongQS_circle_axis_cutoff_decay
#print axioms strongQS_circle_axis_euclidean_cutoff_decay
end QSR.Target
