import QSR.Release2.front_residuals.transport_density
import QSR.Release2.front_coordinates.jet_comparison

/-! The two radial derivatives in the transport forcing on a physical high-weight germ. -/
noncomputable section
namespace QSR.FrontResidual
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.FrontGreen QSR.ProjectedTransport
open QSR.FrontCoordinates QSR.LocalJet QSR.TokamakTaylor QSR.FrontInvariant
open Set Filter Function Metric T1SecondOrderNorms
open scoped Topology ContDiff

private abbrev Param := QSR.TokamakTaylor.Cyl
private def line (t s₀ l s : ℝ) : Param := (t,s-s₀,l)
private def er : Param := (0,1,0)
private theorem line_der (t s₀ l s : ℝ) : HasDerivAt (line t s₀ l) er s :=
  (hasDerivAt_const s t).prodMk (((hasDerivAt_id s).sub_const s₀).prodMk (hasDerivAt_const s l))

theorem radial_squares_of_germ (g : ℝ×ℝ→ℝ) (U : Param→ℝ) {s t s₀ l : ℝ}
    (sm : ContDiffAt ℝ ∞ U (t,s-s₀,l))
    (same : (fun s' => g (s',t)) =ᶠ[𝓝 s] fun s' => U (t,s'-s₀,l)) :
    g (s,t)^2≤‖iteratedFDeriv ℝ 0 U (t,s-s₀,l)‖^2 ∧
    dr g (s,t)^2≤‖iteratedFDeriv ℝ 1 U (t,s-s₀,l)‖^2 ∧
    dr (dr g) (s,t)^2≤‖iteratedFDeriv ℝ 2 U (t,s-s₀,l)‖^2 := by
  let L := line t s₀ l
  have sl : Continuous L := continuous_iff_continuousAt.mpr fun s => (line_der t s₀ l s).continuousAt
  have sd : ∀ᶠ b in 𝓝 s,ContDiffAt ℝ 1 U (L b) :=
    sl.continuousAt.eventually ((sm.of_le (m:=1) (by simp)).eventually (by simp))
  have step : (fun s' => dr g (s',t)) =ᶠ[𝓝 s] fun s' => fderiv ℝ U (L s') er := by
    filter_upwards [sd,same.eventuallyEq_nhds] with b db sb
    exact sb.deriv_eq.trans (((db.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt b (line_der t s₀ l b)).deriv)
  have du := ((sm.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (line_der t s₀ l s)
  have second : dr (dr g) (s,t)=fderiv ℝ (fderiv ℝ U) (L s) er er :=
    step.deriv_eq.trans (((ContinuousLinearMap.apply ℝ ℝ er).hasFDerivAt.comp_hasDerivAt s du).deriv)
  have eu : ‖er‖=1 := by norm_num [er,Prod.norm_def]
  have bd (n : ℕ) : ‖iteratedFDeriv ℝ n U (L s) (fun _ => er)‖≤‖iteratedFDeriv ℝ n U (L s)‖ := by
    simpa only [eu,Finset.prod_const_one,mul_one] using (iteratedFDeriv ℝ n U (L s)).le_opNorm (fun _ => er)
  have one := pow_le_pow_left₀ (norm_nonneg _) (bd 1) 2
  have two := pow_le_pow_left₀ (norm_nonneg _) (bd 2) 2
  refine ⟨by rw [show g (s,t)=U (t,s-s₀,l) from same.self_of_nhds,norm_iteratedFDeriv_zero,Real.norm_eq_abs,sq_abs],?_,?_⟩
  · rw [show dr g (s,t)=fderiv ℝ U (L s) er from step.self_of_nhds]
    simpa only [iteratedFDeriv_one_apply,Real.norm_eq_abs,sq_abs] using one
  · rw [second]
    simpa only [iteratedFDeriv_two_apply,Real.norm_eq_abs,sq_abs] using two

theorem cartesian_mass (g : Fin 3→Smooth) (v e : Smooth) (x : V) :
    (∑ i, ∑ j : Fin 3,coordinateSquare j (g i).value x)+v x^2+e x^2=physicalMass g v e x := by
  simp only [physicalMass,add_val,total_val,Fin.sum_univ_three]
  simp [coordinateSquare,physicalMass,add_val,total_val,QSR.LocalJet.grad,gradSq,gradProd,hessSq,square,mul_val,
    QSR.TokamakHessianEnergy.second,QSR.TokamakScalarCommutator.cartesianPartial,D,dotProduct,Fin.sum_univ_three]
  ring

variable {Ω : Set V} {B u : QSR.Target.Field} {p ψ : QSR.Target.Scalar} {y : V} {J : Set ℝ} {r : ℝ}
  {H : ℝ→ℝ} {F : Param→V}

/-- Comparison for any physical tests whose radial germs agree with the original fields at the point. -/
theorem compact_radial_jet_comparison (ch : ActualChart Ω B u p ψ y J r H F)
    (dom : QSR.Target.Domain Ω) (eq : QSR.Target.Equilibrium Ω B p) (qs : QSR.Target.StrongQS Ω B p ψ u)
    {b : ℝ} (br : b<r) :
    ∃ C≥1,∀ {s s₀ l t : ℝ}, t∈Icc (0:ℝ) 1 → (s-s₀,l)∈closedBall (0:ℝ×ℝ) b →
      ∀ (g : Fin 3→Smooth) (U : Fin 3→Loop 1),
      (∀ i,(fun s' => U i (s',t)) =ᶠ[𝓝 s] fun s' => g i (periodicPosition F H (t,s'-s₀,l))) →
      jetSquares U (s,t)≤C*(∑ i,∑ j : Fin 3,coordinateSquare j (g i).value (periodicPosition F H (t,s-s₀,l))) := by
  obtain ⟨C,cp,all⟩ := ch.compare_jets dom eq qs br
  refine ⟨3*C,by linarith,?_⟩
  intro s s₀ l t ht hw g U same
  have sm := (ch.periodic_fields dom eq qs (q:=(t,s-s₀,l)) (closedBall_subset_ball br hw)).2.1
  rw [jetSquares,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have cm := (all (g i) (t,s-s₀,l) ⟨ht,hw⟩).1
  have ⟨j₀,j₁,j₂⟩ := radial_squares_of_germ (U i).val ((g i).value ∘ periodicPosition F H)
    ((g i).regular.contDiffAt.comp _ sm) (same i)
  linarith only [j₀.trans (cm 0),j₁.trans (cm 1),j₂.trans (cm 2)]

#print axioms radial_squares_of_germ
#print axioms cartesian_mass
#print axioms compact_radial_jet_comparison
end QSR.FrontResidual
