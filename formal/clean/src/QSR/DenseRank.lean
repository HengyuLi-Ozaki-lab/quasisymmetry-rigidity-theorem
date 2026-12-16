import QSR.CanonicalOutput
import QSR.Rescale
import Mathlib.Analysis.Analytic.Uniqueness

/-! Global uniqueness in a dense-rank field, including analytic equilibria. -/
noncomputable section
namespace QSR.Target

open QSR.LocalJet QSR.VacuumRank QSR.FluxTransport QSR.Rescale Matrix Filter Set
open scoped Topology ContDiff

private theorem generator_nonzero_inside {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ Ω) : u x ≠ 0 := by
  intro zero
  have crit : grad ψ x = 0 := by simpa [zero] using (hQ.crossEq x hx).symm
  obtain ⟨c,_,hc,_,geometry⟩ := strongQS_axis_geometry hΩ hE hQ
  exact smul_ne_zero hc (hE.nonzero x (subset_closure hx))
    ((geometry x (subset_closure hx) crit).1.symm.trans zero)

/-- A commuting Killing field preserves the two magnetic observations and satisfies
the covector identity on any open subset where commutation holds. -/
theorem killing_observations_on_open {Ω U : Set V} {B K : Field} {p : Scalar}
    (op : IsOpen U) (inside : U ⊆ Ω) (hE : Equilibrium Ω B p) (hs : SmoothNear (closure Ω) K)
    (hk : Killing Ω K) (comm : ∀ x ∈ U, fderiv ℝ B x (K x) = fderiv ℝ K x (B x))
    {x : V} (hx : x ∈ U) :
    fderiv ℝ (strength B) x (K x) = 0 ∧ fderiv ℝ (alongB B) x (K x) = 0 ∧
    QSR.Rescale.residual B K x = 0 := by
  have hb (y : V) (hy : y ∈ U) := smoothAt_of_near hE.smoothB (subset_closure (inside hy))
  have hK (y : V) (hy : y ∈ U) := smoothAt_of_near hs (subset_closure (inside hy))
  have quantities (y : V) (hy : y ∈ U) :
      fderiv ℝ (strength B) y (K y) = 0 ∧ QSR.Rescale.residual B K y = 0 := by
    have bracketZero : bracket (B y) (K y) (fieldJet B y) (fieldJet K y) = 0 := by
      simp [bracket,eval_fieldJet,comm _ hy]
    have cov := q3_identity (B y) (K y) (fieldJet B y) (fieldJet K y)
    rw [hk y (subset_closure (inside hy)), bracketZero] at cov
    simp only [Matrix.zero_mulVec,smul_zero,add_zero] at cov
    have h := norm_transport_identity (B y) (K y) (fieldJet B y) (fieldJet K y)
    rw [bracketZero,cov] at h
    refine ⟨?_,?_⟩
    · change fderiv ℝ (fun z => B z ⬝ᵥ B z) y (K y) = 0
      rw [eval_strength ((hb y hy).differentiableAt (by simp))]
      simpa only [dotProduct_zero,add_zero] using h
    · have eqn : (fun z => K z ⬝ᵥ B z) = fun z => B z ⬝ᵥ K z := funext fun z => dotProduct_comm _ _
      simpa only [QSR.Rescale.residual,eqn,q3,← grad_dot ((hb y hy).differentiableAt (by simp))
        ((hK y hy).differentiableAt (by simp))] using cov
  have near : (fun y => fderiv ℝ (strength B) y (K y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [op.mem_nhds hx] with y hy using (quantities y hy).1
  have h := commutator_scalar ((hb x hx).differentiableAt (by simp))
    ((hK x hx).differentiableAt (by simp)) ((data_smooth (hb x hx)).1.of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) near
  exact ⟨(quantities x hx).1, by simpa [comm _ hx] using h.symm, (quantities x hx).2⟩

/-- If the physical rank is nonzero densely, every smooth nonzero commuting
Euclidean Killing field is one constant multiple of the original generator.
The given input flux and generator themselves realize the rigidity conclusion. -/
theorem dense_rank_commuting_killing {Ω : Set V} {B u K : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    (rich : Ω ⊆ closure {x ∈ Ω | delta B x ≠ 0})
    (hs : SmoothNear (closure Ω) K) (hk : Killing Ω K)
    (nonzero : ∃ z ∈ Ω, K z ≠ 0)
    (comm : ∀ y ∈ Ω, fderiv ℝ B y (K y) = fderiv ℝ K y (B y)) :
    (∃ c : ℝ, c ≠ 0 ∧ ∀ y ∈ closure Ω, K y = c • u y) ∧ Killing Ω u := by
  obtain ⟨z,hz,kn⟩ := nonzero
  let f : V → ℝ := fun y => (K y ⬝ᵥ u y)/(u y ⬝ᵥ u y)
  have us (x : V) (hx : x ∈ Ω) := smoothAt_of_near hQ.smoothU (subset_closure hx)
  have Bs (x : V) (hx : x ∈ Ω) := smoothAt_of_near hE.smoothB (subset_closure hx)
  have Ks (x : V) (hx : x ∈ Ω) := smoothAt_of_near hs (subset_closure hx)
  have un (x : V) (hx : x ∈ Ω) := generator_nonzero_inside hΩ hE hQ hx
  have sf (x : V) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ f x :=
    (((dotCLM.contDiff.contDiffAt.comp x (Ks x hx)).clm_apply (us x hx)).div
      ((dotCLM.contDiff.contDiffAt.comp x (us x hx)).clm_apply (us x hx))
      (dotProduct_self_eq_zero.not.mpr (un x hx)))
  have obs := fun x (hx : x ∈ Ω) => killing_observations_on_open hΩ.isOpen (Subset.rfl) hE hs hk comm hx
  have good (x : V) (hx : x ∈ Ω) (hr : delta B x ≠ 0) :
      u x ⬝ᵥ B x ≠ 0 ∧ K x = f x • u x := by
    have norm (v : V) (p1 : fderiv ℝ (strength B) x v = 0)
        (p2 : fderiv ℝ (alongB B) x v = 0) :
        delta B x • v = (v ⬝ᵥ B x) • numerator B x :=
      common_normal ((eval_grad _ _ _).trans p1) ((eval_grad _ _ _).trans p2)
    obtain ⟨h1,h2,_⟩ := generator_invariants hΩ hE hQ hx
    obtain ⟨k1,k2,_⟩ := obs x hx
    have eqU := norm (u x) h1 h2
    have eqK := norm (K x) k1 k2
    have cup : u x ⬝ᵥ B x ≠ 0 := by
      intro bad
      exact smul_ne_zero hr (un x hx) (by simpa [bad] using eqU)
    refine ⟨cup,?_⟩
    let a := (K x ⬝ᵥ B x) / (u x ⬝ᵥ B x)
    have par : K x = a • u x := by
      have clear : delta B x • K x = delta B x • (a • u x) := by
        rw [smul_comm _ a,eqU,eqK,smul_smul]
        simp [a,cup]
      exact (smul_right_injective _ hr) clear
    change K x = ((K x ⬝ᵥ u x)/(u x ⬝ᵥ u x)) • u x
    simp [par,smul_dotProduct,smul_eq_mul,dotProduct_self_eq_zero.not.mpr (un x hx)]
  have par (x : V) (hx : x ∈ Ω) : K x = f x • u x :=
    tendsto_nhds_unique_of_frequently_eq (Ks x hx).continuousAt
      ((sf x hx).continuousAt.smul (us x hx).continuousAt)
      ((mem_closure_iff_frequently.mp (rich hx)).mono fun y hy => (good y hy.1 hy.2).2)
  have scaled (x : V) (hx : x ∈ Ω) : QSR.Rescale.residual B (fun y => f y • u y) x = 0 := by
    have near : (fun y => (f y • u y) ⬝ᵥ B y) =ᶠ[𝓝 x] fun y => K y ⬝ᵥ B y := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      rw [par y hy]
    have gradEq : grad (fun y => (f y • u y) ⬝ᵥ B y) x = grad (fun y => K y ⬝ᵥ B y) x :=
      funext fun i => congrArg (fun A : V →L[ℝ] ℝ => A (basisVec i)) near.fderiv_eq
    change curl (fieldJet B x) ×₃ (f x • u x) + _ = 0
    rw [gradEq,← par x hx]
    exact (obs x hx).2.2
  have ratio := factor_constant_of_dense Ω B u f hΩ.isOpen hΩ.isConnected.isPreconnected
    (fun x hx => ((sf x hx).of_le (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))).contDiffWithinAt)
    (fun x hx => (((dotCLM.contDiff.contDiffAt.comp x (us x hx)).clm_apply (Bs x hx)).differentiableAt
      (by simp)).differentiableWithinAt)
    (fun _ hx => closure_mono (s := {x ∈ Ω | delta B x ≠ 0}) (t := {x ∈ Ω | u x ⬝ᵥ B x ≠ 0})
      (fun y hy => ⟨hy.1,(good y hy.1 hy.2).1⟩) (rich hx))
    hQ.covectorEq scaled
  let c := f z
  have cn : c ≠ 0 := by intro zero; change f z = 0 at zero; exact kn (by simpa [zero] using par z hz)
  have pc (x : V) (hx : x ∈ Ω) : K x = c • u x := by rw [par x hx,ratio x hx z hz]
  have clos (x : V) (hx : x ∈ closure Ω) : K x = c • u x :=
    tendsto_nhds_unique_of_frequently_eq (smoothAt_of_near hs hx).continuousAt
      ((smoothAt_of_near hQ.smoothU hx).continuousAt.const_smul c)
      ((mem_closure_iff_frequently.mp hx).mono fun y hy => pc y hy)
  refine ⟨⟨c,cn,clos⟩,?_⟩
  intro x hx
  have inside (y : V) (hy : y ∈ Ω) : strain (fieldJet u y) = 0 := by
    have he : K =ᶠ[𝓝 y] fun x => c • u x := by
      filter_upwards [hΩ.isOpen.mem_nhds hy] with x hx using pc x hx
    have derivEq := he.fderiv_eq.trans (fderiv_const_smul ((us y hy).differentiableAt (by simp)) c)
    have str : strain (fieldJet K y) = c • strain (fieldJet u y) := by
      ext i j
      simp [strain,fieldJet,derivEq]
      ring
    exact (smul_eq_zero.mp (str.symm.trans (hk y (subset_closure hy)))).resolve_left cn
  ext i j
  have hsm := smoothAt_of_near hQ.smoothU hx
  have d (l m : Fin 3) : ContinuousAt (fun y => fieldJet u y l m) x := by
    have C := (((hsm.fderiv_right (m := ∞) (by simp)).clm_apply (g := fun _ => basisVec l)
      contDiffAt_const).continuousAt)
    exact (continuous_apply m).continuousAt.comp C
  apply tendsto_nhds_unique_of_frequently_eq (((d i j).add (d j i)).div_const 2) continuousAt_const
  exact (mem_closure_iff_frequently.mp hx).mono fun y hy => congrFun (congrFun (inside y hy) i) j

/-- Analyticity of the physical field eliminates any open region of rank loss,
since a complete input supplies at least one axis point of full rank. -/
theorem analytic_rank_dense {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    (analytic : AnalyticOnNhd ℝ B Ω) : Ω ⊆ closure {x ∈ Ω | delta B x ≠ 0} := by
  have analyticDelta : AnalyticOnNhd ℝ (delta B) Ω := by
    intro x hx
    have hb : ContDiffAt ℝ ω B x := (analytic x hx).contDiffAt
    have hh : ContDiffAt ℝ ω (strength B) x := (dotCLM.contDiff.contDiffAt.comp x hb).clm_apply hb
    have hg : ContDiffAt ℝ ω (alongB B) x := (hh.fderiv_right (m := ω) (by simp)).clm_apply hb
    have gradA (f : Scalar) (hs : ContDiffAt ℝ ω f x) : ContDiffAt ℝ ω (grad f) x :=
      coordGradient.contDiff.contDiffAt.comp x (hs.fderiv_right (m := ω) (by simp))
    have hn : ContDiffAt ℝ ω (numerator B) x :=
      (crossCLM.contDiff.contDiffAt.comp x (gradA _ hh)).clm_apply (gradA _ hg)
    exact ((dotCLM.contDiff.contDiffAt.comp x hb).clm_apply hn).analyticAt
  intro z hz
  by_contra none
  have avoid := not_frequently.mp (fun hf => none (mem_closure_iff_frequently.mpr hf))
  have van : delta B =ᶠ[𝓝 z] 0 := by
    filter_upwards [avoid,hΩ.isOpen.mem_nhds hz] with y hy hym
    exact not_ne_iff.mp fun h => hy ⟨hym,h⟩
  have zero := analyticDelta.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hΩ.isConnected.isPreconnected hz van
  obtain ⟨γ,_,hin,crit,_⟩ := hQ.flux.axis
  have hm := hin (mem_range_self 0)
  exact strongQS_axis_rank hΩ hE hQ (subset_closure hm)
    ((crit _ (subset_closure hm)).mpr (mem_range_self 0)) (zero hm)

/-- For an analytic physical magnetic field, a local Euclidean rotational
symmetry on any interior open neighborhood forces the original smooth QS
generator to be Killing on the full physical closure. -/
theorem analytic_local_rotation_gives_killing {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    (analytic : AnalyticOnNhd ℝ B Ω) {a o : V} (ha : a ≠ 0)
    {z : V} (hz : z ∈ Ω) (localComm : ∀ᶠ y in 𝓝 z,
      fderiv ℝ B y (QSR.Rotation.K a o y) = a ×₃ B y) : Killing Ω u := by
  let K := QSR.Rotation.K a o
  have sK : ContDiff ℝ ω K := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have dK (y : V) : fderiv ℝ K y = crossCLM a :=
    ((crossCLM a).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const o)).fderiv
  have first : AnalyticOnNhd ℝ (fun y => fderiv ℝ B y (K y)) Ω := by
    intro y hy
    have b : ContDiffAt ℝ ω B y := (analytic y hy).contDiffAt
    exact ((b.fderiv_right (m := ω) (by simp)).clm_apply sK.contDiffAt).analyticAt
  have second : AnalyticOnNhd ℝ (fun y => a ×₃ B y) Ω := by
    intro y hy
    exact ((crossCLM a).analyticAt _).comp (analytic y hy)
  have eqn := first.eqOn_of_preconnected_of_eventuallyEq second
    hΩ.isConnected.isPreconnected hz localComm
  have comm (y : V) (hy : y ∈ Ω) : fderiv ℝ B y (K y) = fderiv ℝ K y (B y) := by
    rw [dK]
    exact eqn hy
  have kill : Killing Ω K := by
    intro y _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [strain,fieldJet,dK,crossCLM,cross_apply,basisVec]
  obtain ⟨γ,hγ,hin,_,_⟩ := hQ.flux.axis
  obtain ⟨s,hn⟩ := QSR.Rotation.exists_nonfixed_on_axis (o := o) hγ ha
  exact (dense_rank_commuting_killing hΩ hE hQ (analytic_rank_dense hΩ hE hQ analytic)
    ⟨univ,isOpen_univ,subset_univ _,(sK.of_le le_top).contDiffOn⟩ kill
    ⟨γ s,hin (mem_range_self s),hn⟩ comm).2

/-- For a real-analytic B, existence of an arbitrary output is equivalent
to the existence of a single nontrivial local rotational symmetry anywhere
in the interior. No analyticity is required of the pressure or flux witness. -/
theorem analytic_output_iff_local_rotation {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    (analytic : AnalyticOnNhd ℝ B Ω) :
    (∃ χ v, StrongQS Ω B p χ v ∧ Killing Ω v) ↔
      ∃ (a o z : V), a ≠ 0 ∧ z ∈ Ω ∧ ∀ᶠ y in 𝓝 z,
        fderiv ℝ B y (QSR.Rotation.K a o y) = a ×₃ B y := by
  constructor
  · rintro ⟨χ,v,output,hKill⟩
    obtain ⟨a,o,ha,geometry⟩ := killing_strongQS_rotation hΩ hE output hKill
    obtain ⟨z,hz⟩ := hΩ.isConnected.nonempty
    refine ⟨a,o,z,ha,hz,?_⟩
    filter_upwards [hΩ.isOpen.mem_nhds hz] with y hy
    have near : v =ᶠ[𝓝 y] QSR.Rotation.K a o := by
      filter_upwards [hΩ.isOpen.mem_nhds hy] with t ht using geometry t (subset_closure ht)
    have dK : fderiv ℝ v y = crossCLM a := near.fderiv_eq.trans
      ((crossCLM a).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const o)).fderiv
    rw [← geometry y (subset_closure hy)]
    simpa [dK] using sub_eq_zero.mp (interior_identities hΩ hE output hy).2.1
  · rintro ⟨a,o,z,ha,hz,loc⟩
    exact ⟨ψ,u,hQ,analytic_local_rotation_gives_killing hΩ hE hQ analytic ha hz loc⟩

#print axioms analytic_output_iff_local_rotation
#print axioms analytic_local_rotation_gives_killing
#print axioms analytic_rank_dense
#print axioms dense_rank_commuting_killing
end QSR.Target
