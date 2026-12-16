import QSR.TokamakMagneticLabels

/-! In observation labels, the physical generator has just one nonzero angular
component on a uniform neighborhood of a full compact axis arc. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.VacuumRank QSR.GermFlux QSR.TokamakTaylor
open Set Metric Matrix Filter Function
open scoped Topology ContDiff

private theorem angular_labels {Ω : Set V} {B : Field} {p : Scalar}
    (he : Equilibrium Ω B p) {U : Set Cyl} (op : IsOpen U) {P : Cyl → V}
    (ps : ContDiffOn ℝ ∞ P U) (dom : MapsTo P U Ω) {H : ℝ}
    (labels : ∀ q ∈ U, (strength B (P q) - H, alongB B (P q)) = q.2)
    {q : Cyl} (hq : q ∈ U) :
    delta B (P q) • fderiv ℝ P q et =
      (fderiv ℝ P q et ⬝ᵥ B (P q)) • numerator B (P q) := by
  have eg : (fun y => (strength B (P y) - H, alongB B (P y))) =ᶠ[𝓝 q] Prod.snd :=
    Filter.mem_of_superset (op.mem_nhds hq) fun y hy => labels y hy
  have data := data_smooth (B := B) (smoothAt_of_near he.smoothB (subset_closure (dom hq)))
  have dP := ((ps.contDiffAt (op.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have df := (((data.1.differentiableAt (by simp)).hasFDerivAt.comp q dP).sub_const H).prodMk
    ((data.2.1.differentiableAt (by simp)).hasFDerivAt.comp q dP)
  have e := DFunLike.congr_fun (eg.fderiv_eq (𝕜 := ℝ)) et
  change fderiv ℝ (fun y => ((strength B ∘ P) y - H,(alongB B ∘ P) y)) q et = _ at e
  rw [df.fderiv, fderiv_snd] at e
  apply common_normal
  · exact (eval_grad _ _ _).trans (congrArg Prod.fst e)
  · exact (eval_grad _ _ _).trans (congrArg Prod.snd e)

/-- Along the actual axis the two magnetic labels produce a characteristic
parametrization with a smooth nowhere-zero scalar speed. The speed converts
angular displacement into the original generator's flow time. -/
theorem strongQS_axis_generator_in_magnetic_labels {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {K : Set ℝ} (hc : IsCompact K) :
    ∃ (γ : ℝ → V) (H : ℝ) (I : Set ℝ) (ρ : ℝ) (P : Cyl → V) (v : Cyl → ℝ),
      AxisParam γ ∧ range γ = {x ∈ closure Ω | grad ψ x = 0} ∧ 0 < H ∧
      IsOpen I ∧ K ⊆ I ∧ 0 < ρ ∧ ContDiffOn ℝ ∞ P (I ×ˢ ball 0 ρ) ∧
      MapsTo P (I ×ˢ ball 0 ρ) Ω ∧ (∀ t ∈ I, P (t,0) = γ t) ∧
      (∀ q ∈ I ×ˢ ball 0 ρ, (strength B (P q) - H, alongB B (P q)) = q.2) ∧
      (∀ s ∈ I, ∀ t ∈ I, γ s = γ t →
        (fun w : ℝ × ℝ => P (s,w)) =ᶠ[𝓝 0] fun w => P (t,w)) ∧
      ContDiffOn ℝ ∞ v (I ×ˢ ball 0 ρ) ∧ ∀ q ∈ I ×ˢ ball 0 ρ,
        v q ≠ 0 ∧ u (P q) = v q • fderiv ℝ P q et := by
  obtain ⟨γ,H,I,r,P,hγ,axis,hH,hi,ki,hr,ps,dom,fixed,labels,seam⟩ :=
    strongQS_axis_magnetic_label_tube ho he hq hc
  let U : Set Cyl := I ×ˢ ball 0 r
  have op : IsOpen U := hi.prod isOpen_ball
  let T := fun q : Cyl => fderiv ℝ P q et
  let α := fun q : Cyl => T q ⬝ᵥ B (P q)
  let β := fun q : Cyl => B (P q) ⬝ᵥ u (P q)
  let δ := fun q : Cyl => delta B (P q)
  let v := fun q : Cyl => β q / α q
  let W := {q ∈ U | α q ≠ 0 ∧ β q ≠ 0 ∧ δ q ≠ 0}
  have regular (q : Cyl) (hqU : q ∈ U) :
      ContDiffAt ℝ ∞ α q ∧ ContDiffAt ℝ ∞ β q ∧ ContDiffAt ℝ ∞ δ q := by
    have pp := ps.contDiffAt (op.mem_nhds hqU)
    have b := smoothAt_of_near he.smoothB (subset_closure (dom hqU))
    have ub := smoothAt_of_near hq.smoothU (subset_closure (dom hqU))
    have st : ContDiffAt ℝ ∞ T q := (pp.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact ⟨(dotCLM.contDiff.contDiffAt.comp q st).clm_apply (b.comp q pp),
      (dotCLM.contDiff.contDiffAt.comp q (b.comp q pp)).clm_apply (ub.comp q pp),
      (data_smooth b).2.2.2.2.comp q pp⟩
  have wo : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro q ⟨hqU,an,bn,dn⟩
    obtain ⟨ra,rb,rd⟩ := regular q hqU
    exact inter_mem (op.mem_nhds hqU) (inter_mem (ra.continuousAt.eventually_ne an)
      (inter_mem (rb.continuousAt.eventually_ne bn) (rd.continuousAt.eventually_ne dn)))
  have onAxis : K ×ˢ ({0} : Set (ℝ × ℝ)) ⊆ W := by
    rintro ⟨s,w⟩ ⟨sk,rfl⟩
    have si := ki sk
    have mem : (s,(0 : ℝ × ℝ)) ∈ U := ⟨si,mem_ball_self hr⟩
    have inc : γ s ∈ {x ∈ closure Ω | grad ψ x = 0} := axis ▸ mem_range_self s
    have dn : δ (s,0) ≠ 0 := by
      dsimp [δ]
      rw [fixed s si]
      exact strongQS_axis_rank ho he hq inc.1 inc.2
    obtain ⟨c,_,cn,_,geom⟩ := strongQS_axis_geometry ho he hq
    have bn : β (s,0) ≠ 0 := by
      dsimp [β]
      rw [fixed s si,(geom _ inc.1 inc.2).1,dotProduct_smul,smul_eq_mul]
      exact mul_ne_zero cn (dotProduct_self_eq_zero.not.mpr (he.nonzero _ inc.1))
    have dt := ((ps.contDiffAt (op.mem_nhds mem)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => (t,(0 : ℝ × ℝ))) s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ × ℝ)))
    have agree : (fun t : ℝ => P (t,0)) =ᶠ[𝓝 s] γ := Filter.mem_of_superset (hi.mem_nhds si) fun t ht => fixed t ht
    have tang : T (s,0) = deriv γ s := dt.deriv.symm.trans agree.deriv_eq
    have an : α (s,0) ≠ 0 := by
      intro z
      have force := angular_labels he op ps dom labels mem
      change δ (s,0) • T (s,0) = α (s,0) • _ at force
      rw [z,zero_smul] at force
      exact smul_ne_zero dn (tang ▸ hγ.2.1 s) force
    exact ⟨mem,an,bn,dn⟩
  obtain ⟨J,D,hJ,hD,kj,zd,inside⟩ := generalized_tube_lemma hc isCompact_singleton wo onAxis
  obtain ⟨ρ,hρ,bd⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds (zd (mem_singleton _)))
  have cover : J ×ˢ ball 0 ρ ⊆ W := (Set.prod_mono_right bd).trans inside
  have sub : J ×ˢ ball 0 ρ ⊆ U := fun _ h => (cover h).1
  have ji : J ⊆ I := fun s hs => (sub (a := (s,(0 : ℝ × ℝ))) ⟨hs,mem_ball_self hρ⟩).1
  refine ⟨γ,H,J,ρ,P,v,hγ,axis,hH,hJ,kj,hρ,ps.mono sub,fun _ h => dom (sub h),
    fun s hs => fixed s (ji hs),fun q h => labels q (sub h),
    fun s hs t ht => seam s (ji hs) t (ji ht),?_,?_⟩
  · intro q h
    obtain ⟨ra,rb,_⟩ := regular q (sub h)
    exact (rb.div ra (cover h).2.1).contDiffWithinAt
  · intro q h
    obtain ⟨mem,an,bn,dn⟩ := cover h
    refine ⟨div_ne_zero bn an,?_⟩
    have a := angular_labels he op ps dom labels mem
    change δ q • T q = α q • numerator B (P q) at a
    have b := generator_numerator ho he hq (dom mem)
    change δ q • u (P q) = β q • numerator B (P q) at b
    apply (smul_right_injective _ dn)
    calc
      δ q • u (P q) = β q • numerator B (P q) := b
      _ = v q • (α q • numerator B (P q)) := by rw [smul_smul,div_mul_cancel₀ _ an]
      _ = v q • (δ q • T q) := by rw [a]
      _ = _ := smul_comm _ _ _

#print axioms strongQS_axis_generator_in_magnetic_labels
end QSR.Target
