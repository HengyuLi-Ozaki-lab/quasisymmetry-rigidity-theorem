import QSR.TokamakTubeCoordinates
import QSR.AxisGram
import Mathlib.Analysis.Normed.Operator.Banach

/-! Realizing a single two-dimensional set of magnetic observation labels all
the way around the compact physical axis. This precedes parametrization by time. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.VacuumRank QSR.AxisGram QSR.TokamakTaylor
open Matrix Set Function Metric Filter
open scoped Topology ContDiff

/-- An affine slice spanned by the two physical gradients at a given axis mark. -/
def magneticSlice (B : Field) (γ : ℝ → V) (q : Cyl) : V :=
  γ q.1 + (q.2.1 • grad (strength B) (γ q.1) + q.2.2 • grad (alongB B) (γ q.1))

private theorem slice_rank {B : Field} {γ : ℝ → V} {t H : ℝ}
    (d : (axisGram B (γ t)).det ≠ 0)
    (dh : DifferentiableAt ℝ (strength B) (γ t)) (dg : DifferentiableAt ℝ (alongB B) (γ t))
    (F : Cyl → Cyl) (formula : ∀ q, F q = (q.1,
      strength B (magneticSlice B γ q) - H, alongB B (magneticSlice B γ q)))
    (hf : DifferentiableAt ℝ F (t,0)) : IsUnit (fderiv ℝ F (t,0)) := by
  let x := γ t
  let A := grad (strength B) x
  let D := grad (alongB B) x
  let L := fderiv ℝ F (t,0)
  have first (w : Cyl) : (L w).1 = w.1 := by
    have eqn : (Prod.fst : Cyl → ℝ) ∘ F = Prod.fst := by
      funext q
      simp [comp_def, formula]
    have eqd := congrArg (fun f : Cyl → ℝ => fderiv ℝ f (t,0) w) eqn
    dsimp only at eqd
    rw [fderiv_comp _ differentiableAt_fst hf, fderiv_fst, fderiv_fst] at eqd
    exact eqd
  have side (w : ℝ × ℝ) : L (0,w) =
      (0, fderiv ℝ (strength B) x (w.1 • A + w.2 • D),
          fderiv ℝ (alongB B) x (w.1 • A + w.2 • D)) := by
    let v := w.1 • A + w.2 • D
    have arg : HasDerivAt (fun s : ℝ => (t,s • w)) (0,w) 0 :=
      (hasDerivAt_const 0 t).prodMk (by simpa using (hasDerivAt_id (0:ℝ)).smul_const w)
    have df : HasDerivAt (fun s : ℝ => F (t,s • w)) (L (0,w)) 0 := by
      have atZero : DifferentiableAt ℝ F (t,(0:ℝ) • w) := by simpa using hf
      simpa [L] using atZero.hasFDerivAt.comp_hasDerivAt 0 arg
    have dv : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add x
    have ds (s : ℝ) : magneticSlice B γ (t,s • w) = x + s • v := by
      simp [magneticSlice,v,A,D,x,smul_add,smul_smul]
    have dg' : DifferentiableAt ℝ (alongB B) (x + (0:ℝ) • v) := by simpa [x] using dg
    have dh' : DifferentiableAt ℝ (strength B) (x + (0:ℝ) • v) := by simpa [x] using dh
    have same := (hasDerivAt_const 0 t).prodMk
      (((dh'.hasFDerivAt.comp_hasDerivAt 0 dv).sub_const H).prodMk (dg'.hasFDerivAt.comp_hasDerivAt 0 dv))
    apply df.unique
    simpa [formula,ds,v] using same
  have inj : Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro w zero
    have hw : w.1 = 0 := (first w).symm.trans (by rw [zero]; rfl)
    have eqn : L (0,w.2) = 0 := by simpa only [← hw] using zero
    rw [side] at eqn
    have h1 := congrArg (fun q : Cyl => q.2.1) eqn
    have h2 := congrArg (fun q : Cyl => q.2.2) eqn
    change fderiv ℝ (strength B) x (w.2.1 • A + w.2.2 • D) = 0 at h1
    change fderiv ℝ (alongB B) x (w.2.1 • A + w.2.2 • D) = 0 at h2
    rw [← eval_grad] at h1 h2
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 h2
    have cols : axisGram B x *ᵥ ![w.2.1,w.2.2] = 0 := by
      funext i
      fin_cases i
      · simpa [axisGram,Matrix.mulVec, dotProduct, Fin.sum_univ_two, A,D, mul_comm, mul_left_comm] using h1
      · simpa [axisGram,Matrix.mulVec, dotProduct, Fin.sum_univ_two, A,D, mul_comm, mul_left_comm] using h2
    have kill := Matrix.eq_zero_of_mulVec_eq_zero d cols
    exact Prod.ext hw (Prod.ext (congrFun kill 0) (congrFun kill 1))
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨inj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj⟩

/-- The same small disk of centered values (|B|²-H, B·∇|B|²) is attained
smoothly at every angle of a compact interval, in the actual physical domain.
This requires no user-provided chart, transverse differential, or flow. -/
theorem strongQS_axis_magnetic_label_tube {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {K : Set ℝ} (hc : IsCompact K) :
    ∃ (γ : ℝ → V) (H : ℝ) (I : Set ℝ) (ρ : ℝ) (P : Cyl → V),
      AxisParam γ ∧ range γ = {x ∈ closure Ω | grad ψ x = 0} ∧ 0 < H ∧
      IsOpen I ∧ K ⊆ I ∧ 0 < ρ ∧ ContDiffOn ℝ ∞ P (I ×ˢ ball 0 ρ) ∧
      MapsTo P (I ×ˢ ball 0 ρ) Ω ∧ (∀ t ∈ I, P (t,0) = γ t) ∧
      (∀ q ∈ I ×ˢ ball 0 ρ, (strength B (P q) - H, alongB B (P q)) = q.2) ∧
      ∀ s ∈ I, ∀ t ∈ I, γ s = γ t →
        (fun w : ℝ × ℝ => P (s,w)) =ᶠ[𝓝 0] fun w => P (t,w) := by
  obtain ⟨γ,hγ,inside,crit,_⟩ := hq.flux.axis
  obtain ⟨c,H,cn,pos,geo⟩ := strongQS_axis_geometry ho he hq
  obtain ⟨d,dp,gram⟩ := axis_gram_det_pos_constant ho he hq
  have mem (s : ℝ) := inside (mem_range_self s)
  have cz (s : ℝ) := (crit _ (subset_closure (mem s))).mpr (mem_range_self s)
  let N := magneticSlice B γ
  have n0 (s : ℝ) : N (s,0) = γ s := by simp [N,magneticSlice]
  have smoothN : ContDiff ℝ ∞ N := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    have base := hγ.1.contDiffAt.comp q contDiffAt_fst
    have data := data_smooth (smoothAt_of_near he.smoothB (subset_closure (mem q.1)))
    have gradients {f : Scalar} (h : ContDiffAt ℝ ∞ f (γ q.1)) : ContDiffAt ℝ ∞ (grad f) (γ q.1) :=
      coordGradient.contDiff.contDiffAt.comp _ (h.fderiv_right (m := ∞) (by simp))
    have a : ContDiffAt ℝ ∞ (fun y : Cyl => grad (strength B) (γ y.1)) q :=
      (gradients (f := strength B) data.1).comp (g := grad (strength B)) q base
    have b : ContDiffAt ℝ ∞ (fun y : Cyl => grad (alongB B) (γ y.1)) q :=
      (gradients (f := alongB B) data.2.1).comp (g := grad (alongB B)) q base
    exact base.add (((contDiffAt_fst.comp q contDiffAt_snd).smul a).add
      ((contDiffAt_snd.comp q contDiffAt_snd).smul b))
  let U := N ⁻¹' Ω
  have op : IsOpen U := ho.isOpen.preimage smoothN.continuous
  let labels : Cyl → ℝ × ℝ := fun q => (strength B (N q) - H, alongB B (N q))
  have axisMem (s : ℝ) : (s,0) ∈ U := by
    change N (s,0) ∈ Ω
    rw [n0]
    exact mem s
  have smoothL : ContDiffOn ℝ ∞ labels U := by
    intro q hq
    have data := data_smooth (smoothAt_of_near he.smoothB (subset_closure hq))
    exact (((data.1.comp q smoothN.contDiffAt).sub contDiffAt_const).prodMk
      (data.2.1.comp q smoothN.contDiffAt)).contDiffWithinAt
  have fixL (s : ℝ) : labels (s,0) = 0 := by
    obtain ⟨-,strengthEq,acc,-⟩ := geo _ (subset_closure (mem s)) (cz s)
    apply Prod.ext
    · simp [labels,n0,strength,strengthEq]
    · have along := (QSR.GermFlux.axis_observations ho he hq (mem s) (cz s)).1
      simpa [labels,n0,alongB] using along
  have rank (s : ℝ) (_ : s ∈ K) := slice_rank (B := B) (γ := γ) (t := s) (H := H)
    ((gram _ (subset_closure (mem s)) (cz s)) ▸ dp.ne')
    ((data_smooth (smoothAt_of_near he.smoothB (subset_closure (mem s)))).1.differentiableAt (by simp))
    (by exact ((data_smooth (smoothAt_of_near he.smoothB (subset_closure (mem s)))).2.1.differentiableAt (by simp)))
    (fun q => (q.1,labels q)) (fun _ => rfl)
    ((contDiffAt_fst.prodMk (smoothL.contDiffAt (op.mem_nhds (axisMem s)))).differentiableAt (by simp))
  obtain ⟨O,I,ρ,G,openO,ou,ao,hi,ki,rp,smoothG,go,right,left⟩ :=
    uniform_inverse_for_axis_labels hc op smoothL (fun s _ => axisMem s) (fun s _ => fixL s) rank
  let J := I ∩ (fun t : ℝ => (t,(0 : ℝ × ℝ))) ⁻¹' O
  have openJ : IsOpen J := hi.inter (openO.preimage (continuous_id.prodMk continuous_const))
  have kj : K ⊆ J := fun t ht => ⟨ki ht,ao ⟨ht,rfl⟩⟩
  have sub : J ×ˢ ball (0 : ℝ × ℝ) ρ ⊆ I ×ˢ ball 0 ρ := Set.prod_mono_left inter_subset_left
  refine ⟨γ,H,J,ρ,N ∘ G,hγ,?_,pos,openJ,kj,rp,(smoothN.comp_contDiffOn smoothG).mono sub,
    fun q hq => ou (go (sub hq)),?_,fun q hq => congrArg Prod.snd (right q (sub hq)),?_⟩
  · ext x
    exact ⟨fun h => ⟨subset_closure (inside h),(crit x (subset_closure (inside h))).mpr h⟩,
      fun h => (crit x h.1).mp h.2⟩
  · intro t ht
    have e := left (t,0) ht.2
    simpa [comp_def,fixL] using congrArg N e |>.trans (n0 t)

  · intro s hs t ht loop
    have atZero : G (s,0) = (s,0) := by simpa [fixL] using left (s,0) hs.2
    have cont : ContinuousAt (fun w : ℝ × ℝ => G (s,w)) 0 :=
      (smoothG.contDiffAt ((hi.prod isOpen_ball).mem_nhds ⟨hs.1,mem_ball_self rp⟩)).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt
    have transport : Tendsto (fun w : ℝ × ℝ => (t,(G (s,w)).2)) (𝓝 0) (𝓝 (t,0)) := by
      have c : ContinuousAt (fun w : ℝ × ℝ => (t,(G (s,w)).2)) 0 :=
        continuousAt_const.prodMk (continuous_snd.continuousAt.comp cont)
      simpa [atZero] using c.tendsto
    filter_upwards [ball_mem_nhds (0 : ℝ × ℝ) rp, transport (openO.mem_nhds ht.2)] with w hw hit
    have inv := right (s,w) ⟨hs.1,hw⟩
    have angle : (G (s,w)).1 = s := congrArg Prod.fst inv
    let z : Cyl := (t,(G (s,w)).2)
    have same : N z = N (G (s,w)) := by
      simp [z,N,magneticSlice,angle,loop]
    have sameLabel : labels z = w := by
      have l : labels z = labels (G (s,w)) := by simp only [labels,same]
      exact l.trans (congrArg Prod.snd inv)
    have agree := left z hit
    change G (t,labels z) = z at agree
    rw [sameLabel] at agree
    exact same.symm.trans (congrArg N agree.symm)

#print axioms strongQS_axis_magnetic_label_tube
end QSR.Target
