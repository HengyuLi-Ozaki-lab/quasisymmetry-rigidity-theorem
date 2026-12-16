import QSR.TokamakFlowTube
import QSR.TokamakFluxFront
import Mathlib.Topology.Separation.Hausdorff

noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.VacuumRank Set Metric Filter Function Matrix
open scoped ContDiff Topology

private abbrev TV := ℝ × V
private def ray (ψ : Scalar) (q : TV) : V := q.2 + q.1 • grad ψ q.2
private def clock (ψ : Scalar) (q : TV) : TV := (ψ (ray ψ q)-ψ q.2,q.2)

private theorem ray_smooth {ψ : Scalar} {q : TV} (sm : ContDiffAt ℝ ∞ ψ q.2) :
    ContDiffAt ℝ ∞ (ray ψ) q := by
  have sg : ContDiffAt ℝ ∞ (grad ψ) q.2 :=
    coordGradient.contDiff.contDiffAt.comp _ (sm.fderiv_right (m := ∞) (by simp))
  exact contDiffAt_snd.add (contDiffAt_fst.smul (sg.comp _ contDiffAt_snd))

private theorem clock_chart {ψ : Scalar} {x : V} (sm : ContDiffAt ℝ ∞ ψ x) (nz : grad ψ x ≠ 0) :
    ∃ e : PartialHomeomorph TV TV, (e : TV → TV) = clock ψ ∧ (0,x) ∈ e.source := by
  let q : TV := (0,x)
  have rz : ray ψ q=x := by simp [ray,q]
  have ds := (sm.differentiableAt (by simp)).hasFDerivAt
  have sr : ContDiffAt ℝ ∞ (ray ψ) q := ray_smooth sm
  have ss : ContDiffAt ℝ ∞ (fun z : TV => ψ (ray ψ z)-ψ z.2) q :=
    ((rz ▸ sm).comp q sr).sub (sm.comp q contDiffAt_snd)
  have sd := (ss.differentiableAt (by simp)).hasFDerivAt
  have sclock : ContDiffAt ℝ ∞ (clock ψ) q := ss.prodMk contDiffAt_snd
  let L := (fderiv ℝ (fun z : TV => ψ (ray ψ z)-ψ z.2) q).prod (ContinuousLinearMap.snd ℝ ℝ V)
  have dclock : HasFDerivAt (clock ψ) L q := sd.prodMk hasFDerivAt_snd
  have vder : HasDerivAt (fun t : ℝ => ψ (ray ψ (t,x))-ψ x) (fderiv ℝ ψ x (grad ψ x)) 0 := by
    have d : HasDerivAt (fun t : ℝ => x+t • grad ψ x) (grad ψ x) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const (grad ψ x))
    simpa [ray] using ((show HasFDerivAt ψ (fderiv ℝ ψ x) (x+(0:ℝ) • grad ψ x) by simpa using ds).comp_hasDerivAt 0 d).sub_const (ψ x)
  have val := sd.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
  have normal : fderiv ℝ (fun z : TV => ψ (ray ψ z)-ψ z.2) q (1,0) ≠ 0 := by
    have eq := val.unique vder
    rw [eq,←eval_grad]
    exact dotProduct_self_eq_zero.not.mpr nz
  have inj : LinearMap.ker L.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨t,v⟩ hv
    obtain rfl : v=0 := congrArg Prod.snd hv
    have ht := congrArg Prod.fst hv
    change fderiv ℝ _ q (t,0) = 0 at ht
    have scale : (t,(0:V)) = t • ((1,0) : TV) := by simp
    rw [scale,map_smul,smul_eq_mul] at ht
    simp [((mul_eq_zero.mp ht).resolve_right normal)]
  have sur : LinearMap.range L.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective).mp (LinearMap.ker_eq_bot.mp inj))
  let E := ContinuousLinearEquiv.ofBijective L inj sur
  have der : HasFDerivAt (clock ψ) (E : TV →L[ℝ] TV) q := dclock
  have one : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  exact ⟨sclock.toPartialHomeomorph _ der one,rfl,sclock.mem_toPartialHomeomorph_source der one⟩

/-- One jointly continuous exact flux increment on a whole compact regular
set, with the output still in the physical open region and increment zero
fixing the point. The construction uses short straight lines at each point. -/
theorem regular_flux_compact_step {Ω K : Set V} {B : Field} {p ψ : Scalar}
    (ho : Domain Ω) (hf : Flux Ω B p ψ) (compact : IsCompact K) (inside : K ⊆ Ω)
    (regular : ∀ x ∈ K, grad ψ x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ step : ℝ × V → V,
      (∀ x ∈ K, step (0,x)=x) ∧ ∀ x ∈ K, ∀ h : ℝ, |h|<δ →
        ContinuousAt step (h,x) ∧ step (h,x) ∈ Ω ∧ ψ (step (h,x))=ψ x+h := by
  let H := clock ψ
  let A : Set TV := {(0:ℝ)} ×ˢ K
  have fixed (x : V) : H (0,x)=(0,x) := by simp [H,clock,ray]
  have ca : IsCompact A := isCompact_singleton.prod compact
  have chart (q : TV) (m : q ∈ A) : ∃ e : PartialHomeomorph TV TV, (e : TV → TV)=H ∧ q∈e.source := by
    obtain ⟨s,x⟩ := q
    obtain rfl : s=0 := m.1
    exact clock_chart (smoothAt_of_near hf.smoothFlux (subset_closure (inside m.2))) (regular x m.2)
  have ij : InjOn H A := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩ ⟨t,y⟩ ⟨ht,hy⟩ eq
    obtain rfl : s=0 := hs
    obtain rfl : t=0 := ht
    simpa [fixed] using eq
  obtain ⟨O,op,cov,inj⟩ := ij.exists_isOpen_superset ca
    (fun q m => by obtain ⟨e,ef,hs⟩ := chart q m; exact ef ▸ e.continuousAt hs)
    (fun q m => by obtain ⟨e,ef,hs⟩ := chart q m; exact ⟨e.source,e.open_source.mem_nhds hs,ef ▸ e.injOn⟩)
  let G := invFunOn H O
  let step := ray ψ ∘ G
  have init (x : V) (hx : x ∈ K) : G (0,x)=(0,x) := by
    simpa [fixed] using inj.leftInvOn_invFunOn (cov (show (0,x) ∈ A from ⟨rfl,hx⟩))
  let S : Set TV := {q | ContinuousAt step q ∧ step q ∈ Ω ∧ ψ (step q)=ψ q.2+q.1}
  have near (x : V) (hx : x ∈ K) : S ∈ 𝓝 (0,x) := by
    let q : TV := (0,x)
    have mq : q∈A := ⟨rfl,hx⟩
    obtain ⟨e,ef,hs⟩ := chart q mq
    have eq : e q=q := by rw [ef]; exact fixed x
    have ht : q∈e.target := eq ▸ e.map_source hs
    have rev : e.symm q=q := by simpa only [eq] using e.left_inv hs
    have gcont : ContinuousAt e.symm q := e.continuousAt_symm ht
    have gt : Tendsto e.symm (𝓝 q) (𝓝 q) := by simpa only [rev] using gcont.tendsto
    have good : ∀ᶠ y in 𝓝 q, e.symm y∈O := gt (op.mem_nhds (cov mq))
    have ag : G =ᶠ[𝓝 q] e.symm := by
      filter_upwards [e.open_target.mem_nhds ht,good] with z hz hO
      have inv : H (e.symm z)=z := by rw [←ef]; exact e.right_inv hz
      exact (congrArg G inv).symm.trans (inj.leftInvOn_invFunOn hO)
    have sq := smoothAt_of_near hf.smoothFlux (subset_closure (inside hx))
    have rv : ∀ᶠ z in 𝓝 q, ContinuousAt (ray ψ) z := by
      have ss : ContDiffAt ℝ ∞ (ray ψ) q := ray_smooth sq
      exact ((ss.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by norm_num)).mono fun _ h => h.continuousAt
    have rs : ContinuousAt (ray ψ ∘ e.symm) q := by
      have t := (ray_smooth (q:=q) sq).continuousAt.tendsto.comp gt
      simpa only [ContinuousAt,Function.comp_apply,rev] using t
    have cin : ray ψ (e.symm q) ∈ Ω := by simpa [rev,ray,q] using inside hx
    filter_upwards [eventually_eventually_nhds.mpr ag,ag,e.open_target.mem_nhds ht,gt.eventually rv,
      rs (ho.isOpen.mem_nhds cin)] with z germ eqz mem cr inz
    change ContinuousAt (ray ψ ∘ G) z ∧ ray ψ (G z) ∈ Ω ∧ ψ (ray ψ (G z))=ψ z.2+z.1
    have inv : H (e.symm z)=z := by rw [←ef]; exact e.right_inv mem
    have p1 := congrArg Prod.fst inv
    have p2 := congrArg Prod.snd inv
    change ψ (ray ψ (e.symm z))-ψ (e.symm z).2=z.1 at p1
    change (e.symm z).2=z.2 at p2
    refine ⟨((cr.comp (e.continuousAt_symm mem)).congr
      (germ.mono (fun y hy => congrArg (ray ψ) hy.symm))),by simpa only [eqz,Function.comp_apply] using inz,?_⟩
    rw [eqz]
    rw [p2] at p1
    linarith
  have unif : S ∈ 𝓝 (0:ℝ) ×ˢ 𝓝ˢ K := compact.mem_prod_nhdsSet_of_forall fun x hx => by
    rw [←nhds_prod_eq]; exact near x hx
  obtain ⟨I,hi,U,hu,cover⟩ := Filter.mem_prod_iff.mp unif
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp hi
  refine ⟨δ,pos,step,fun x hx => ?_,fun x hx h lt => ?_⟩
  · simp [step,init x hx,ray]
  · exact cover ⟨sub (by simpa [Real.dist_eq] using lt),subset_of_mem_nhdsSet hu hx⟩

#print axioms regular_flux_compact_step
end QSR.Target
