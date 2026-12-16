import QSR.Release2.front_coupling.marked_tube
import QSR.TokamakClockFlow

/-! Actual angular generator and regular coordinate germs over a whole marked circle. -/
noncomputable section
namespace QSR.FrontMark
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.TokamakTaylor
open Matrix Set Function Metric Filter
open scoped Topology ContDiff
open private total_smooth from QSR.Release2.front_coupling.marked_tube
open private rotate_deriv from QSR.Release2.front_coupling.marked_rotation

private theorem immersion {ψ T : Scalar} {s h : ℝ} {P : Cyl→V} {U : Set Cyl} (op : IsOpen U)
    (lab : ∀ q∈U, (ψ (P q)-s,T (P q)-h)=q.2) {q : Cyl} (hq : q∈U)
    (sp : ContDiffAt ℝ ∞ P q) (ds : DifferentiableAt ℝ ψ (P q)) (dt : DifferentiableAt ℝ T (P q))
    (dn : fderiv ℝ P q et≠0) :
    Function.Bijective (fderiv ℝ P q) ∧ ∃ e : PartialHomeomorph Cyl V,
      (e : Cyl→V)=P ∧ q∈e.source ∧ ContDiffAt ℝ ∞ e.symm (P q) := by
  let obs := fun x => (ψ x-s,T x-h)
  have diff : DifferentiableAt ℝ obs (P q) := (ds.sub_const s).prodMk (dt.sub_const h)
  have germ : obs ∘ P =ᶠ[𝓝 q] Prod.snd := Filter.mem_of_superset (op.mem_nhds hq) (fun y hy => lab y hy)
  have deriv := (sp.differentiableAt (by simp)).hasFDerivAt
  have inj : Injective (fderiv ℝ P q) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨t,z⟩ kill
    have e := DFunLike.congr_fun (germ.fderiv_eq (𝕜:=ℝ)) (t,z)
    rw [(diff.hasFDerivAt.comp q deriv).fderiv,fderiv_snd] at e
    change fderiv ℝ obs (P q) (fderiv ℝ P q (t,z))=z at e
    change fderiv ℝ P q (t,z)=0 at kill
    obtain rfl : z=0 := by simpa only [kill,map_zero] using e.symm
    have scale : ((t,0):Cyl)=t • et := by simp [et]
    rw [scale,map_smul] at kill
    obtain rfl := (smul_eq_zero.mp kill).resolve_right dn
    rfl
  have dims : Module.finrank ℝ Cyl=Module.finrank ℝ V := by simp [Cyl,V,Module.finrank_prod]
  have bij : Bijective (fderiv ℝ P q) := ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(fderiv ℝ P q).toLinearMap) dims).mp inj⟩
  let L := (LinearEquiv.ofBijective (fderiv ℝ P q).toLinearMap bij).toContinuousLinearEquiv
  have der : HasFDerivAt P (L : Cyl→L[ℝ] V) q := deriv
  have one : (1:WithTop ℕ∞)≤∞ := by simp
  exact ⟨bij,sp.toPartialHomeomorph P der one,rfl,sp.mem_toPartialHomeomorph_source der one,sp.to_localInverse der one⟩

/-- Every point of a common positive-radius tube has a smooth inverse coordinate
germ; the physical generator is a nowhere-zero angular speed in these labels. -/
theorem marked_generator_in_labels {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {y : V} (iy : y∈Ω) (pos : 0 < |ψ y-α|) (changes : alongB B y≠0)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    {J : Set ℝ} (hj : IsCompact J) :
    ∃ (I : Set ℝ) (r : ℝ) (P : Cyl→V) (v : Cyl→ℝ), IsOpen I ∧ J⊆I ∧ 0<r ∧
      ContDiffOn ℝ ∞ P (I ×ˢ ball 0 r) ∧ MapsTo P (I ×ˢ ball 0 r) Ω ∧
      (∀ t∈I,P (t,0)=rotate a o t y) ∧ (∀ q∈I ×ˢ ball 0 r,
        (ψ (P q)-ψ y,totalPressure p B (P q)-totalPressure p B y)=q.2) ∧
      (∀ q∈I ×ˢ ball 0 r, ∃ z : ℝ×ℝ, P q=physicalSlice B ψ (fun t => rotate a o t y) (q.1,z)) ∧
      (∀ s∈I, ∀ t∈I, rotate a o s y=rotate a o t y →
        (fun w : ℝ×ℝ => P (s,w)) =ᶠ[𝓝 0] fun w => P (t,w)) ∧
      ContDiffOn ℝ ∞ v (I ×ˢ ball 0 r) ∧ ∀ q∈I ×ˢ ball 0 r,
        v q≠0 ∧ v q • fderiv ℝ P q et=u (P q) ∧ Function.Bijective (fderiv ℝ P q) ∧
          ∃ e : PartialHomeomorph Cyl V, (e : Cyl→V)=P ∧ q∈e.source ∧ ContDiffAt ℝ ∞ e.symm (P q) := by
  obtain ⟨I,r,P,oi,ji,rp,ps,inside,mid,lab,slice,seam⟩ := marked_physical_label_tube dom eq qs axisValue iy pos changes covered hj
  let U := I ×ˢ ball (0:ℝ×ℝ) r
  have op : IsOpen U := oi.prod isOpen_ball
  let D := fun q => fderiv ℝ P q et
  let b := fun q : Cyl => D q ⬝ᵥ u (P q)
  let h := fun q : Cyl => u (P q) ⬝ᵥ u (P q)
  let v := fun q => h q/b q
  let W := {q∈U | grad ψ (P q)≠0 ∧ alongB B (P q)≠0 ∧ b q≠0}
  have regu (q : Cyl) (hq : q∈U) : ContDiffAt ℝ ∞ (fun z => grad ψ (P z)) q ∧
      ContDiffAt ℝ ∞ (fun z => alongB B (P z)) q ∧ ContDiffAt ℝ ∞ b q ∧ ContDiffAt ℝ ∞ h q := by
    have x := subset_closure (inside hq)
    have sp := ps.contDiffAt (op.mem_nhds hq)
    have us := (smoothAt_of_near qs.smoothU x).comp q sp
    have fs := smoothAt_of_near qs.flux.smoothFlux x
    have gs : ContDiffAt ℝ ∞ (grad ψ) (P q) := coordGradient.contDiff.contDiffAt.comp _
      (fs.fderiv_right (m:=∞) (by simp))
    have ds : ContDiffAt ℝ ∞ D q := (sp.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    exact ⟨gs.comp q sp,(QSR.VacuumRank.data_smooth (smoothAt_of_near eq.smoothB x)).2.1.comp q sp,
      (dotCLM.contDiff.contDiffAt.comp q ds).clm_apply us,(dotCLM.contDiff.contDiffAt.comp q us).clm_apply us⟩
  have wo : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro q ⟨hq,gr,gp,bp⟩
    obtain ⟨sg,sa,sb,_⟩ := regu q hq
    exact inter_mem (op.mem_nhds hq) (inter_mem (sg.continuousAt.eventually_ne gr)
      (inter_mem (sa.continuousAt.eventually_ne gp) (sb.continuousAt.eventually_ne bp)))
  have centr : J ×ˢ ({0}:Set (ℝ×ℝ))⊆W := by
    rintro ⟨s,z⟩ ⟨sj,rfl⟩
    have si := ji sj
    have mem : (s,(0:ℝ×ℝ))∈U := ⟨si,mem_ball_self rp⟩
    have data := front_rotation_data dom eq qs axisValue iy pos covered s
    have gr : grad ψ (rotate a o s y)≠0 := fun e => (sub_ne_zero.mp (abs_pos.mp pos))
      (data.2.1.symm.trans (axisValue _ (subset_closure data.1) e))
    have gp : alongB B (rotate a o s y)≠0 := by
      rw [←total_along_field eq data.1,←eval_grad,data.2.2.1,data.2.2.2.2,(tokamakTurn_rigid a s).1,
        eval_grad,total_along_field eq iy]; exact changes
    obtain ⟨_,cn,der⟩ := marked_generator_factor dom eq qs ax axisValue iy pos changes covered
    have dt := ((ps.contDiffAt (op.mem_nhds mem)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f:=fun t : ℝ => (t,(0:ℝ×ℝ))) s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0:ℝ×ℝ)))
    have same : (fun t : ℝ => P (t,0)) =ᶠ[𝓝 s] fun t => rotate a o t y :=
      Filter.mem_of_superset (oi.mem_nhds si) fun t ht => mid t ht
    have d : D (s,0)=generatorMultiple a o u (rotate a o s y) • u (rotate a o s y) :=
      (dt.congr_of_eventuallyEq same.symm).unique (der s).2.2
    have un : u (rotate a o s y)≠0 := fun e => gr (by rw [←qs.crossEq _ data.1,e,map_zero])
    refine ⟨mem,mid s si ▸ gr,mid s si ▸ gp,?_⟩
    change D (s,0) ⬝ᵥ u (P (s,0))≠0
    rw [mid s si,d,smul_dotProduct,smul_eq_mul]
    exact mul_ne_zero (cn s) (dotProduct_self_eq_zero.not.mpr un)
  obtain ⟨I',D',oi',od',ji',zd,cover⟩ := generalized_tube_lemma hj isCompact_singleton wo centr
  obtain ⟨r',r'p,sub⟩ := Metric.mem_nhds_iff.mp (od'.mem_nhds (zd (mem_singleton _)))
  have full : I' ×ˢ ball (0:ℝ×ℝ) r'⊆W := (Set.prod_mono_right sub).trans cover
  have subU : I' ×ˢ ball (0:ℝ×ℝ) r'⊆U := fun _ hq => (full hq).1
  have ii : I'⊆I := fun t ht => (subU (a:=(t,(0:ℝ×ℝ))) ⟨ht,mem_ball_self r'p⟩).1
  refine ⟨I',r',P,v,oi',ji',r'p,ps.mono subU,fun _ hq => inside (subU hq),fun t ht => mid t (ii ht),
    fun q hq => lab q (subU hq),fun q hq => slice q (subU hq),fun s hs t ht => seam s (ii hs) t (ii ht),?_,?_⟩
  · intro q hq
    obtain ⟨_,_,sb,sh⟩ := regu q (subU hq)
    exact (sh.div sb (full hq).2.2.2).contDiffWithinAt
  · intro q hq
    obtain ⟨hu,gr,gp,bp⟩ := full hq
    have ip := inside hu
    have sp := ps.contDiffAt (op.mem_nhds hu)
    have fp := (smoothAt_of_near qs.flux.smoothFlux (subset_closure ip)).differentiableAt (by simp)
    have tp := (total_smooth eq ip).differentiableAt (by simp)
    let obs := fun x => (ψ x-ψ y,totalPressure p B x-totalPressure p B y)
    have df := ((fp.hasFDerivAt.comp q (sp.differentiableAt (by simp)).hasFDerivAt).sub_const (ψ y)).prodMk
      ((tp.hasFDerivAt.comp q (sp.differentiableAt (by simp)).hasFDerivAt).sub_const (totalPressure p B y))
    have germ : obs ∘ P =ᶠ[𝓝 q] Prod.snd := Filter.mem_of_superset (op.mem_nhds hu) fun z hz => lab z hz
    have k := DFunLike.congr_fun (germ.fderiv_eq (𝕜:=ℝ)) et
    change fderiv ℝ (fun x => ((ψ ∘ P) x-ψ y,(totalPressure p B ∘ P) x-totalPressure p B y)) q et=_ at k
    rw [df.fderiv,fderiv_snd] at k
    have tan := common_tangent_is_generator dom eq qs ip gr gp (congrArg Prod.snd k) (congrArg Prod.fst k)
    have un : u (P q)≠0 := fun e => gr (by rw [←qs.crossEq _ ip,e,map_zero])
    have hn := dotProduct_self_eq_zero.not.mpr un
    have dn : D q≠0 := fun e => bp (by simp [b,e])
    refine ⟨div_ne_zero hn bp,?_,immersion op lab hu sp fp tp dn⟩
    change (h q/b q) • D q=_
    change D q=(b q/h q) • u (P q) at tan
    have hp : h q≠0 := hn
    have cancel : (h q/b q)*(b q/h q)=1 := by field_simp [hp,bp]
    rw [tan,smul_smul,cancel,one_smul]

#print axioms marked_generator_in_labels
end QSR.FrontMark
