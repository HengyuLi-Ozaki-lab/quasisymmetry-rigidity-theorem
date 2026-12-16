import QSR.Release2.front_coupling.marked_orbit
import QSR.TokamakTubeCoordinates

/-! Periodic transverse slices built from original fields on a regular marked circle. -/
noncomputable section
namespace QSR.FrontMark
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.TokamakTaylor
open Matrix Set Function Metric Filter
open scoped Topology ContDiff
open private rotate_zero from QSR.Release2.front_coupling.marked_rotation

def physicalSlice (B : Field) (ψ : Scalar) (γ : ℝ→V) (q : Cyl) : V :=
  γ q.1 + (q.2.1 • grad ψ (γ q.1) + q.2.2 • B (γ q.1))

private theorem total_smooth {Ω : Set V} {B : Field} {p : Scalar} (eq : Equilibrium Ω B p)
    {q : V} (iq : q∈Ω) : ContDiffAt ℝ ∞ (totalPressure p B) q := by
  have sq := smoothAt_of_near eq.smoothB (subset_closure iq)
  exact ((contDiffAt_const (c:=(2:ℝ))).mul (smoothAt_of_near eq.smoothP (subset_closure iq))).add
    ((dotCLM.contDiff.contDiffAt.comp _ sq).clm_apply sq)

private theorem slice_rank {B : Field} {ψ T : Scalar} {γ : ℝ→V} {t : ℝ} {s h : ℝ}
    (dψ : DifferentiableAt ℝ ψ (γ t)) (dT : DifferentiableAt ℝ T (γ t))
    (reg : grad ψ (γ t)≠0) (tang : fderiv ℝ ψ (γ t) (B (γ t))=0)
    (change : fderiv ℝ T (γ t) (B (γ t))≠0) {F : Cyl→Cyl}
    (form : ∀ q, F q=(q.1,ψ (physicalSlice B ψ γ q)-s,T (physicalSlice B ψ γ q)-h))
    (hf : DifferentiableAt ℝ F (t,0)) : IsUnit (fderiv ℝ F (t,0)) := by
  let x := γ t
  let A := grad ψ x
  let L := fderiv ℝ F (t,0)
  have first (w : Cyl) : (L w).1=w.1 := by
    have e : (Prod.fst : Cyl→ℝ) ∘ F=Prod.fst := by ext q; simp [comp_def,form]
    have d := congrArg (fun f : Cyl→ℝ => fderiv ℝ f (t,0) w) e
    dsimp only at d
    rw [fderiv_comp _ differentiableAt_fst hf,fderiv_fst,fderiv_fst] at d
    exact d
  have side (w : ℝ×ℝ) : L (0,w)=(0,fderiv ℝ ψ x (w.1 • A+w.2 • B x),
      fderiv ℝ T x (w.1 • A+w.2 • B x)) := by
    let v := w.1 • A+w.2 • B x
    have arg : HasDerivAt (fun z : ℝ => (t,z • w)) (0,w) 0 :=
      (hasDerivAt_const 0 t).prodMk (by simpa using (hasDerivAt_id (0:ℝ)).smul_const w)
    have df : HasDerivAt (fun z : ℝ => F (t,z • w)) (L (0,w)) 0 := by
      have hh : DifferentiableAt ℝ F (t,(0:ℝ) • w) := by simpa using hf
      simpa [L] using hh.hasFDerivAt.comp_hasDerivAt 0 arg
    have dv : HasDerivAt (fun z : ℝ => x+z • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    have ds (z : ℝ) : physicalSlice B ψ γ (t,z • w)=x+z • v := by
      simp [physicalSlice,v,A,x,smul_add,smul_smul]
    have p' : DifferentiableAt ℝ ψ (x+(0:ℝ) • v) := by simpa [x] using dψ
    have t' : DifferentiableAt ℝ T (x+(0:ℝ) • v) := by simpa [x] using dT
    have same := (hasDerivAt_const 0 t).prodMk (((p'.hasFDerivAt.comp_hasDerivAt 0 dv).sub_const s).prodMk
      ((t'.hasFDerivAt.comp_hasDerivAt 0 dv).sub_const h))
    apply df.unique
    simpa [form,ds,v] using same
  have inj : Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro w kill
    have wt : w.1=0 := (first w).symm.trans (by rw [kill]; rfl)
    have sides : L (0,w.2)=0 := by simpa only [←wt] using kill
    rw [side] at sides
    have r := congrArg (fun q : Cyl => q.2.1) sides
    have k := congrArg (fun q : Cyl => q.2.2) sides
    change fderiv ℝ ψ x (w.2.1 • A+w.2.2 • B x)=0 at r
    change fderiv ℝ T x (w.2.1 • A+w.2.2 • B x)=0 at k
    rw [map_add,map_smul,map_smul,tang,smul_zero,add_zero,smul_eq_mul] at r
    have normA : fderiv ℝ ψ x A≠0 := (eval_grad ..) ▸ dotProduct_self_eq_zero.not.mpr reg
    have wr := (mul_eq_zero.mp r).resolve_right normA
    rw [wr,zero_smul,zero_add,map_smul,smul_eq_mul] at k
    exact Prod.ext wt (Prod.ext wr ((mul_eq_zero.mp k).resolve_right change))
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨inj,(LinearMap.injective_iff_surjective
    (f:=L.toLinearMap)).mp inj⟩

/-- A common positive disk of actual flux and total-pressure labels over any
compact angular interval, including both ends of the rotation period. -/
theorem marked_physical_label_tube {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {y : V} (iy : y∈Ω) (pos : 0 < |ψ y-α|) (changes : alongB B y≠0)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    {J : Set ℝ} (hj : IsCompact J) :
    ∃ (I : Set ℝ) (r : ℝ) (P : Cyl→V), IsOpen I ∧ J⊆I ∧ 0<r ∧
      ContDiffOn ℝ ∞ P (I ×ˢ ball 0 r) ∧ MapsTo P (I ×ˢ ball 0 r) Ω ∧
      (∀ t∈I,P (t,0)=rotate a o t y) ∧ (∀ q∈I ×ˢ ball 0 r,
        (ψ (P q)-ψ y,totalPressure p B (P q)-totalPressure p B y)=q.2) ∧
      (∀ q∈I ×ˢ ball 0 r, ∃ z : ℝ×ℝ, P q=physicalSlice B ψ (fun t => rotate a o t y) (q.1,z)) ∧
      ∀ s∈I, ∀ t∈I, rotate a o s y=rotate a o t y →
        (fun w : ℝ×ℝ => P (s,w)) =ᶠ[𝓝 0] fun w => P (t,w) := by
  let γ := fun t => rotate a o t y
  let N := physicalSlice B ψ γ
  let T := totalPressure p B
  let obs := fun q : Cyl => (ψ (N q)-ψ y,T (N q)-T y)
  let U := N ⁻¹' Ω
  have data (s : ℝ) := front_rotation_data dom eq qs axisValue iy pos covered s
  have fixN (s : ℝ) : N (s,0)=γ s := by simp [N,physicalSlice]
  have rot : ContDiff ℝ ∞ γ := contDiff_const.add ((tokamakTurn_smooth a).clm_apply contDiff_const)
  have ns : ContDiff ℝ ∞ N := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    have bs := rot.contDiffAt.comp q contDiffAt_fst
    have fp := smoothAt_of_near qs.flux.smoothFlux (subset_closure (data q.1).1)
    have gs : ContDiffAt ℝ ∞ (grad ψ) (γ q.1) :=
      coordGradient.contDiff.contDiffAt.comp _ (fp.fderiv_right (m:=∞) (by simp))
    have b : ContDiffAt ℝ ∞ B (γ q.1) := smoothAt_of_near eq.smoothB (subset_closure (data q.1).1)
    exact bs.add (((contDiffAt_fst.comp q contDiffAt_snd).smul (gs.comp (g:=grad ψ) q bs)).add
      ((contDiffAt_snd.comp q contDiffAt_snd).smul (b.comp (g:=B) q bs)))
  have op : IsOpen U := dom.isOpen.preimage ns.continuous
  have central (s : ℝ) : (s,0)∈U := by change N (s,0)∈Ω; rw [fixN]; exact (data s).1
  have smooth : ContDiffOn ℝ ∞ obs U := by
    intro q hq
    exact ((((smoothAt_of_near qs.flux.smoothFlux (subset_closure hq)).comp q ns.contDiffAt).sub
      contDiffAt_const).prodMk (((total_smooth eq hq).comp q ns.contDiffAt).sub contDiffAt_const))
      |>.contDiffWithinAt
  obtain ⟨Pr,hPr⟩ := qs.flux.pressureProfile
  have fix (s : ℝ) : obs (s,0)=0 := by
    simp only [obs,fixN]
    apply Prod.ext
    · exact sub_eq_zero.mpr (data s).2.1
    · apply sub_eq_zero.mpr
      change 2*p (γ s)+(B (γ s) ⬝ᵥ B (γ s))=2*p y+(B y ⬝ᵥ B y)
      rw [hPr _ (subset_closure (data s).1),hPr y (subset_closure iy),(data s).2.1,(data s).2.2.1,(tokamakTurn_rigid a s).1]
  have rank (s : ℝ) (_ : s∈J) : IsUnit (fderiv ℝ (fun q : Cyl => (q.1,obs q)) (s,0)) := by
    have inside := (data s).1
    apply slice_rank (B:=B) (ψ:=ψ) (T:=T) (γ:=γ) (s:=ψ y) (h:=T y)
      ((smoothAt_of_near qs.flux.smoothFlux (subset_closure inside)).differentiableAt (by simp))
      ((total_smooth eq inside).differentiableAt (by simp)) _ _ _ (fun _ => rfl)
      ((contDiffAt_fst.prodMk (smooth.contDiffAt (op.mem_nhds (central s)))).differentiableAt (by simp))
    · exact fun h => (sub_ne_zero.mp (abs_pos.mp pos)) ((data s).2.1.symm.trans (axisValue _ (subset_closure inside) h))
    · exact (eval_grad ..).symm.trans (qs.flux.fieldTangent _ inside)
    · change fderiv ℝ (totalPressure p B) (γ s) (B (γ s))≠0
      rw [←eval_grad,(data s).2.2.1,(data s).2.2.2.2,(tokamakTurn_rigid a s).1,eval_grad,total_along_field eq iy]
      exact changes
  obtain ⟨O,I,r,G,oo,ou,jo,oi,ji,rp,sg,go,right,left⟩ :=
    uniform_inverse_for_axis_labels hj op smooth (fun s _ => central s) (fun s _ => fix s) rank
  let D := I ∩ (fun s : ℝ => (s,(0:ℝ×ℝ))) ⁻¹' O
  have od : IsOpen D := oi.inter (oo.preimage (continuous_id.prodMk continuous_const))
  have jd : J⊆D := fun s hs => ⟨ji hs,jo ⟨hs,rfl⟩⟩
  have sub : D ×ˢ ball (0:ℝ×ℝ) r ⊆ I ×ˢ ball 0 r := Set.prod_mono_left inter_subset_left
  refine ⟨D,r,N ∘ G,od,jd,rp,(ns.comp_contDiffOn sg).mono sub,fun q hq => ou (go (sub hq)),
    ?_,fun q h => congrArg Prod.snd (right q (sub h)),?_,?_⟩
  · intro t ht
    simpa [comp_def,fix] using (congrArg N (left (t,0) ht.2)).trans (fixN t)
  · intro q hq
    have ang := congrArg Prod.fst (right q (sub hq))
    exact ⟨(G q).2,congrArg N (Prod.ext ang rfl)⟩
  · intro s hs t ht loop
    have zero : G (s,0)=(s,0) := by simpa [fix] using left (s,0) hs.2
    have cont : ContinuousAt (fun w : ℝ×ℝ => G (s,w)) 0 :=
      (sg.contDiffAt ((oi.prod isOpen_ball).mem_nhds ⟨hs.1,mem_ball_self rp⟩)).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt
    have tending : Tendsto (fun w : ℝ×ℝ => (t,(G (s,w)).2)) (𝓝 0) (𝓝 (t,0)) := by
      have ct : ContinuousAt (fun w : ℝ×ℝ => (t,(G (s,w)).2)) 0 :=
        continuousAt_const.prodMk (continuous_snd.continuousAt.comp cont)
      simpa [zero] using ct.tendsto
    filter_upwards [ball_mem_nhds (0:ℝ×ℝ) rp,tending (oo.mem_nhds ht.2)] with w hw hit
    have inv := right (s,w) ⟨hs.1,hw⟩
    have angle : (G (s,w)).1=s := congrArg Prod.fst inv
    let z : Cyl := (t,(G (s,w)).2)
    have same : N z=N (G (s,w)) := by
      change γ s=γ t at loop
      simp [z,N,physicalSlice,angle,loop]
    have obsEq : obs z=w :=
      (show obs z=obs (G (s,w)) by simp only [obs,same]).trans (congrArg Prod.snd inv)
    have e := left z hit
    change G (t,obs z)=z at e
    rw [obsEq] at e
    exact same.symm.trans (congrArg N e.symm)

#print axioms marked_physical_label_tube
end QSR.FrontMark
