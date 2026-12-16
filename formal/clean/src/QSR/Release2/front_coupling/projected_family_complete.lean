import QSR.Release2.front_coupling.projected_family_inputs

/-! Unified estimate on the compact (total pressure, magnetic flux) rectangle. -/
noncomputable section
namespace QSR.ProjectedTransport.JointBackground
open QSR.FrontGreen MeasureTheory Set Function Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1200000
variable {T L R : ℝ} (B : JointBackground T) {S I : Set ℝ}

/-- M is selected before both labels and before the physical variation. Neither
the toroidal profile C nor its transverse derivative is assumed nonvanishing. -/
theorem compact_complete_circle_L2 (ht : 0<T) (hs : IsCompact S) (op : IsOpen I) (band : Icc L R⊆I)
    (Az : ∀ l∈S, ∀ r∈Icc L R, (B.b l).A.mean r≠0) (gn : ∀ l∈S, ∀ r∈Icc L R, (B.b l).g r≠0) :
    ∃ M≥0, ∀ l∈S, ∀ j : Admissible (B.b l) I, ∀ r∈Icc L R,
      energy T j.d.delta.val r+energy T j.d.delta.dr.val r+energy T j.d.delta.dt.val r+energy T j.dL r≤
        M*dataEnergy T j.U (j.d.vel ht).val r := by
  let J := B.Entries S I
  let d := B.loopData (S:=S) (I:=I)
  let lab := fun j:J => (j.1:ℝ)
  have mem := fun j:J => j.1.property
  let Q : J→ℝ→ℝ := B.cost ht
  have input := B.compact_low_order ht hs op band
  let vF := fun j:J => ((d j).vel ht).add ((d j).F ht)
  have sum : BandBound T L R Q (fun j => (vF j).val) := input.vel.add ht
    (fun j => ((d j).vel ht).smooth.continuous) (fun j => ((d j).F ht).smooth.continuous) input.force
  let K := fun j:J => kernel T (B.bg j).a (fun _ => 0)
  have ksm : Joint (fun l => kernel T (B.b l).a (fun _ => 0)) :=
    joint_kernel ht B.sa (b:=fun _ _ => 0) contDiff_const (fun l => (B.b l).a_ne)
  have w : BandBound T L R Q (fun j => ((d j).amp ht).val) := by
    apply (sum.convFamily (k:=K) ht (fun j => (kernel_smooth (b:=fun _ => 0) ht (B.bg j).smoothA contDiff_const (B.bg j).a_ne).continuous)
      (fun j => ⟨(vF j).smooth,(vF j).period⟩) (joint_supJets hs ksm lab mem 0)).agree
    intro j r _ t
    rw [(d j).amp_as_primitive ht,conv_kernel_is_recover]
    change CircleInverse.recover T (j.2.d.a r) 0 (fun s => vF j (r,s)) t=_
    rw [j.2.fixed.1]
  let C := fun (j:J) (p : ℝ×ℝ) => (B.bg j).C p.1
  let D := fun (j:J) (p : ℝ×ℝ) => deriv (B.bg j).C p.1
  let inv := fun (j:J) (p : ℝ×ℝ) => ((B.bg j).a p.1)⁻¹
  have cc (j:J) : Continuous (C j) := (B.bg j).smoothC.continuous.comp continuous_fst
  have cd (j:J) : Continuous (D j) := (contDiff_infty_iff_deriv.mp (B.bg j).smoothC).2.continuous.comp continuous_fst
  have ci (j:J) : Continuous (inv j) := ((B.bg j).smoothA.continuous.inv₀ (B.bg j).a_ne).comp continuous_fst
  have sbC : SupBound T L R C := scalar_sup_angle (compact_scalar_sup hs B.sc.continuous.continuousOn lab mem)
  have sbD : SupBound T L R D := scalar_sup_angle (compact_scalar_sup hs (joint_scalar_deriv B.sc).continuous.continuousOn lab mem)
  have ciu := B.sa.continuous.inv₀ (fun q => (B.b q.1).a_ne q.2)
  have sbI : SupBound T L R inv := scalar_sup_angle (compact_scalar_sup (k:=fun l r => ((B.b l).a r)⁻¹) hs ciu.continuousOn lab mem)
  have sbP : SupBound T L R (fun j => C j*inv j) := scalar_sup_angle (compact_scalar_sup
    (k:=fun l r => (B.b l).C r*((B.b l).a r)⁻¹) hs (B.sc.continuous.mul ciu).continuousOn lab mem)
  have cw := fun j => ((d j).amp ht).smooth.continuous
  have cg₀ := fun j => ((d j).G ht).smooth.continuous
  have cg₁ := fun j => ((d j).G ht).dr.smooth.continuous
  have cv := fun j => ((d j).vel ht).smooth.continuous
  have osc := fun (j:J) r (h : r∈I) t => (d j).oscillating_jet ht op j.2.raw h t
  have p₀ : BandBound T L R Q (fun j => (d j).delta.proj.val) := by
    apply (((w.mulFamily ht cc cw sbC).add ht (fun j => (cc j).mul (cw j)) cg₀ input.green).sub ht
      (fun j => ((cc j).mul (cw j)).add (cg₀ j)) (fun j => (d j).bs.proj.smooth.continuous) input.bsP).agree
    intro j r hr t
    simpa only [d,loopData,j.2.fixed.2] using (osc j r (band hr) t).1
  have p₁ : BandBound T L R Q (fun j => (d j).delta.proj.dr.val) := by
    have wv := (w.mulFamily ht cd cw sbD).sub ht (fun j => (cd j).mul (cw j)) cv input.vel
    apply ((wv.add ht (fun j => ((cd j).mul (cw j)).sub (cv j)) cg₁ input.greenR).sub ht
      (fun j => (((cd j).mul (cw j)).sub (cv j)).add (cg₁ j)) (fun j => (d j).bs.proj.dr.smooth.continuous) input.bsPR).agree
    intro j r hr t
    simpa only [d,loopData,j.2.fixed.2] using (osc j r (band hr) t).2.1
  have dt : BandBound T L R Q (fun j => (d j).delta.dt.val) := by
    let l := fun j => (C j*inv j)*(vF j).val
    let h := fun j => (d j).A₀.val+D j*((d j).G ht).val
    have zl : BandBound T L R Q l := sum.mulFamily ht (fun j => (cc j).mul (ci j)) (fun j => (vF j).smooth.continuous) sbP
    have sl : ∀ j, Continuous (l j) := fun j => ((cc j).mul (ci j)).mul (vF j).smooth.continuous
    have zh : BandBound T L R Q h := input.A₀.add ht (fun j => (d j).A₀.smooth.continuous)
      (fun j => (cd j).mul (cg₀ j)) (input.green.mulFamily ht cd cg₀ sbD)
    have sh : ∀ j, Continuous (h j) := fun j => (d j).A₀.smooth.continuous.add ((cd j).mul (cg₀ j))
    apply ((zl.add ht sl (fun j => (ci j).mul (sh j)) (zh.mulFamily ht ci sh sbI)).sub ht
      (fun j => (sl j).add ((ci j).mul (sh j))) (fun j => (d j).bs.dt.smooth.continuous) input.bsθ).agree
    intro j r hr t
    have ej := (osc j r (band hr) t).2.2
    dsimp only [d,loopData] at ej
    rw [j.2.fixed.1,j.2.fixed.2] at ej
    change j.2.d.delta.dt (r,t)=_
    rw [ej]
    dsimp only [h,l,C,D,inv,vF,d,loopData,bg,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Loop.add]
    ring
  obtain ⟨out₀,out₁⟩ := family_mean_bounds ht op band (fun j:J => (B.bg j).A) (fun j:J => (B.bg j).H)
    (fun j:J => j.2.d.delta) (fun j:J => j.2.d.s) (fun j:J => j.2.X)
    (joint_mean_inputs hs B.sA B.sH Az lab mem) (fun j r => Az j.1 (mem j) r)
    (fun j => j.2.row) p₀ p₁ input.s input.sr
  have ut := dt.mulFamily ht (fun j:J => (B.bg j).bθ.smooth.continuous) (fun j => (d j).delta.dt.smooth.continuous)
    (joint_supJets hs B.bθ lab mem 0)
  let Uψ := B.rows (fun l => (B.b l).N) (S:=S) (I:=I)
  have cf (j:J) : Continuous (Uψ j) := (row_regular
    (fun i => ⟨((B.bg j).N i).smooth,((B.bg j).N i).period⟩) (fun i => ⟨(j.2.U i).smooth,(j.2.U i).period⟩)).1.continuous
  have cprod := fun j:J => (B.bg j).bθ.smooth.continuous.mul (d j).delta.dt.smooth.continuous
  have cgi : ContinuousOn (uncurry (fun l r => -((B.b l).g r)⁻¹)) (S ×ˢ Icc L R) :=
    ((B.cg.continuousOn (s:=S ×ˢ Icc L R)).inv₀ (fun z hz => gn z.1 hz.1 z.2 hz.2)).neg
  have dlb : BandBound T L R Q (fun j:J => j.2.dL) := by
    apply (input.fluxU.add ht cf cprod ut).scaleFamily ht (compact_scalar_sup hs cgi lab mem)
    intro j r hr t
    rw [j.2.field r (band hr) t]
    change (-Uψ j (r,t)-(B.bg j).bθ (r,t)*(d j).delta.dt (r,t))/(B.bg j).g r=
      -((B.bg j).g r)⁻¹*(Uψ j (r,t)+(B.bg j).bθ (r,t)*(d j).delta.dt (r,t))
    ring
  obtain ⟨M,m,bM⟩ := out₀
  obtain ⟨N,n,bN⟩ := out₁
  obtain ⟨P,p,bP⟩ := dt
  obtain ⟨K,k,bK⟩ := dlb
  refine ⟨M+N+P+K,by positivity,fun l h j r hr => ?_⟩
  let z : J := ⟨⟨l,h⟩,j⟩
  exact (show energy T (d z).delta.val r+energy T (d z).delta.dr.val r+
    energy T (d z).delta.dt.val r+energy T z.2.dL r≤(M+N+P+K)*Q z r by
    linarith only [bM z r hr,bN z r hr,bP z r hr,bK z r hr])

end QSR.ProjectedTransport.JointBackground
