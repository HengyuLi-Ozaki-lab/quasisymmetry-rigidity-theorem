import QSR.Release2.front_coupling.projected_mean_modes

/-! Uniform, fixed-coefficient complete-circle estimate for the chart trace:
no derivatives of v, and no inverse of the possibly flat flux C, enter. -/
noncomputable section
namespace QSR.ProjectedTransport
open QSR.FrontGreen Set MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1200000
variable {T L R : ℝ} {J : Type*} {Q : J→ℝ→ℝ}

/-- Low-order source terms to be supplied by the Euclidean rows in U.
Q may include v but no estimate of a derivative of v is requested. -/
structure LowOrder (d : J→Data T) (ht : 0<T) (Uψ : J→Cyl) (Q : J→ℝ→ℝ) (L R : ℝ) : Prop where
  vel : BandBound T L R Q (fun j => ((d j).vel ht).val)
  force : BandBound T L R Q (fun j => ((d j).F ht).val)
  A₀ : BandBound T L R Q (fun j => (d j).A₀.val)
  green : BandBound T L R Q (fun j => ((d j).G ht).val)
  greenR : BandBound T L R Q (fun j => ((d j).G ht).dr.val)
  bsP : BandBound T L R Q (fun j => (d j).bs.proj.val)
  bsPR : BandBound T L R Q (fun j => (d j).bs.proj.dr.val)
  bsθ : BandBound T L R Q (fun j => (d j).bs.dt.val)
  s : BandBound T L R Q (fun j => (d j).s.val)
  sr : BandBound T L R Q (fun j => (d j).s.dr.val)
  fluxU : BandBound T L R Q Uψ

/-- The exact raw equation and the actual KX and Bδ rows determine all four
output traces, with one uniform constant for every member of the input family. -/
theorem uniform_complete_trace (ht : 0<T) {I : Set ℝ} (op : IsOpen I) (band : Icc L R⊆I)
    (d : J→Data T) {a C g : ℝ→ℝ} (sa : ContDiff ℝ ∞ a) (sc : ContDiff ℝ ∞ C)
    (an : ∀ x, a x≠0) (fixed : ∀ j, (d j).a=a ∧ (d j).C=C)
    (A H bθ : Loop T) (X : J→Loop T)
    (Az : ∀ r∈Icc L R, A.mean r≠0) (gn : ∀ r∈Icc L R, g r≠0) (cg : ContinuousOn g (Icc L R))
    (raw : ∀ j r, r∈I → ∀ t, (d j).RawAt r t)
    (rotation : ∀ j r, r∈I → ∀ t, A (r,t)*(d j).delta (r,t)+H (r,t)*(d j).s (r,t)+(X j).dt (r,t)=0)
    (Uψ dl : J→Cyl) (sUψ : ∀ j, Continuous (Uψ j))
    (field : ∀ j r, r∈Icc L R → ∀ t, dl j (r,t)=(-Uψ j (r,t)-bθ (r,t)*(d j).delta.dt (r,t))/g r)
    (input : LowOrder d ht Uψ Q L R) :
    ∃ M≥0, ∀ j r, r∈Icc L R →
      energy T (d j).delta.val r+energy T (d j).delta.dr.val r+
        energy T (d j).delta.dt.val r+energy T (dl j) r ≤ M*Q j r := by
  let vF := fun j => ((d j).vel ht).add ((d j).F ht)
  have sum : BandBound T L R Q (fun j => (vF j).val) := input.vel.add ht
    (fun j => ((d j).vel ht).smooth.continuous) (fun j => ((d j).F ht).smooth.continuous) input.force
  let K := kernel T a (fun _ => 0)
  have ksm : ContDiff ℝ ∞ K := kernel_smooth ht sa contDiff_const an
  have w : BandBound T L R Q (fun j => ((d j).amp ht).val) := by
    apply (sum.conv ht ksm.continuous (fun j => ⟨(vF j).smooth,(vF j).period⟩)).agree
    intro j r _ t
    rw [(d j).amp_as_primitive ht,conv_kernel_is_recover]
    change CircleInverse.recover T ((d j).a r) 0 (fun s => vF j (r,s)) t=_
    rw [(fixed j).1]
  let coef := fun p : ℝ×ℝ => C p.1
  let coef' := fun p : ℝ×ℝ => deriv C p.1
  let inv := fun p : ℝ×ℝ => (a p.1)⁻¹
  have cc : Continuous coef := sc.continuous.comp continuous_fst
  have cd : Continuous coef' := (contDiff_infty_iff_deriv.mp sc).2.continuous.comp continuous_fst
  have ci : Continuous inv := (sa.continuous.inv₀ an).comp continuous_fst
  have cw := fun j => ((d j).amp ht).smooth.continuous
  have cg₀ := fun j => ((d j).G ht).smooth.continuous
  have cg₁ := fun j => ((d j).G ht).dr.smooth.continuous
  have cv := fun j => ((d j).vel ht).smooth.continuous
  have osc := fun j r (h : r∈I) t => (d j).oscillating_jet ht op (raw j) h t
  have p₀ : BandBound T L R Q (fun j => (d j).delta.proj.val) := by
    apply (((w.mul ht cc cw).add ht (fun j => cc.mul (cw j)) cg₀ input.green).sub ht
      (fun j => (cc.mul (cw j)).add (cg₀ j)) (fun j => (d j).bs.proj.smooth.continuous) input.bsP).agree
    intro j r hr t
    simpa only [(fixed j).2] using (osc j r (band hr) t).1
  have p₁ : BandBound T L R Q (fun j => (d j).delta.proj.dr.val) := by
    have wv := (w.mul ht cd cw).sub ht (fun j => cd.mul (cw j)) cv input.vel
    apply ((wv.add ht (fun j => (cd.mul (cw j)).sub (cv j)) cg₁ input.greenR).sub ht
      (fun j => ((cd.mul (cw j)).sub (cv j)).add (cg₁ j)) (fun j => (d j).bs.proj.dr.smooth.continuous) input.bsPR).agree
    intro j r hr t
    simpa only [(fixed j).2] using (osc j r (band hr) t).2.1
  have dt : BandBound T L R Q (fun j => (d j).delta.dt.val) := by
    let l := fun j => (coef*inv)*(vF j).val
    let h := fun j => (d j).A₀.val+coef'*((d j).G ht).val
    have zl : BandBound T L R Q l := sum.mul ht (cc.mul ci) (fun j => (vF j).smooth.continuous)
    have sl : ∀ j, Continuous (l j) := fun j => (cc.mul ci).mul (vF j).smooth.continuous
    have zh : BandBound T L R Q h := input.A₀.add ht (fun j => (d j).A₀.smooth.continuous)
      (fun j => cd.mul (cg₀ j)) (input.green.mul ht cd cg₀)
    have sh : ∀ j, Continuous (h j) := fun j => (d j).A₀.smooth.continuous.add (cd.mul (cg₀ j))
    apply ((zl.add ht sl (fun j => ci.mul (sh j)) (zh.mul ht ci sh)).sub ht
      (fun j => (sl j).add (ci.mul (sh j))) (fun j => (d j).bs.dt.smooth.continuous) input.bsθ).agree
    intro j r hr t
    have ej := (osc j r (band hr) t).2.2
    rw [(fixed j).1,(fixed j).2] at ej
    rw [ej]
    dsimp only [h,l,coef,coef',inv,vF,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Loop.add]
    ring
  obtain ⟨out₀,out₁⟩ := mean_reconstruction_bounds ht op band A H Az
    (fun j => (d j).delta) (fun j => (d j).s) X rotation p₀ p₁ input.s input.sr
  have ut := dt.mul ht bθ.smooth.continuous (fun j => (d j).delta.dt.smooth.continuous)
  have cprod := fun j => bθ.smooth.continuous.mul (d j).delta.dt.smooth.continuous
  have dlb : BandBound T L R Q dl := by
    apply (input.fluxU.add ht sUψ cprod ut).scaleOn (cg.inv₀ gn).neg ht
    intro j r hr t
    rw [field j r hr t]
    change (-_ - _)/g r= -(g r)⁻¹*(_+_)
    ring
  obtain ⟨M,m,bM⟩ := out₀
  obtain ⟨N,n,bN⟩ := out₁
  obtain ⟨P,p,bP⟩ := dt
  obtain ⟨K,k,bK⟩ := dlb
  refine ⟨M+N+P+K,by positivity,fun j r hr => ?_⟩
  linarith only [bM j r hr,bN j r hr,bP j r hr,bK j r hr]

end QSR.ProjectedTransport
