import QSR.Release2.front_coupling.projected_mean_recovery
import QSR.Release2.front_coupling.green_physical

/-! The lower-order data in complete-circle reconstruction are fixed smooth
coefficient rows on the actual Cartesian components of U. -/
noncomputable section
namespace QSR.ProjectedTransport
open QSR.FrontGreen QSR.CircleEnergy QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation
open MeasureTheory Filter Function Set
open scoped ContDiff Topology
open private size total uniform_row uniform_conv uniform_center size_nonneg from QSR.Release2.front_coupling.green_uniform
open private radial_der angle_der from QSR.Release2.circle_front_linear.circle_energy
open private SameCircles SameCircles.dr SameCircles.center SameCircles.conv loop_dr from QSR.Release2.front_coupling.green_physical
set_option maxHeartbeats 1400000

variable {T L R : ℝ} {J : Type*}

def dataEnergy (T : ℝ) (u : Fin 3→Loop T) (v : Cyl) (r : ℝ) : ℝ :=
  energy T v r+firstEnergy T (fun i => (u i).val) r+∑ i, energy T (u i).dt.val r

private def Bnd₁ (T L R : ℝ) {J : Type*} (Q : J→ℝ→ℝ) (h : J→Cyl) : Prop :=
  ∃ M≥0, ∀ j r, r∈Icc L R → size T 1 (h j) r≤M*Q j r

private theorem bnd₁_parts {Q : J→ℝ→ℝ} {h : J→Cyl} (ht : 0<T) (b : Bnd₁ T L R Q h) :
    BandBound T L R Q h ∧ BandBound T L R Q (fun j => FrontGreen.dr (h j)) := by
  obtain ⟨M,m,all⟩ := b
  have est (j : J) (r : ℝ) (hr : r∈Icc L R) := all j r hr
  constructor
  · exact ⟨M,m,fun j r hr => (le_add_of_nonneg_right (size_nonneg ht 0 _ r)).trans (est j r hr)⟩
  · exact ⟨M,m,fun j r hr => (le_add_of_nonneg_left (size_nonneg ht 0 _ r)).trans (est j r hr)⟩

private theorem bnd₁_center {Q : J→ℝ→ℝ} {h : J→Cyl} (ht : 0<T) (s : ∀ j, regular T (h j))
    (b : Bnd₁ T L R Q h) : Bnd₁ T L R Q (fun j => center T (h j)) := by
  obtain ⟨M,m,z⟩ := b
  obtain ⟨N,n,hN⟩ := uniform_center (L:=L) (R:=R) ht 1
  refine ⟨N*M,mul_nonneg n m,fun j r hr => ?_⟩
  rw [mul_assoc]
  exact (hN _ (s j) r hr).trans (mul_le_mul_of_nonneg_left (z j r hr) n)

private theorem bnd₁_conv {Q : J→ℝ→ℝ} {h : J→Cyl} (ht : 0<T) (s : ∀ j, regular T (h j))
    {k : Cyl} (sk : ContDiff ℝ ∞ k) (b : Bnd₁ T L R Q h) : Bnd₁ T L R Q (fun j => conv T k (h j)) := by
  obtain ⟨M,m,z⟩ := b
  obtain ⟨N,n,hN⟩ := uniform_conv (L:=L) (R:=R) ht 1 sk
  refine ⟨N*M,mul_nonneg n m,fun j r hr => ?_⟩
  rw [mul_assoc]
  exact (hN _ (s j) r hr).trans (mul_le_mul_of_nonneg_left (z j r hr) n)

private theorem bnd₁_agree {Q : J→ℝ→ℝ} {f h : J→Cyl} (b : Bnd₁ T L R Q h)
    (eqn : ∀ j r, r∈Icc L R → SameCircles r (f j) (h j)) : Bnd₁ T L R Q f := by
  obtain ⟨M,m,bd⟩ := b
  refine ⟨M,m,fun j r hr => ?_⟩
  have e := eqn j r hr
  simpa only [size,energy,e.self_of_nhds,e.dr.self_of_nhds] using bd j r hr

private theorem angle_row (A U : Fin 3→Loop T) (p : ℝ×ℝ) :
    angle (row (fun i => (A i).val) (fun i => (U i).val)) p =
      (row (fun i => (A i).dt.val) (fun i => (U i).val)+row (fun i => (A i).val) (fun i => (U i).dt.val)) p := by
  have sr := row_regular (T:=T) (A:=fun i => (A i).val) (U:=fun i => (U i).val)
    (fun i => ⟨(A i).smooth,(A i).period⟩) (fun i => ⟨(U i).smooth,(U i).period⟩)
  have dj (i : Fin 3) := (angle_der (A i).smooth p.1 p.2).mul (angle_der (U i).smooth p.1 p.2)
  have jet := (HasDerivAt.sum (u:=Finset.univ) (fun i _ => dj i))
  have der := (angle_der sr.1 p.1 p.2).deriv
  change _=angle _ p at der
  rw [←der]
  simpa [FrontGreen.row,Finset.sum_apply,Pi.mul_apply,Pi.add_apply,Finset.sum_add_distrib,Loop.dt] using jet.deriv

/-- With four fixed coefficient rows S,D,A,N, each variation enters exclusively
through the sampled components U and their first radial or angular derivatives.
The source F is not an input. Equalities of the samples are local to the
physical chart; strict radial and angular germs transfer all derivatives. -/
theorem physical_low_order (ht : 0<T) {I : Set ℝ} (op : IsOpen I) (band : Icc L R⊆I)
    (d : J→Data T) (U : J→Fin 3→Loop T) (S D A N : Fin 3→Loop T)
    {a C : ℝ→ℝ} (sa : ContDiff ℝ ∞ a) (sc : ContDiff ℝ ∞ C) (an : ∀ r, a r≠0)
    (fix : ∀ j, (d j).a=a ∧ (d j).C=C)
    (sample : ∀ j r, r∈I → ∀ t,
      (d j).s (r,t)=row (fun i => (S i).val) (fun i => (U j i).val) (r,t) ∧
      (d j).bs (r,t)=row (fun i => (D i).val) (fun i => (U j i).val) (r,t) ∧
      (d j).H₀ (r,t)=row (fun i => (A i).val) (fun i => (U j i).val) (r,t)) :
    LowOrder d ht (fun j => row (fun i => (N i).val) (fun i => (U j i).val))
      (fun j => dataEnergy T (U j) ((d j).vel ht).val) L R := by
  let Q := fun j => dataEnergy T (U j) ((d j).vel ht).val
  let rowU := fun (A : Fin 3→Loop T) (j : J) => row (fun i => (A i).val) (fun i => (U j i).val)
  let regU := fun j i => (show regular T (U j i).val from ⟨(U j i).smooth,(U j i).period⟩)
  have cor (r : ℝ) (j : J) : total T 1 (fun i => (U j i).val) r≤Q j r := by
    have whole := size_nonneg ht 0 ((d j).vel ht).val r
    have θ := Finset.sum_nonneg (s:=Finset.univ) (fun (i : Fin 3) _ => size_nonneg ht 0 (U j i).dt.val r)
    change firstEnergy T _ r≤energy T _ r+firstEnergy T _ r+∑ i, energy T (U j i).dt.val r
    change 0≤energy T _ r at whole
    change 0≤∑ i, energy T (U j i).dt.val r at θ
    linarith
  have brow (B : Fin 3→Loop T) : Bnd₁ T L R Q (rowU B) := by
    obtain ⟨M,m,b⟩ := uniform_row (L:=L) (R:=R) ht 1 (fun i => (B i).val) (fun i => ⟨(B i).smooth,(B i).period⟩)
    exact ⟨M,m,fun j r hr => (b _ (regU j) r hr).trans (mul_le_mul_of_nonneg_left (cor r j) m)⟩
  have regrow (B : Fin 3→Loop T) (j : J) : regular T (rowU B j) :=
    row_regular (fun i => ⟨(B i).smooth,(B i).period⟩) (regU j)
  have near (j : J) (r : ℝ) (hr : r∈Icc L R) :
      SameCircles r (d j).s.val (rowU S j) ∧ SameCircles r (d j).bs.val (rowU D j) ∧
      SameCircles r (d j).H₀.val (rowU A j) := by
    have nbh : ∀ᶠ x in 𝓝 r, x∈I := op.mem_nhds (band hr)
    exact ⟨nbh.mono (fun x hx t => (sample j x hx t).1),nbh.mono (fun x hx t => (sample j x hx t).2.1),
      nbh.mono (fun x hx t => (sample j x hx t).2.2)⟩
  have bS := bnd₁_agree (brow S) (fun j r hr => (near j r hr).1)
  have bD := bnd₁_agree (brow D) (fun j r hr => (near j r hr).2.1)
  have bA := bnd₁_agree (brow A) (fun j r hr => (near j r hr).2.2)
  let reg (f : Loop T) : regular T f.val := ⟨f.smooth,f.period⟩
  have pD := bnd₁_center ht (fun j => reg (d j).bs) bD
  have pA := bnd₁_center ht (fun j => reg (d j).H₀) bA
  let k := kernel T a (fun r => deriv C r/a r)
  have sk : ContDiff ℝ ∞ k := kernel_smooth ht sa ((contDiff_infty_iff_deriv.mp sc).2.div sa an) an
  have bG : Bnd₁ T L R Q (fun j => ((d j).G ht).val) := by
    apply bnd₁_agree (bnd₁_conv ht (fun j => reg (d j).A₀) sk pA)
    intro j r _
    apply Filter.Eventually.of_forall
    intro z t
    rw [conv_kernel_is_recover]
    change CircleInverse.recover T ((d j).a z) (deriv (d j).C z/(d j).a z) (fun s => (d j).A₀ (z,s)) t=_
    rw [(fix j).1,(fix j).2]
  have bθ : BandBound T L R Q (fun j => (d j).bs.dt.val) := by
    obtain ⟨M,m,b⟩ := uniform_row (L:=L) (R:=R) ht 0 (fun i => (D i).val) (fun i => reg (D i))
    have bound : BandBound T L R Q (fun j => row (fun i => (D i).val) (fun i => (U j i).dt.val)) := by
      refine ⟨M,m,fun j r hr => (b _ (fun i => reg (U j i).dt) r hr).trans (mul_le_mul_of_nonneg_left ?_ m)⟩
      change (∑ i, energy T (U j i).dt.val r)≤energy T _ r+firstEnergy T _ r+∑ i, energy T (U j i).dt.val r
      exact le_add_of_nonneg_left (add_nonneg (size_nonneg ht 0 _ r) (Finset.sum_nonneg fun i _ => size_nonneg ht 1 (U j i).val r))
    apply (((bnd₁_parts ht (brow (fun i => (D i).dt))).1).add ht
      (fun j => (regrow (fun i => (D i).dt) j).1.continuous)
      (fun j => (row_regular (fun i => reg (D i)) (fun i => reg (U j i).dt)).1.continuous) bound).agree
    intro j r hr t
    have eq : (fun z => (d j).bs (r,z))=fun z => rowU D j (r,z) := funext ((near j r hr).2.1.self_of_nhds)
    have deriv := congrArg (fun f : ℝ→ℝ => _root_.deriv f t) eq
    dsimp only at deriv
    rw [(angle_der (d j).bs.smooth r t).deriv,(angle_der (regrow D j).1 r t).deriv] at deriv
    exact deriv.trans (angle_row D (U j) (r,t))
  have zp := bnd₁_parts ht pD
  have zg := bnd₁_parts ht bG
  have zs := bnd₁_parts ht bS
  have Fdr : BandBound T L R Q (fun j => (d j).bs.dr.proj.val) := by
    apply zp.2.agree
    intro j r _ t
    exact (Loop.proj_dr ht (d j).bs r t).symm.trans ((congrFun (loop_dr (d j).bs.proj) (r,t)))
  have gr : BandBound T L R Q (fun j => ((d j).G ht).dr.val) :=
    zg.2.agree (fun j r _ t => congrFun (loop_dr ((d j).G ht)) (r,t))
  refine ⟨?_,Fdr.sub ht (fun j => (d j).bs.dr.proj.smooth.continuous) (fun j => ((d j).G ht).dr.smooth.continuous) gr,
    (bnd₁_parts ht pA).1,zg.1,gr,zp.1,?_,bθ,zs.1,?_,(bnd₁_parts ht (brow N)).1⟩
  · refine ⟨1,zero_le_one,fun j r _ => ?_⟩
    rw [one_mul]
    change energy T _ r≤energy T _ r+firstEnergy T _ r+∑ i, energy T (U j i).dt.val r
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => size_nonneg ht 1 (U j i).val r)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => size_nonneg ht 0 (U j i).dt.val r))
  · exact zp.2.agree (fun j r _ t => congrFun (loop_dr (d j).bs.proj) (r,t))
  · exact zs.2.agree (fun j r _ t => congrFun (loop_dr (d j).s) (r,t))

end QSR.ProjectedTransport
