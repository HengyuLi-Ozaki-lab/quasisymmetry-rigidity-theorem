import QSR.Release2.front_coupling.green_family_source

/-! The zero- and first-order physical source inputs for both transverse
parameters with a single set of constants. -/
noncomputable section
namespace QSR.ProjectedTransport.JointBackground
open QSR.FrontGreen MeasureTheory Set Filter Function
open scoped Topology ContDiff
open private SameCircles SameCircles.dr SameCircles.center SameCircles.conv loop_dr from QSR.Release2.front_coupling.green_physical
open private angle_row from QSR.Release2.front_coupling.projected_mean_physical
open private angle_der from QSR.Release2.circle_front_linear.circle_energy
set_option maxHeartbeats 1000000
variable {T L R : ℝ} (B : JointBackground T) {S I : Set ℝ}

theorem compact_low_order (ht : 0<T) (hs : IsCompact S) (op : IsOpen I) (band : Icc L R⊆I) :
    LowOrder (B.loopData (S:=S) (I:=I)) ht (B.rows (fun l => (B.b l).N)) (B.cost ht) L R := by
  let J := B.Entries S I
  let lab := fun j:J => (j.1:ℝ)
  have mem := fun j:J => j.1.property
  let Q : J→ℝ→ℝ := B.cost ht
  have non (f : Cyl) (r : ℝ) : 0≤energy T f r := intervalIntegral.integral_nonneg ht.le (fun _ _ => sq_nonneg _)
  have p₀ (j:J) (r:ℝ) : firstEnergy T (B.Jsrc j) r≤Q j r := by
    change _≤energy T (j.2.d.vel ht).val r+firstEnergy T (B.Jsrc j) r+∑ i, energy T (j.2.U i).dt.val r
    exact (le_add_of_nonneg_left (non _ _)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => non _ _))
  have su (j:J) (i:Fin 3) : regular T (B.Jsrc j i) := ⟨(j.2.U i).smooth,(j.2.U i).period⟩
  let reg (f : Loop T) : regular T f.val := ⟨f.smooth,f.period⟩
  have u₁ := (B.admissible_input_jets (S:=S) (I:=I) (L:=L) (R:=R) ht).1
  have row₁ (A : ℝ→Fin 3→Loop T) (s : ∀ i, Joint (fun l => (A l i).val)) :
      BandJets T L R Q 1 (B.rows A) := BandJets.row ht
    (fun (j:J) i => (A (lab j) i).val) B.Jsrc (fun j i => reg _) su
    (fun i => joint_supJets hs (s i) lab mem _) (fun i => (u₁ i).changeCost (fun j r _ => p₀ j r))
  have rowReg (A : ℝ→Fin 3→Loop T) (j:J) : regular T (B.rows A j) := row_regular (fun i => reg _) (su j)
  have near := fun (j:J) r (hr : r∈Icc L R) => B.near_rows op band j hr
  have bs := (row₁ _ B.sS).agree (fun j r hr => (near j r hr).1)
  have bd := (row₁ _ B.sD).agree (fun j r hr => (near j r hr).2.1)
  have ba := (row₁ _ B.sA₀).agree (fun j r hr => (near j r hr).2.2)
  have zD := bd.center ht (fun (j:J) => reg j.2.d.bs)
  have zA := ba.center ht (fun (j:J) => reg j.2.d.H₀)
  have kreg (j:J) : ContDiff ℝ ∞ (B.kern j.1) := kernel_smooth ht (B.bg j).smoothA
    ((contDiff_infty_iff_deriv.mp (B.bg j).smoothC).2.div (B.bg j).smoothA (B.bg j).a_ne) (B.bg j).a_ne
  have zg : BandJets T L R Q 1 (fun (j:J) => (j.2.d.G ht).val) := by
    apply (zA.conv ht kreg (fun (j:J) => reg j.2.d.A₀) (joint_supJets hs (B.smooth_kern ht) lab mem 1)).agree
    intro j r _
    apply Filter.Eventually.of_forall
    intro z t
    rw [JointBackground.kern,conv_kernel_is_recover]
    change CircleInverse.recover T (j.2.d.a z) (deriv j.2.d.C z/j.2.d.a z) (fun t => j.2.d.A₀ (z,t)) t=_
    rw [j.2.fixed.1,j.2.fixed.2]
  have dtU (i : Fin 3) : BandBound T L R Q (fun (j:J) => (j.2.U i).dt.val) := by
    refine ⟨1,zero_le_one,fun j r _ => ?_⟩
    rw [one_mul]
    change energy T (j.2.U i).dt.val r≤energy T _ r+firstEnergy T (B.Jsrc j) r+∑ i, energy T (j.2.U i).dt.val r
    exact (Finset.single_le_sum (f:=fun i => energy T (j.2.U i).dt.val r) (fun _ _ => non _ _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (add_nonneg (non _ _) (Finset.sum_nonneg fun i _ => add_nonneg (non _ _) (non _ _))))
  have bdθ : BandBound T L R Q (fun (j:J) => j.2.d.bs.dt.val) := by
    let D := fun l => (B.b l).D
    let Dθ := fun l i => (D l i).dt
    have h₁ := (row₁ Dθ (fun i => Joint.angle (B.sD i))).1
    have h₂ := BandJets.row (n:=0) ht (fun (j:J) i => (D (lab j) i).val) (fun j i => (j.2.U i).dt.val)
      (fun j i => reg _) (fun j i => reg _) (fun i => joint_supJets hs (B.sD i) lab mem 0) dtU
    apply (BandBound.add ht (fun j => (rowReg Dθ j).1.continuous)
      (fun j => (row_regular (fun i => reg (D (lab j) i)) (fun i => reg (j.2.U i).dt)).1.continuous) h₁ h₂).agree
    intro j r hr t
    have eq : (fun z => j.2.d.bs (r,z))=fun z => B.rows D j (r,z) := funext (near j r hr).2.1.self_of_nhds
    have dd := congrArg (fun f : ℝ→ℝ => deriv f t) eq
    dsimp only at dd
    rw [(angle_der j.2.d.bs.smooth r t).deriv,(angle_der (rowReg D j).1 r t).deriv] at dd
    exact dd.trans (angle_row (D (lab j)) j.2.U (r,t))
  have gr : BandBound T L R Q (fun (j:J) => (j.2.d.G ht).dr.val) :=
    BandBound.agree zg.2 (fun j r _ t => congrFun (loop_dr (j.2.d.G ht)) (r,t))
  have bF : BandBound T L R Q (fun (j:J) => (j.2.d.F ht).val) := by
    obtain ⟨M,m,_,_,all⟩ := B.compact_green_estimates ht hs op band
    exact ⟨M,m,fun j r hr => (all j.1 j.1.property j.2 r hr).1.trans (mul_le_mul_of_nonneg_left (p₀ j r) m)⟩
  refine ⟨?_,bF,zA.1,zg.1,gr,zD.1,?_,bdθ,bs.1,?_,(row₁ _ B.sN).1⟩
  · refine ⟨1,zero_le_one,fun j r _ => ?_⟩
    rw [one_mul]
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => add_nonneg (non _ _) (non _ _))).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => non _ _))
  · exact BandBound.agree zD.2 (fun j r _ t => congrFun (loop_dr j.2.d.bs.proj) (r,t))
  · exact BandBound.agree bs.2 (fun j r _ t => congrFun (loop_dr j.2.d.s) (r,t))

end QSR.ProjectedTransport.JointBackground
