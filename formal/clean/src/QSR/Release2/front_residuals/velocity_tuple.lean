import QSR.Release2.front_residuals.velocity_descent

/-! Four compact physical tests on one possibly smaller marked box, with a
single freely chosen cutoff and joint germs across the angular seam. -/
noncomputable section
namespace QSR.FrontVelocity
open QSR.Target QSR.LocalJet QSR.FrontInvariant QSR.FrontCoordinates QSR.FrontCoordinates.ActualChart
open QSR.FrontCutoff QSR.FrontCarleman QSR.FrontBox QSR.FrontVolume QSR.TokamakTaylor
open QSR.Rotation QSR.RotationVariation QSR.FrontPeriodic QSR.ProjectedTransport
open Filter Function Set Metric Matrix
open scoped Topology ContDiff
set_option maxHeartbeats 1200000
open private image_chart bump_pair from QSR.Release2.front_residuals.velocity_descent

variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J J' : Set ℝ} {r s : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}

abbrev Param := QSR.TokamakTaylor.Cyl

def pullU (B : Field) (p : Scalar) (a o : V) (E : Param→V) (i : Fin 3) (q : Param) :=
  corrected (K a o) B p (E q) i

private def relU (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) (i : Fin 3) (q : Param) : ℝ :=
  f.cartesianU dom eq qs (totalPressure p B y+q.2.2) i (ψ y+q.2.1,q.1)

private theorem relativeRegular (U : ℝ→Loop 1) (j : Joint (fun l => (U l).val)) (l₀ r₀ : ℝ) :
    ContDiff ℝ ∞ (fun q : Param => U (l₀+q.2.2) (r₀+q.2.1,q.1)) ∧
      ∀ w : ℝ×ℝ, Periodic (fun t => U (l₀+w.2) (r₀+w.1,t)) 1 := by
  let Q := fun q : Param => (l₀+q.2.2,r₀+q.2.1,q.1)
  have sQ : ContDiff ℝ ∞ Q := by dsimp [Q]; fun_prop
  exact ⟨j.comp sQ,fun w => (U (l₀+w.2)).period (r₀+w.1)⟩

private theorem relU_regular (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) (i : Fin 3) : ContDiff ℝ ∞ (relU f dom eq qs i) ∧
      ∀ w, Periodic (fun θ => relU f dom eq qs i (θ,w)) 1 :=
  relativeRegular (f.cb.extendRow f.cr ((f.cartesianRows dom eq qs).U i))
    (f.cb.extendRow_joint f.cr ((f.cartesianRows dom eq qs).U i)) (totalPressure p B y) (ψ y)

private theorem innerLabels {b : ℝ} {w : ℝ×ℝ} (hw : w∈ball (0:ℝ×ℝ) b) (l z : ℝ) :
    l+w.2∈around l b ∧ z+w.1∈around z b := by
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_lt,abs_lt] at hw
  constructor <;> constructor <;> linarith [hw.1.1,hw.1.2,hw.2.1,hw.2.2]

private theorem sampled (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) {q : Param} (hw : q.2∈ball (0:ℝ×ℝ) (f.b/2)) (i : Fin 3) :
    relU f dom eq qs i q=pullU B p a o (periodicPosition F H) i q := by
  have h := innerLabels hw (totalPressure p B y) (ψ y)
  simpa [relU,pullU,pressureSlice] using
    (f.cartesian_samples dom eq qs h.1 (q:=(ψ y+q.2.1,q.1)) h.2 i).1

private theorem original_known (f : PhysicalFamily ch a o) (α : ℝ)
    (cover : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (q : Param) (hq : q.2∈ball (0:ℝ×ℝ) f.b) (ki : |ψ (periodicPosition F H q)-α| < |ψ y-α|) :
    corrected (K a o) B p (periodicPosition F H q)=0 := by
  obtain ⟨l,s₀⟩ := innerLabels hq (totalPressure p B y) (ψ y)
  obtain ⟨ct,x,_,_,_⟩ := f.charts _ l
  have reg := (ct.regular (ψ y+q.2.1,q.1) s₀).self_of_nhds
  have xq : ct.x (ψ y+q.2.1,q.1)=periodicPosition F H q := by simp [x,pressureSlice]
  rw [xq] at reg
  obtain ⟨v,δ⟩ := cover _ reg.mem ki
  have kp : act (K a o) p (periodicPosition F H q)=0 := by
    change fderiv ℝ p _ _=0
    rw [reg.dp,ContinuousLinearMap.smul_apply]
    change _ * act (K a o) ψ _=0
    rw [δ,mul_zero]
  simp only [corrected,kp,v,zero_div,zero_smul,add_zero]

/-- All four physical tests are compared as smooth germs of all three variables.
The image support and the known-side condition refer to the actual Cartesian domain. -/
structure PhysicalTests (f : PhysicalFamily ch a o) (O : Set V) (D : PhysicalBox) (s α h : ℝ) (hp : 0<h) where
  field : Fin 3→Smooth
  speed : Smooth
  fieldCS : ∀ i,(field i).CS
  speedCS : speed.CS
  fieldSupp : ∀ i,tsupport (field i).value⊆O∩D.image
  speedSupp : tsupport speed.value⊆O∩D.image
  fieldGerm : ∀ q : Param, q.2∈ball (0:ℝ×ℝ) s → ∀ i,
    (field i).value ∘ periodicPosition F H =ᶠ[𝓝 q] fun z => tagBump h hp z.2*pullU B p a o (periodicPosition F H) i z
  speedGerm : ∀ q : Param, q.2∈ball (0:ℝ×ℝ) s →
    speed.value ∘ periodicPosition F H =ᶠ[𝓝 q] fun z => tagBump h hp z.2*velocity f z
  known : ∀ x : V, |ψ x-α| < |ψ y-α| → speed x=0 ∧ ∀ i,field i x=0

theorem shared_physical_tests (f : PhysicalFamily ch a o) (small : ActualChart Ω B u p ψ y J' s H F)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) (α : ℝ)
    (cover : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (D : PhysicalBox) (per : D.period=1) (l0 : D.l₀= -(s/2)) (l1 : D.l₁=s/2)
    (r0 : D.r₀= -(s/2)) (r1 : D.r₁=s/2)
    (agree : ∀ x∈parameterBox (Icc (-(s/2)) (s/2)) (Icc (-(s/2)) (s/2)) (Icc 0 1),
        D.X =ᶠ[𝓝 x] normalized F H ∘ coordOrder)
    {O : Set V} (op : IsOpen O) (core : coreCircle F H⊆O) :
    ∃ d>0, ∀ h : ℝ,∀ hp : 0<h,2*h<d → Nonempty (PhysicalTests f O D s α h hp) := by
  obtain ⟨b,bp,_,desc⟩ := small.descend_test_in_box dom eq qs D per l0 l1 r0 r1 agree op core
  refine ⟨min b (f.b/2),lt_min bp (half_pos f.bp),?_⟩
  intro h hp sz
  have hb := (lt_min_iff.mp sz).1
  have hf := (lt_min_iff.mp sz).2
  let χ := fun q : Param => tagBump h hp q.2
  have near (q : Param) (nz : χ q≠0) : q.2∈ball (0:ℝ×ℝ) (f.b/2) := by
    apply ball_subset_ball hf.le
    by_contra no
    exact nz ((tagBump h hp).zero_of_le_dist (le_of_not_gt no))
  have assign (v : Param→ℝ) (sv : ContDiff ℝ ∞ v) (pv : ∀ w,Periodic (fun t => v (t,w)) 1) :
      ∃ g : Smooth,g.CS ∧ tsupport g.value⊆O∩D.image ∧
      ∀ q : Param,q.2∈ball (0:ℝ×ℝ) s → g (periodicPosition F H q)=χ q*v q := by
    have st : ContDiff ℝ ∞ (fun q => χ q*v q) := ((tagBump h hp).contDiff.comp contDiff_snd).mul sv
    have pt (w : ℝ×ℝ) : Periodic (fun t => χ (t,w)*v (t,w)) 1 :=
      fun t => congrArg (fun z => tagBump h hp w*z) (pv w t)
    obtain ⟨g,cg,sg,gr⟩ := desc _ (fun _ _ => st.contDiffAt) pt
    refine ⟨g,cg,sg,fun q hq => ?_⟩
    rw [gr q hq]
    rw [←mul_assoc,bump_pair bp hp hb.le]
  choose u cu us ux using fun i => assign _ (relU_regular f dom eq qs i).1 (relU_regular f dom eq qs i).2
  obtain ⟨v,cv,vs,vx⟩ := assign _ (velocity_regular f).1 (velocity_regular f).2
  have ureal (q : Param) (hq : q.2∈ball (0:ℝ×ℝ) s) (i : Fin 3) :
      u i (periodicPosition F H q)=χ q*pullU B p a o (periodicPosition F H) i q := by
    rw [ux i q hq]
    by_cases z : χ q=0
    · rw [z,zero_mul,zero_mul]
    · rw [sampled f dom eq qs (near q z) i]
  have kf (q : Param) (hq : q.2∈ball (0:ℝ×ℝ) s) (nz : χ q≠0) (cx : |ψ (periodicPosition F H q)-α| < |ψ y-α|) :
      velocity f q=0 ∧ corrected (K a o) B p (periodicPosition F H q)=0 := by
    have inb := ball_subset_ball (half_lt_self f.bp).le (near q nz)
    have labs := innerLabels inb (totalPressure p B y) (ψ y)
    have flux := congrArg Prod.fst (small.periodic_fields dom eq qs (q:=q) hq).2.2.1
    change ψ (periodicPosition F H q)-ψ y=q.2.1 at flux
    have inner : |(ψ y+q.2.1)-α| < |ψ y-α| := by rwa [show ψ y+q.2.1=ψ (periodicPosition F H q) by linarith]
    exact ⟨physical_velocity_known f dom eq qs α cover labs.1 labs.2 inner q.1,original_known f α cover q inb cx⟩
  refine ⟨⟨u,v,cu,cv,us,vs,?_,?_,?_⟩⟩
  · intro q hq i
    filter_upwards [continuous_snd.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hq)] with z hz using ureal z hz i
  · intro q hq
    filter_upwards [continuous_snd.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hq)] with z hz using vx z hz
  · intro x cx
    by_cases In : x∈D.image
    · obtain ⟨q,hq,rfl⟩ := image_chart (ch:=small) qs D per l0 l1 r0 r1 agree In
      rw [vx q hq]
      by_cases z : χ q=0
      · exact ⟨by rw [z,zero_mul],fun i => by rw [ureal q hq i,z,zero_mul]⟩
      · obtain ⟨sv,su⟩ := kf q hq z cx
        exact ⟨by rw [sv,mul_zero],fun i => by rw [ureal q hq i]; change χ q*corrected _ _ _ _ i=0; rw [su]; simp⟩
    · exact ⟨not_ne_iff.mp (fun ne => In (vs (subset_tsupport v.value ne)).2),
        fun i => not_ne_iff.mp (fun ne => In (us i (subset_tsupport (u i).value ne)).2)⟩

/-- The complete pullback derivatives include the first and second derivatives used
in both slice estimates. This conclusion holds at the period seam. -/
theorem PhysicalTests.jets {f : PhysicalFamily ch a o} {O D α h hp}
    (w : PhysicalTests f O D s α h hp) {q : Param} (mem : q.2∈ball (0:ℝ×ℝ) s) (n : ℕ) :
    (∀ i, iteratedFDeriv ℝ n ((w.field i).value ∘ periodicPosition F H) q =
      iteratedFDeriv ℝ n (fun z : Param => tagBump h hp z.2*pullU B p a o (periodicPosition F H) i z) q) ∧
    iteratedFDeriv ℝ n (w.speed.value ∘ periodicPosition F H) q =
      iteratedFDeriv ℝ n (fun z : Param => tagBump h hp z.2*velocity f z) q := by
  have same {v w : Param→ℝ} (e : v=ᶠ[𝓝 q] w) : iteratedFDeriv ℝ n v q=iteratedFDeriv ℝ n w q := by
    have close : v=ᶠ[𝓝[univ] q] w := by simpa using e
    simpa only [iteratedFDerivWithin_univ] using close.iteratedFDerivWithin_eq (𝕜:=ℝ) e.self_of_nhds n
  exact ⟨fun i => same (w.fieldGerm q mem i),same (w.speedGerm q mem)⟩

#print axioms shared_physical_tests
#print axioms PhysicalTests.jets
end QSR.FrontVelocity
