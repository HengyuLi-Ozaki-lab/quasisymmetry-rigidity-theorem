import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic

/-! Holomorphic dependence for autonomous Banach ODEs. The auxiliary real-time
Picard equation has as its state a bounded map holomorphic in the open unit disk. -/
noncomputable section
namespace QSR.HolomorphicFlow
open Filter Set Metric Complex BoundedContinuousFunction
open scoped Topology NNReal ContDiff BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def holomorphicSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Submodule ℂ (ℂ →ᵇ E) where
  carrier := {u | DifferentiableOn ℂ u (ball 0 1)}
  zero_mem' := differentiableOn_const _
  add_mem' := fun hu hv => hu.add hv
  smul_mem' := fun z _ hu => hu.const_smul z

abbrev Disk (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := ↥(holomorphicSpace E)

instance : CompleteSpace (Disk E) := by
  apply IsClosed.completeSpace_coe
  apply IsSeqClosed.isClosed
  intro u f hu huf
  have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp huf
  exact h.tendstoUniformlyOn.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hu) isOpen_ball

/-- Bounded parameter equal to the identity in the unit disk. The cutoff only
controls the norm outside the disk, where holomorphy is unused. -/
def parameter (z : ℂ) : ℂ := ((max 1 ‖z‖ : ℝ) : ℂ)⁻¹ * z

private theorem parameter_cont : Continuous parameter := by
  have h (z : ℂ) : ((max 1 ‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 0 < max 1 ‖z‖ by positivity).ne'
  exact (((Complex.ofRealCLM.continuous.comp (continuous_const.max continuous_norm)).inv₀ h).mul continuous_id)

private theorem parameter_norm (z : ℂ) : ‖parameter z‖ ≤ 1 := by
  have pos : (0:ℝ) < max 1 ‖z‖ := by positivity
  simp only [parameter,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  rw [←div_eq_inv_mul,div_le_one pos]
  exact le_max_right _ _

private theorem parameter_disk {z : ℂ} (hz : z∈ball 0 1) : parameter z=z := by
  simp only [mem_ball,dist_zero_right] at hz
  simp [parameter,max_eq_left hz.le]

private def value (u : Disk E) (z : ℂ) : E := u.val z

omit [CompleteSpace E] in
private theorem value_norm (u : Disk E) (z : ℂ) : ‖value u z‖ ≤ ‖u‖ := u.val.norm_coe_le_norm z

/-- Quantitative local data for the vector field. -/
structure Bounds (F : E → E) where
  R : ℝ
  C : ℝ
  L : ℝ≥0
  positive : 0<R
  bounded : ∀ x∈closedBall 0 R, ‖F x‖ ≤ C
  holomorphic : ∀ x∈closedBall 0 R, DifferentiableAt ℂ F x
  lipschitz : LipschitzOnWith L F (closedBall 0 R)

private theorem exists_bounds {F : E → E} (hf : AnalyticAt ℂ F 0) : Nonempty (Bounds F) := by
  obtain ⟨L,U,hU,hLip⟩ := (hf.contDiffAt.of_le (m:=1) le_top).exists_lipschitzOnWith
  have ha := hf.eventually_analyticAt
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU ha)
  let R := r/2
  have small : closedBall (0:E) R ⊆ ball 0 r := closedBall_subset_ball (half_lt_self hr)
  have lip := hLip.mono (small.trans (hball.trans inter_subset_left))
  have rpos : 0<R := half_pos hr
  have z : (0:E) ∈ closedBall 0 R := mem_closedBall_self rpos.le
  refine ⟨⟨R,(L:ℝ)*R+‖F 0‖,L,rpos,?_,?_,lip⟩⟩
  · intro x hx
    have d := lip.dist_le_mul x hx 0 z
    calc ‖F x‖ ≤ dist (F x) (F 0) + ‖F 0‖ := by simpa only [dist_zero_right] using dist_triangle (F x) (F 0) 0
         _ ≤ (L:ℝ)*R+‖F 0‖ := by gcongr; exact d.trans (by simpa [dist_zero_right] using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) L.coe_nonneg)
  · intro x hx; exact (hball (small hx)).2.differentiableAt

namespace Bounds
variable {F : E → E} (b : Bounds F)

omit [CompleteSpace E] in
private theorem fieldBound (u : Disk E) (hu : ‖u‖≤b.R) (z : ℂ) :
    ‖parameter z • F (value u z)‖ ≤ b.C := by
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (parameter_norm z)).trans
    (b.bounded _ (mem_closedBall_zero_iff.mpr ((value_norm u z).trans hu)))

/-- The lifted vector field is defined on the full Banach space. Its formula is
used inside the local state ball, and is unconstrained outside that ball. -/
noncomputable def lift (u : Disk E) : Disk E := by
  classical
  by_cases hu : ‖u‖≤b.R
  · have mem (z : ℂ) : value u z ∈closedBall 0 b.R := mem_closedBall_zero_iff.mpr ((value_norm u z).trans hu)
    have fv : Continuous fun z => F (value u z) := continuous_iff_continuousAt.mpr fun z =>
      (b.holomorphic _ (mem z)).continuousAt.comp u.val.continuous.continuousAt
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z => parameter z • F (value u z)) (parameter_cont.smul fv) b.C (b.fieldBound u hu),?_⟩
    change DifferentiableOn ℂ (fun z => parameter z • F (value u z)) (ball 0 1)
    have v : DifferentiableOn ℂ (fun z => z • F (value u z)) (ball 0 1) :=
      differentiableOn_id.smul (fun z hz => (b.holomorphic _ (mem z)).comp_differentiableWithinAt z (u.property z hz))
    exact v.congr fun z hz => by rw [parameter_disk hz]
  · exact 0

omit [CompleteSpace E] in
@[simp] private theorem lift_value (u : Disk E) (hu : ‖u‖≤b.R) (z : ℂ) :
    value (b.lift u) z = parameter z • F (value u z) := by
  classical
  simp only [lift, dif_pos hu, value, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

omit [CompleteSpace E] in
private theorem lift_lipschitz : LipschitzOnWith b.L b.lift (closedBall 0 b.R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [mem_closedBall_zero_iff] at hu hv
  change dist (b.lift u).val (b.lift v).val ≤ _
  apply (BoundedContinuousFunction.dist_le (mul_nonneg b.L.coe_nonneg dist_nonneg)).mpr
  intro z
  change dist (value (b.lift u) z) (value (b.lift v) z) ≤ _
  rw [b.lift_value u hu, b.lift_value v hv,dist_eq_norm,←smul_sub,norm_smul,←dist_eq_norm]
  have hz (w : Disk E) (hw : ‖w‖≤b.R) : value w z ∈closedBall 0 b.R :=
    mem_closedBall_zero_iff.mpr ((value_norm w z).trans hw)
  calc ‖parameter z‖*dist (F (value u z)) (F (value v z)) ≤ dist (F (value u z)) (F (value v z)) :=
         mul_le_of_le_one_left dist_nonneg (parameter_norm z)
       _ ≤ b.L * dist (value u z) (value v z) := b.lipschitz.dist_le_mul _ (hz u hu) _ (hz v hv)
       _ ≤ _ := mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist (f:=u.val) (g:=v.val) z) b.L.coe_nonneg

/-- An actual locally defined real-time trajectory in the Banach space of
holomorphic functions; no holomorphic trajectory is assumed as a premise. -/
theorem exists_disk_trajectory : ∃ U : ℝ → Disk E, U 0=0 ∧ ∀ᶠ t in 𝓝 0,
    HasDerivAt U (b.lift (U t)) t ∧ ‖U t‖ ≤ b.R := by
  let T := b.R / (|b.C|+1)
  have den : 0 < |b.C| + 1 := by positivity
  have pT : 0 < T := div_pos b.positive den
  have hc : b.C * T ≤ b.R := by
    have e : (|b.C|+1)*T=b.R := by dsimp [T]; field_simp
    rw [←e]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self b.C]) pT.le
  have pl : IsPicardLindelof (fun _ => b.lift) (-T) 0 T 0 b.L b.R b.C :=
    { ht₀ := by constructor <;> linarith
      hR := b.positive.le
      lipschitz := fun _ _ => b.lift_lipschitz
      cont := fun _ _ => continuousOn_const
      norm_le := by
        intro t ht u hu
        change ‖(b.lift u).val‖ ≤ _
        apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
        intro z
        change ‖value (b.lift u) z‖ ≤ _
        rw [b.lift_value u (mem_closedBall_zero_iff.mp hu)]
        exact b.fieldBound u (mem_closedBall_zero_iff.mp hu) z
      C_mul_le_R := by simpa using hc }
  obtain ⟨U,initial,sol⟩ := pl.exists_forall_hasDerivWithinAt_Icc_eq 0
  have mid : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr pT,pT⟩
  have localD : ∀ᶠ t in 𝓝 0, HasDerivAt U (b.lift (U t)) t := by
    filter_upwards [isOpen_Ioo.mem_nhds mid] with t ht
    exact (sol t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have cont : ContinuousAt U 0 := localD.self_of_nhds.continuousAt
  have localB : ∀ᶠ t in 𝓝 0, ‖U t‖<b.R := by
    apply cont.norm.eventually_lt continuousAt_const
    simpa [initial] using b.positive
  exact ⟨U,initial,localD.and (localB.mono fun _ => le_of_lt)⟩

end Bounds

private def evaluate (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (z : ℂ) : Disk E →L[ℝ] E :=
  ((BoundedContinuousFunction.evalCLM ℂ z).comp (holomorphicSpace E).subtypeL).restrictScalars ℝ

/-- A genuine real-time solution of a complex analytic autonomous Banach ODE
admits a holomorphic germ in complex time. The germ is constructed in the disk
space, and the original real trajectory is identified using local uniqueness. -/
theorem complex_time_extension {F : E → E} (hF : AnalyticAt ℂ F 0) {γ : ℝ → E} (h0 : γ 0=0)
    (ode : ∀ᶠ t in 𝓝 0, HasDerivAt γ (F (γ t)) t) :
    ∃ G : ℂ → E, AnalyticAt ℂ G 0 ∧ (∀ᶠ t : ℝ in 𝓝 0, G t=γ t) := by
  obtain ⟨b⟩ := exists_bounds hF
  obtain ⟨U,u0,sol⟩ := b.exists_disk_trajectory
  obtain ⟨ε,hε,hU⟩ := Metric.eventually_nhds_iff_ball.mp sol
  have small : ∀ᶠ t in 𝓝 0, ‖γ t‖ < b.R :=
    ode.self_of_nhds.continuousAt.norm.eventually_lt continuousAt_const (by simpa only [h0,norm_zero] using b.positive)
  obtain ⟨δ,hδ,hγ⟩ := Metric.eventually_nhds_iff_ball.mp (ode.and small)
  let a := min ε 1
  have ha : 0<a := lt_min hε one_pos
  let τ := a/2
  have hτ : 0<τ := half_pos ha
  have mid : (0:ℝ)∈Ioo (-a) a := ⟨neg_lt_zero.mpr ha,ha⟩
  have τmem : τ∈Ioo (-a) a := ⟨by linarith,half_lt_self ha⟩
  have Uan : AnalyticAt ℂ (value (U τ)) 0 :=
    (show DifferentiableOn ℂ (value (U τ)) (ball 0 1) from (U τ).property).analyticAt (ball_mem_nhds _ one_pos)
  let G := fun z : ℂ => value (U τ) (z/(τ:ℂ))
  have ss : AnalyticAt ℂ (fun z : ℂ => z/(τ:ℂ)) 0 := by simpa only [div_eq_mul_inv] using (analyticAt_id.mul analyticAt_const)
  have az : (0 : ℂ)/(τ:ℂ)=0 := zero_div _
  have ag : AnalyticAt ℂ G 0 := (az.symm ▸ Uan).comp (x:=0) ss
  refine ⟨G,ag,?_⟩
  have nh : ∀ᶠ t : ℝ in 𝓝 0, |t/τ| < min 1 δ := by
    have cc : ContinuousAt (fun t : ℝ => |t/τ|) 0 := (continuousAt_id.div_const τ).abs
    apply cc.eventually_lt continuousAt_const
    simpa using lt_min one_pos hδ
  filter_upwards [nh] with t ht
  let ξ := t/τ
  have hx1 : |ξ| < 1 := (lt_min_iff.mp ht).1
  have hxδ : |ξ| < δ := (lt_min_iff.mp ht).2
  have hdisk : (ξ : ℂ) ∈ ball 0 1 := by simpa [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hx1
  let f := fun s : ℝ => value (U s) (ξ:ℂ)
  let g := fun s : ℝ => γ (ξ*s)
  have control (s : ℝ) (hs : s∈Ioo (-a) a) : s∈ball 0 ε ∧ ξ*s ∈ball 0 δ := by
    have ab : |s|<a := abs_lt.mpr hs
    constructor
    · simpa [mem_ball,dist_zero_right,Real.norm_eq_abs] using ab.trans_le (min_le_left ε 1)
    · simp only [mem_ball, dist_zero_right,Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg ξ) (ab.le.trans (min_le_right ε 1))).trans_lt hxδ
  have init : f 0=g 0 := by simp [f,g,u0,h0,value]
  let scale := (ContinuousLinearMap.lsmul ℝ ℝ ξ : E →L[ℝ] E)
  have lip : LipschitzOnWith (‖scale‖₊*b.L) (fun x => ξ • F x) (closedBall 0 b.R) :=
    scale.lipschitz.comp_lipschitzOnWith b.lipschitz
  have eq : EqOn f g (Ioo (-a) a) := ODE_solution_unique_of_mem_Ioo (v:=fun _ x => ξ • F x)
    (s:=fun _ => closedBall 0 b.R) (fun _ _ => lip) mid (fun s hs => by
      obtain ⟨hu,bnd⟩ := hU s (control s hs).1
      refine ⟨?_,mem_closedBall_zero_iff.mpr ((value_norm (U s) _).trans bnd)⟩
      have d := (evaluate E (ξ:ℂ)).hasFDerivAt.comp_hasDerivAt s hu
      change HasDerivAt f (value (b.lift (U s)) (ξ:ℂ)) s at d
      simpa only [b.lift_value (U s) bnd,parameter_disk hdisk,Complex.coe_smul,f] using d) (fun s hs => by
        obtain ⟨hd,bnd⟩ := hγ (ξ*s) (control s hs).2
        refine ⟨?_,mem_closedBall_zero_iff.mpr bnd.le⟩
        have d := hd.scomp s ((hasDerivAt_id s).const_mul ξ)
        simpa only [id_eq,mul_one,Function.comp_def,g] using d) init
  have ans := eq τmem
  have v : ξ*τ=t := div_mul_cancel₀ _ hτ.ne'
  change value (U τ) (ξ:ℂ) = γ (ξ*τ) at ans
  rw [v] at ans
  simpa only [G,ξ,Complex.ofReal_div] using ans

/-- Analyticity in the physical real time follows from the complex germ. -/
theorem real_time_analytic {F : E → E} (hF : AnalyticAt ℂ F 0) {γ : ℝ → E} (h0 : γ 0=0)
    (ode : ∀ᶠ t in 𝓝 0, HasDerivAt γ (F (γ t)) t) : AnalyticAt ℝ γ 0 := by
  obtain ⟨G,hG,eq⟩ := complex_time_extension hF h0 ode
  have realG : AnalyticAt ℝ (fun t : ℝ => G (t : ℂ)) 0 :=
    (show AnalyticAt ℝ G ((0 : ℝ) : ℂ) by simpa using (hG.restrictScalars (𝕜:=ℝ))).comp (Complex.ofRealCLM.analyticAt _)
  exact realG.congr eq

/-- Translations of state and of the real time apply the same conclusion at any
point of a given physical trajectory. -/
theorem real_time_analytic_at {F : E → E} {γ : ℝ → E} {t₀ : ℝ}
    (hF : AnalyticAt ℂ F (γ t₀)) (ode : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (F (γ t)) t) :
    AnalyticAt ℝ γ t₀ := by
  let shifted := fun u : E => F (u+γ t₀)
  let path := fun s : ℝ => γ (s+t₀)-γ t₀
  have shift : AnalyticAt ℂ (fun u : E => u+γ t₀) 0 := analyticAt_id.add analyticAt_const
  have analytic : AnalyticAt ℂ shifted 0 :=
    (show AnalyticAt ℂ F (0+γ t₀) by simpa only [zero_add] using hF).comp (x:=0) shift
  have time : Tendsto (fun s : ℝ => s+t₀) (𝓝 0) (𝓝 t₀) := by
    simpa only [id_eq,zero_add] using (continuousAt_id.add_const t₀ : ContinuousAt (fun s : ℝ => s+t₀) 0)
  have sol : ∀ᶠ s in 𝓝 0, HasDerivAt path (shifted (path s)) s := by
    filter_upwards [time ode] with s hs
    change HasDerivAt γ (F (γ (s+t₀))) (s+t₀) at hs
    have d := (hs.scomp (h:=fun u : ℝ => u+t₀) s ((hasDerivAt_id s).add_const t₀)).sub_const (γ t₀)
    simpa only [shifted,path,sub_add_cancel,Function.comp_def,id_eq,one_smul] using d
  have ap := real_time_analytic analytic (by simp [path]) sol
  have rev : AnalyticAt ℝ (fun s : ℝ => s-t₀) t₀ := analyticAt_id.sub analyticAt_const
  have restored := ((show AnalyticAt ℝ path (t₀-t₀) by simpa only [sub_self] using ap).comp (f:=fun s : ℝ => s-t₀) (x:=t₀) rev).add
    (analyticAt_const (v:=γ t₀))
  simpa only [Function.comp_def,Pi.add_def,path,sub_add_cancel] using restored

end QSR.HolomorphicFlow
