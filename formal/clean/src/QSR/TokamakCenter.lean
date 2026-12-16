import QSR.AxisJerkCircle
import QSR.AxisIntrinsic
import QSR.TokamakPeriod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! On an original circular axis the given generator has one nonzero angular
velocity. This supplies an actual positive central return, before any tube symmetry. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.VacuumRank QSR.Rotation Matrix Set Filter
open scoped ContDiff Topology

/-- Roundness gives a single angular vector for the actual generator on the
critical circle, with no Killing assumption on the generator in any neighborhood. -/
theorem strongQS_circle_axis_generator_rotation {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a c : V} {r : ℝ} (an : a ≠ 0) (rp : 0 < r)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
      a ⬝ᵥ (y-c) = 0 ∧ (y-c) ⬝ᵥ (y-c) = r) :
    ∃ l : ℝ, l ≠ 0 ∧ ∀ y ∈ closure Ω, grad ψ y = 0 → u y = l • K a c y := by
  obtain ⟨q,H,qn,Hp,geo⟩ := strongQS_axis_geometry ho he hq
  obtain ⟨γ,curve,hin,crit,definite⟩ := hq.flux.axis
  have mem s := subset_closure (hin (mem_range_self s))
  have zero s := (crit _ (mem s)).mpr (mem_range_self s)
  have shape s := (circle _).mp ⟨mem s,zero s⟩
  have vel := flux_axis_tangency ho he hq.flux curve hin zero definite
  have bn s := he.nonzero _ (mem s)
  let R := fun y : V => y-c
  have dr (y : V) : HasFDerivAt R (ContinuousLinearMap.id ℝ V) y := (hasFDerivAt_id y).sub_const c
  have plane (s : ℝ) : a ⬝ᵥ B (γ s) = 0 := by
    have der y := (dotCLM a).hasFDerivAt.comp y (dr y)
    have eqn := (axis_field_trace_const_iff curve vel bn (fun t => (der (γ t)).differentiableAt)).mp
      (fun t => (shape t).1.trans (shape 0).1.symm) s
    rw [(der _).fderiv] at eqn
    exact eqn
  have radial (s : ℝ) : R (γ s) ⬝ᵥ B (γ s) = 0 := by
    have der y := dotCLM.hasFDerivAt_of_bilinear (dr y) (dr y)
    have eqn := (axis_field_trace_const_iff curve vel bn (fun t => (der (γ t)).differentiableAt)).mp
      (fun t => (shape t).2.trans (shape 0).2.symm) s
    rw [(der _).fderiv] at eqn
    change R (γ s) ⬝ᵥ B (γ s) + B (γ s) ⬝ᵥ R (γ s) = 0 at eqn
    rw [dotProduct_comm (B _)] at eqn
    linarith
  let C := fun s => K a c (γ s)
  let m := (a ⬝ᵥ a)*r
  let f := fun s => B (γ s) ⬝ᵥ C s
  have mpos : 0 < m := mul_pos
    (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i))
       (Ne.symm (dotProduct_self_eq_zero.not.mpr an))) rp
  have cc (s : ℝ) : C s ⬝ᵥ C s = m := by
    change (a ×₃ (γ s-c)) ⬝ᵥ (a ×₃ (γ s-c)) = _
    rw [cross_dot_cross,(shape s).1,(shape s).2,zero_mul,sub_zero]
  have rep (s : ℝ) : m • B (γ s) = f s • C s := by
    have h := common_normal (b := C s) ((dotProduct_comm ..).trans (plane s))
      ((dotProduct_comm ..).trans (radial s))
    change (C s ⬝ᵥ C s) • B (γ s) = f s • C s at h
    rwa [cc] at h
  have square (s : ℝ) : (f s)^2 = m*H := by
    have h := congrArg (fun v : V => B (γ s) ⬝ᵥ v) (rep s)
    simp only [dotProduct_smul,smul_eq_mul,(geo _ (mem s) (zero s)).2.1] at h
    change m*H = f s*f s at h
    simpa only [pow_two] using h.symm
  have bc : Continuous (B ∘ γ) := continuous_iff_continuousAt.mpr fun t =>
    (smoothAt_of_near he.smoothB (mem t)).continuousAt.comp curve.1.continuous.continuousAt
  have cc' : Continuous C := (crossCLM a).continuous.comp (curve.1.continuous.sub continuous_const)
  have fc : Continuous f := (dotCLM.continuous.comp bc).clm_apply cc'
  have same (s : ℝ) : f s = f 0 := by
    have map : MapsTo f univ {f 0, -(f 0)} := fun t _ =>
      sq_eq_sq_iff_eq_or_eq_neg.mp ((square t).trans (square 0).symm)
    exact isPreconnected_univ.constant_of_mapsTo fc.continuousOn map (mem_univ s) (mem_univ 0)
  have fn : f 0 ≠ 0 := by
    intro bad
    have sq := square 0
    rw [bad,zero_pow (by decide)] at sq
    exact (mul_pos mpos Hp).ne' sq.symm
  refine ⟨q*(f 0/m),mul_ne_zero qn (div_ne_zero fn mpos.ne'),?_⟩
  intro y hy zy
  obtain ⟨s,rfl⟩ := (crit y hy).mp zy
  have e := congrArg (fun v : V => m⁻¹ • v) (rep s)
  simp only [smul_smul,inv_mul_cancel₀ mpos.ne',one_smul,same] at e
  rw [(geo _ hy zy).1,e,smul_smul]
  simp [C,div_eq_mul_inv,mul_comm]

private theorem scalar_constant_on_interval {I : Set ℝ} (cv : Convex ℝ I)
    {f : ℝ → ℝ} (zero : ∀ s ∈ I, HasDerivAt f 0 s) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f t = f s := by
  have bound := cv.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0)
    (fun s hs => (zero s hs).hasDerivWithinAt) (C := 0) (fun _ _ => by simp) hs ht
  simpa [← dist_eq_norm] using bound

/-- The central label stays on the true critical axis: the three scalar
observations characterizing that set are exactly conserved along the trajectory. -/
private theorem central_label_on_axis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {I : Set ℝ} {D : Set E} {F : ℝ × E → V} (patch : GeneratorFlowPatch Ω u I D F)
    {w : E} (hw : w ∈ D) (hz : grad ψ (F (0,w)) = 0)
    {t : ℝ} (ht : t ∈ I) : grad ψ (F (t,w)) = 0 := by
  let path := fun s => F (s,w)
  have inside s hs := patch.inside (s,w) ⟨hs,hw⟩
  have dp (s : ℝ) (hs : s ∈ I) : HasDerivAt path (u (path s)) s := by
    rw [← patch.velocity (s,w) ⟨hs,hw⟩]
    exact ((patch.regular _ ⟨hs,hw⟩).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s w))
  have const (v : Scalar) (diff : ∀ s ∈ I, DifferentiableAt ℝ v (path s))
      (rate : ∀ s ∈ I, fderiv ℝ v (path s) (u (path s)) = 0) : v (path t) = v (path 0) := by
    apply scalar_constant_on_interval (f := v ∘ path) patch.timeConvex _ patch.zeroMem ht
    intro s hs
    rw [← rate s hs]
    exact (diff s hs).hasFDerivAt.comp_hasDerivAt s (dp s hs)
  have data s hs := data_smooth (smoothAt_of_near he.smoothB (subset_closure (inside s hs)))
  have inv s hs := generator_invariants ho he hq (inside s hs)
  have base := (strongQS_intrinsic_axis ho he hq (subset_closure (inside 0 patch.zeroMem))).mp hz
  apply (strongQS_intrinsic_axis ho he hq (subset_closure (inside t ht))).mpr
  change delta B (path t) ≠ 0 ∧ alongB B (path t) = 0 ∧ secondAlong B (path t) = 0
  rw [const _ (fun s hs => (data s hs).2.2.2.2.differentiableAt (by simp)) (fun s hs => (inv s hs).2.2.2),
      const _ (fun s hs => (data s hs).2.1.differentiableAt (by simp)) (fun s hs => (inv s hs).2.1),
      const _ (fun s hs => (data s hs).2.2.1.differentiableAt (by simp)) (fun s hs => (inv s hs).2.2.1)]
  exact base

private theorem positive_circle_orbit {a c x : V} {r l : ℝ} (an : a ≠ 0) (ln : l ≠ 0)
    (plane : a ⬝ᵥ (x-c) = 0) (radius : (x-c) ⬝ᵥ (x-c) = r) :
    ∃ T > 0, ∃ g : ℝ → V, g 0 = x ∧ Function.Periodic g T ∧
      ∀ t, a ⬝ᵥ (g t-c) = 0 ∧ (g t-c) ⬝ᵥ (g t-c) = r ∧
        HasDerivAt g (l • K a c (g t)) t := by
  let b := l • a
  let freq := Real.sqrt (b ⬝ᵥ b)
  have bn : b ≠ 0 := smul_ne_zero ln an
  have bp : 0 < b ⬝ᵥ b := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (b i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr bn))
  have wp : 0 < freq := Real.sqrt_pos.2 bp
  have ws : freq^2 = b ⬝ᵥ b := Real.sq_sqrt bp.le
  let d := x-c
  let j := freq⁻¹ • (b ×₃ d)
  have bd : b ⬝ᵥ d = 0 := by rw [show b = l • a from rfl,smul_dotProduct,show a ⬝ᵥ d = 0 from plane,smul_zero]
  have aj : a ⬝ᵥ j = 0 := by simp [j,b,LinearMap.map_smul₂,dotProduct_smul,dot_self_cross]
  have dj : d ⬝ᵥ j = 0 := by simp [j,dotProduct_smul,dot_cross_self]
  have jj : j ⬝ᵥ j = r := by
    simp only [j,smul_dotProduct,dotProduct_smul,smul_eq_mul,cross_dot_cross,bd,zero_mul,sub_zero]
    rw [show d ⬝ᵥ d = r from radius,← ws]
    field_simp; ring
  have bd' : b ×₃ d = freq • j := by simp [j,smul_smul,wp.ne']
  have bj : b ×₃ j = (-freq) • d := by
    have tri : b ×₃ (b ×₃ d) = (b ⬝ᵥ d) • b - (b ⬝ᵥ b) • d := by
      funext i; fin_cases i <;> simp [cross_apply,dotProduct,Fin.sum_univ_three] <;> ring
    rw [show j = freq⁻¹ • (b ×₃ d) from rfl, map_smul,tri,bd,zero_smul,zero_sub,smul_neg,
      ← ws,smul_smul,neg_smul]
    congr 2
    field_simp; ring
  let g := fun t => c + (Real.cos (freq*t) • d + Real.sin (freq*t) • j)
  refine ⟨(2*Real.pi)/freq,div_pos Real.two_pi_pos wp,g,?_,?_,?_⟩
  · simp [g,d]
  · intro t
    have e : freq*(t+2*Real.pi/freq) = freq*t+2*Real.pi := by field_simp; ring
    simp [g,e,Real.cos_add_two_pi,Real.sin_add_two_pi]
  · intro t
    have shift : g t-c = Real.cos (freq*t) • d + Real.sin (freq*t) • j := by dsimp [g]; abel
    refine ⟨?_,?_,?_⟩
    · rw [shift,dotProduct_add,dotProduct_smul,dotProduct_smul,aj,show a ⬝ᵥ d = 0 from plane]; simp
    · rw [shift,add_dotProduct]
      simp only [smul_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul,dj, dotProduct_comm j d,jj,
        show d ⬝ᵥ d = r from radius,mul_zero,add_zero,zero_add]
      linear_combination r * Real.sin_sq_add_cos_sq (freq*t)
    · have phase : HasDerivAt (fun s => freq*s) freq t := by simpa using (hasDerivAt_id t).const_mul freq
      have der := ((phase.cos.smul_const d).add (phase.sin.smul_const j)).const_add c
      convert der using 1
      change l • (a ×₃ (g t-c)) = _
      rw [← LinearMap.map_smul₂]
      change b ×₃ (g t-c) = _
      rw [shift,(crossProduct b).map_add,(crossProduct b).map_smul,(crossProduct b).map_smul,bd',bj]
      simp only [smul_smul,mul_neg,neg_mul]
      abel

/-- The original critical circle supplies a positive periodic generator orbit
through the mark. Every actual flow patch spanning this time has a single
return on a positive-radius disk, without assuming central return. -/
theorem strongQS_circle_axis_positive_period {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (circle : ∃ a c : V, ∃ r : ℝ, a ≠ 0 ∧ 0 < r ∧ ∀ y : V,
      (y ∈ closure Ω ∧ grad ψ y = 0) ↔ a ⬝ᵥ (y-c) = 0 ∧ (y-c) ⬝ᵥ (y-c) = r)
    {x : V} (hx : x ∈ closure Ω) (hz : grad ψ x = 0) :
    ∃ T > 0, ∃ g : ℝ → V, g 0 = x ∧ Function.Periodic g T ∧
      (∀ t, g t ∈ Ω ∧ grad ψ (g t) = 0 ∧ HasDerivAt g (u (g t)) t) ∧
      ∀ {I : Set ℝ} {D : Set (AxisSectionPlane B x)} {F : ℝ × AxisSectionPlane B x → V},
        GeneratorFlowPatch Ω u I D F → (0 : AxisSectionPlane B x) ∈ D →
        ((fun w => F (0,w)) =ᶠ[𝓝 0] fun w => x + (w:V)) → T ∈ I →
        ∃ r > 0, Metric.ball (0 : AxisSectionPlane B x) r ⊆ D ∧
          ∀ w ∈ Metric.ball (0 : AxisSectionPlane B x) r,
            F (T,w) = F (0,w) ∧ F (0,w) = x + (w:V) := by
  obtain ⟨a,c,r,an,rp,shape⟩ := circle
  obtain ⟨l,ln,rot⟩ := strongQS_circle_axis_generator_rotation ho he hq an rp shape
  obtain ⟨xp,xr⟩ := (shape x).mp ⟨hx,hz⟩
  obtain ⟨T,pos,g,start,period,orbit⟩ := positive_circle_orbit an ln xp xr
  have actual t := (shape _).mpr ⟨(orbit t).1,(orbit t).2.1⟩
  obtain ⟨_,_,inside,axis,_⟩ := hq.flux.axis
  refine ⟨T,pos,g,start,period,fun t => ⟨inside ((axis _ (actual t).1).mp (actual t).2),
    (actual t).2,rot _ (actual t).1 (actual t).2 ▸ (orbit t).2.2⟩,?_⟩
  intro I D F patch hw initial ht
  have base : F (0,0) = x := by simpa using initial.eq_of_nhds
  let f := fun t : ℝ => F (t,0)
  have d (s : ℝ) (hs : s ∈ I) : HasDerivAt f (u (f s)) s := by
    rw [← patch.velocity (s,0) ⟨hs,hw⟩]
    exact ((patch.regular _ ⟨hs,hw⟩).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0))
  have fr (s : ℝ) (hs : s ∈ I) : u (f s) = l • K a c (f s) :=
    rot _ (subset_closure (patch.inside _ ⟨hs,hw⟩))
      (central_label_on_axis ho he hq patch hw ((congrArg (grad ψ) base).trans hz) hs)
  let v := fun s => f s - g s
  let energy := fun s => v s ⬝ᵥ v s
  have dz (s : ℝ) (hs : s ∈ I) : HasDerivAt energy 0 s := by
    have dv := (d s hs).sub (orbit s).2.2
    rw [fr s hs,← smul_sub,show K a c (f s)-K a c (g s) = a ×₃ v s by
      simp only [K,← map_sub]; congr 1; dsimp [v]; abel] at dv
    have dd := dotCLM.hasDerivAt_of_bilinear dv dv
    convert dd using 1
    change 0 = v s ⬝ᵥ (l • (a ×₃ v s)) + (l • (a ×₃ v s)) ⬝ᵥ v s
    rw [dotProduct_smul,smul_dotProduct,dotProduct_comm (_ ×₃ _) _, dot_cross_self]
    simp
  have val := scalar_constant_on_interval patch.timeConvex dz patch.zeroMem ht
  have v₀ : v 0 = 0 := sub_eq_zero.mpr (base.trans start.symm)
  have e₀ : energy 0 = 0 := by change v 0 ⬝ᵥ v 0 = 0; rw [v₀,zero_dotProduct]
  have eqend := sub_eq_zero.mp (dotProduct_self_eq_zero.mp (val.trans e₀))
  change f T = g T at eqend
  have ret : F (T,0) = F (0,0) := by
    have pg : g T = g 0 := by simpa using period 0
    exact eqend.trans (pg.trans (start.trans base.symm))
  exact strongQS_axis_uniform_return_on_disk ho he hq hx hz patch hw initial ht pos ret

#print axioms strongQS_circle_axis_generator_rotation
#print axioms strongQS_circle_axis_positive_period

end QSR.Target
