import QSR.AxisJerk
import QSR.AxisCircle

/-! Intrinsic roundness of a true critical axis, using the magnetic two-jet. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation Matrix Set
open scoped ContDiff Topology

theorem axis_field_trace_const_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → V} {B : Field} (hγ : AxisParam γ)
    (tan : ∀ s, ∃ q : ℝ, B (γ s) = q • deriv γ s) (bn : ∀ s, B (γ s) ≠ 0)
    {F : V → E} (df : ∀ s, DifferentiableAt ℝ F (γ s)) :
    (∀ s, F (γ s) = F (γ 0)) ↔ ∀ s, fderiv ℝ F (γ s) (B (γ s)) = 0 := by
  have chain s := (df s).hasFDerivAt.comp_hasDerivAt s (hγ.1.differentiable (by simp) s).hasDerivAt
  constructor
  · intro same s
    have eqn : F ∘ γ = fun _ => F (γ 0) := funext same
    have d := (chain s).deriv
    rw [eqn,deriv_const] at d
    obtain ⟨q,hq⟩ := tan s
    rw [hq,map_smul,← d,smul_zero]
  · intro van s
    apply is_const_of_deriv_eq_zero (f := F ∘ γ) (fun j => (chain j).differentiableAt) _ s 0
    intro j
    obtain ⟨q,hq⟩ := tan j
    have qn : q ≠ 0 := by
      rintro rfl
      exact bn j (by simpa using hq)
    have d := van j
    rw [hq,map_smul] at d
    exact (chain j).deriv.trans ((smul_eq_zero.mp d).resolve_left qn)

private theorem axis_orthogonal_basis {a b r x : V}
    (an : a ≠ 0) (bn : b ≠ 0) (rn : r ≠ 0)
    (ab : a ⬝ᵥ b = 0) (ra : r ⬝ᵥ a = 0) (rb : r ⬝ᵥ b = 0)
    (xa : x ⬝ᵥ a = 0) (xb : x ⬝ᵥ b = 0) (xr : x ⬝ᵥ r = 0) : x = 0 := by
  let n := a ×₃ b
  have nn : n ⬝ᵥ n ≠ 0 := by
    change (a ×₃ b) ⬝ᵥ a ×₃ b ≠ 0
    rw [cross_dot_cross,ab,zero_mul,sub_zero]
    exact mul_ne_zero (dotProduct_self_eq_zero.not.mpr an) (dotProduct_self_eq_zero.not.mpr bn)
  have rr := common_normal (b := n) ra rb
  have xp := common_normal (b := n) xa xb
  change (n ⬝ᵥ n) • r = (r ⬝ᵥ n) • n at rr
  change (n ⬝ᵥ n) • x = (x ⬝ᵥ n) • n at xp
  have rs : r ⬝ᵥ n ≠ 0 := by
    intro bad
    rw [bad,zero_smul] at rr
    exact rn ((smul_eq_zero.mp rr).resolve_left nn)
  have dot := congrArg (fun z : V => r ⬝ᵥ z) xp
  simp only [dotProduct_smul,smul_eq_mul,dotProduct_comm r x,xr,mul_zero] at dot
  rw [(mul_eq_zero.mp dot.symm).resolve_right rs,zero_smul] at xp
  exact (smul_eq_zero.mp xp).resolve_left nn

private theorem round_iff_jerk_on_curve {γ : ℝ → V} {B : Field} {H : ℝ}
    (curve : AxisParam γ)
    (tan : ∀ s, ∃ q : ℝ, B (γ s) = q • deriv γ s)
    (sm : ∀ s, ContDiffAt ℝ ∞ B (γ s)) (bn : ∀ s, B (γ s) ≠ 0)
    (hp : 0 < H) (hs : ∀ s, B (γ s) ⬝ᵥ B (γ s) = H)
    (orth : ∀ s, B (γ s) ⬝ᵥ material B B (γ s) = 0)
    (anz : ∀ s, material B B (γ s) ≠ 0) :
    (∃ a c : V, ∃ r : ℝ, a ≠ 0 ∧ 0 < r ∧
      ∀ y : V, y ∈ range γ ↔ a ⬝ᵥ (y-c) = 0 ∧ (y-c) ⬝ᵥ (y-c) = r) ↔
    ∀ s, axisJerk B (γ s) = 0 := by
  let A := material B B
  have db s := (sm s).differentiableAt (by simp)
  have da (s : ℝ) : DifferentiableAt ℝ A (γ s) :=
    (((sm s).fderiv_right (m := ∞) (by simp)).clm_apply (sm s)).differentiableAt (by simp)
  change ∀ s, B (γ s) ⬝ᵥ A (γ s) = 0 at orth
  have diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : V → E}
      (F' : ∀ s, DifferentiableAt ℝ F (γ s)) {z : E} (constant : ∀ s, F (γ s)=z) :=
    (axis_field_trace_const_iff curve tan bn F').mp (fun s => (constant s).trans (constant 0).symm)
  constructor
  · rintro ⟨a,c,r,an,rp,axis⟩
    have e (s : ℝ) := (axis _).mp (mem_range_self s)
    let R : Field := fun y => y-c
    have dR (y : V) : HasFDerivAt R (ContinuousLinearMap.id ℝ V) y :=
      (hasFDerivAt_id y).sub_const c
    have plane (s : ℝ) : a ⬝ᵥ B (γ s) = 0 := by
      have der y := (dotCLM a).hasFDerivAt.comp y (dR y)
      have h := diff (F := (dotCLM a) ∘ R) (fun t => (der (γ t)).differentiableAt) (fun t => (e t).1) s
      rw [(der _).fderiv] at h
      exact h
    have radial (s : ℝ) : R (γ s) ⬝ᵥ B (γ s) = 0 := by
      have der y := dotCLM.hasFDerivAt_of_bilinear (dR y) (dR y)
      have h := diff (F := fun y => dotCLM (R y) (R y)) (fun t => (der (γ t)).differentiableAt) (fun t => (e t).2) s
      rw [(der _).fderiv] at h
      change R (γ s) ⬝ᵥ B (γ s) + B (γ s) ⬝ᵥ R (γ s) = 0 at h
      rw [dotProduct_comm (B _)] at h
      linarith
    have pa (s : ℝ) : a ⬝ᵥ A (γ s) = 0 := by
      have der t := (dotCLM a).hasFDerivAt.comp (γ t) (db t).hasFDerivAt
      have h := diff (F := (dotCLM a) ∘ B) (fun t => (der t).differentiableAt) plane s
      rw [(der s).fderiv] at h
      exact h
    have ra (s : ℝ) : R (γ s) ⬝ᵥ A (γ s) = -H := by
      have der t := dotCLM.hasFDerivAt_of_bilinear (dR (γ t)) (db t).hasFDerivAt
      have h := diff (F := fun y => dotCLM (R y) (B y)) (fun t => (der t).differentiableAt) radial s
      rw [(der s).fderiv] at h
      change R (γ s) ⬝ᵥ A (γ s) + B (γ s) ⬝ᵥ B (γ s) = 0 at h
      linarith [hs s]
    let l := H/r
    have lr : l*r=H := div_mul_cancel₀ _ rp.ne'
    have acc (s : ℝ) : A (γ s) = -(l • R (γ s)) := by
      apply eq_neg_of_add_eq_zero_left
      have rr : R (γ s) ⬝ᵥ R (γ s) = r := (e s).2
      have roa : R (γ s) ⬝ᵥ a = 0 := (dotProduct_comm ..).trans (e s).1
      apply axis_orthogonal_basis an (bn s) (r := R (γ s))
          (fun rzero => rp.ne' (by simpa only [rzero,zero_dotProduct] using rr.symm))
          (plane s) roa (radial s)
      · simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm (A _) a,pa,roa,mul_zero,add_zero]
      · simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm (A _) (B _),orth,radial,mul_zero,add_zero]
      · rw [add_dotProduct,smul_dotProduct,smul_eq_mul,rr,lr,dotProduct_comm,ra]; ring
    have second (s : ℝ) : material B A (γ s) = -(l • B (γ s)) := by
      have dr t := (da t).hasFDerivAt.add ((dR (γ t)).const_smul l)
      have h := diff (F := fun y => A y+l • R y) (fun t => (dr t).differentiableAt)
        (fun t => show A (γ t)+l • R (γ t)=0 by rw [acc,neg_add_cancel]) s
      rw [(dr s).fderiv] at h
      exact eq_neg_of_add_eq_zero_left h
    intro s
    have norm : A (γ s) ⬝ᵥ A (γ s) = l*H := by
      calc A (γ s) ⬝ᵥ A (γ s) = A (γ s) ⬝ᵥ -(l • R (γ s)) := congrArg _ (acc s)
           _ = l*H := by rw [dotProduct_neg,dotProduct_smul,smul_eq_mul,dotProduct_comm,ra]; ring
    change (B (γ s) ⬝ᵥ B (γ s)) • material B A (γ s) + (A (γ s) ⬝ᵥ A (γ s)) • B (γ s) = 0
    rw [hs,second,norm,smul_neg,smul_smul,mul_comm H l,neg_add_cancel]
  · intro jerk
    have force (s : ℝ) : material B A (γ s) = -(((A (γ s) ⬝ᵥ A (γ s))/H) • B (γ s)) := by
      have j := jerk s
      change (B (γ s) ⬝ᵥ B (γ s)) • material B A (γ s) + (A (γ s) ⬝ᵥ A (γ s)) • B (γ s) = 0 at j
      rw [hs] at j
      have p := congrArg (fun z : V => H⁻¹ • z) (eq_neg_of_add_eq_zero_left j)
      simpa only [smul_neg,smul_smul,inv_mul_cancel₀ hp.ne',one_smul,div_eq_inv_mul] using p
    let l := (A (γ 0) ⬝ᵥ A (γ 0))/H
    have norm (s : ℝ) : A (γ s) ⬝ᵥ A (γ s) = A (γ 0) ⬝ᵥ A (γ 0) := by
      have der t := dotCLM.hasFDerivAt_of_bilinear (da t).hasFDerivAt (da t).hasFDerivAt
      apply (axis_field_trace_const_iff curve tan bn (fun t => (der t).differentiableAt)).mpr _ s
      intro t
      rw [(der t).fderiv]
      change A (γ t) ⬝ᵥ material B A (γ t) + material B A (γ t) ⬝ᵥ A (γ t) = 0
      rw [force]
      simp [dotProduct_comm (A _) (B _),orth]
    have ln : l ≠ 0 := div_ne_zero (dotProduct_self_eq_zero.not.mpr (anz 0)) hp.ne'
    have force' (t : ℝ) : material B A (γ t) = -(l • B (γ t)) := by rw [force,norm]
    let c := γ 0 + l⁻¹ • A (γ 0)
    have ctr (s : ℝ) : γ s+l⁻¹ • A (γ s) = c := by
      have der t := (hasFDerivAt_id (γ t)).add ((da t).hasFDerivAt.const_smul l⁻¹)
      apply (axis_field_trace_const_iff curve tan bn (fun t => (der t).differentiableAt)).mpr _ s
      intro t
      rw [(der t).fderiv]
      change B (γ t) + l⁻¹ • material B A (γ t) = 0
      simp [force',smul_smul,ln]
    have rad (s : ℝ) : γ s-c = -(l⁻¹ • A (γ s)) := by rw [← ctr s]; abel
    let a := B (γ 0) ×₃ A (γ 0)
    have normal (s : ℝ) : B (γ s) ×₃ A (γ s) = a := by
      have der t := crossCLM.hasFDerivAt_of_bilinear (db t).hasFDerivAt (da t).hasFDerivAt
      apply (axis_field_trace_const_iff curve tan bn (fun t => (der t).differentiableAt)).mpr _ s
      intro t
      rw [(der t).fderiv]
      change B (γ t) ×₃ material B A (γ t) + A (γ t) ×₃ A (γ t) = 0
      simp [force']
    have an : a ≠ 0 := by
      intro bad
      have e := cross_dot_cross (B (γ 0)) (A (γ 0)) (B (γ 0)) (A (γ 0))
      change a ⬝ᵥ a = _ at e
      rw [bad,zero_dotProduct,orth,zero_mul,sub_zero,hs] at e
      exact (mul_ne_zero hp.ne' (dotProduct_self_eq_zero.not.mpr (anz 0))) e.symm
    have pl (s : ℝ) : a ⬝ᵥ (γ s-c) = 0 := by rw [← normal s,rad,dotProduct_neg,dotProduct_smul,dotProduct_comm _ (A _),dot_cross_self]; simp
    let r := (γ 0-c) ⬝ᵥ (γ 0-c)
    have sph (s : ℝ) : (γ s-c) ⬝ᵥ (γ s-c) = r := by
      dsimp only [r]; rw [rad s,rad 0]
      simp only [neg_dotProduct,dotProduct_neg,neg_neg,smul_dotProduct,dotProduct_smul,smul_eq_mul,norm s]
    have rp : 0 < r := by
      have rn : γ 0-c ≠ 0 := by rw [rad 0]; exact neg_ne_zero.mpr (smul_ne_zero (inv_ne_zero ln) (anz 0))
      exact lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg ((γ 0-c) j))
        (Ne.symm (dotProduct_self_eq_zero.not.mpr rn))
    have vel (s : ℝ) : ∃ q : ℝ, a ×₃ (γ s-c) = q • deriv γ s := by
      have triple (u v : V) : (u ×₃ v) ×₃ v = (u ⬝ᵥ v) • v - (v ⬝ᵥ v) • u := by
        funext j
        fin_cases j <;> simp [cross_apply,dotProduct,Fin.sum_univ_three] <;> ring
      obtain ⟨q,tq⟩ := tan s
      refine ⟨(l⁻¹*(A (γ s) ⬝ᵥ A (γ s)))*q,?_⟩
      rw [← normal s,rad,map_neg,map_smul,triple,orth,zero_smul,zero_sub,smul_neg,neg_neg,smul_smul,tq,smul_smul]
    refine ⟨a,c,r,an,rp,?_⟩
    intro y
    exact ⟨fun ⟨s,hy⟩ => hy ▸ ⟨pl s,sph s⟩,fun h => axis_fills_circle curve an rp pl sph vel h.1 h.2⟩

/-- An original critical axis is an entire Euclidean circle exactly when the
magnetic two-jet jerk polynomial vanishes everywhere on that critical set. -/
theorem strongQS_axis_circle_iff_jerk_zero {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    (∃ a c : V, ∃ r : ℝ, a ≠ 0 ∧ 0 < r ∧ ∀ y : V,
      (y ∈ closure Ω ∧ grad ψ y = 0) ↔ a ⬝ᵥ (y-c) = 0 ∧ (y-c) ⬝ᵥ (y-c) = r) ↔
    ∀ y ∈ closure Ω, grad ψ y = 0 → axisJerk B y = 0 := by
  obtain ⟨γ,curve,hin,crit,hd⟩ := hq.flux.axis
  have mem s := subset_closure (hin (mem_range_self s))
  have zero s := (crit _ (mem s)).mpr (mem_range_self s)
  obtain ⟨_,H,_,hp,geo⟩ := strongQS_axis_geometry ho he hq
  have same (y : V) : (y ∈ closure Ω ∧ grad ψ y = 0) ↔ y ∈ range γ :=
    ⟨fun ⟨hy,zy⟩ => (crit y hy).mp zy,fun h => ⟨subset_closure (hin h),(crit y (subset_closure (hin h))).mpr h⟩⟩
  simp_rw [same]
  have core := round_iff_jerk_on_curve curve (flux_axis_tangency ho he hq.flux curve hin zero hd)
    (fun s => smoothAt_of_near he.smoothB (mem s)) (fun s => he.nonzero _ (mem s)) hp
    (fun s => (geo _ (mem s) (zero s)).2.1) (fun s => (geo _ (mem s) (zero s)).2.2.1)
    (fun s => (geo _ (mem s) (zero s)).2.2.2)
  exact core.trans ⟨fun h y hy zy => by obtain ⟨s,rfl⟩ := (same y).mp ⟨hy,zy⟩; exact h s,
    fun h s => h _ (mem s) (zero s)⟩

#print axioms strongQS_axis_circle_iff_jerk_zero
end QSR.Target
