import QSR.Release2.front_residuals.transport_weighted
import QSR.Release2.front_coordinates.label_cutoff

/-! Use the same signed flux and total-pressure tags as in the physical test region. -/
noncomputable section
namespace QSR.FrontResidual
open QSR.FrontCutoff QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth
open Set Metric Filter
open scoped Topology ContDiff Interval

def labelPhase (lam e sign s₀ l₀ l s : ℝ) := Real.exp (-lam*(sign*(s-s₀)+e*(l-l₀)^2))
def labelCut (a : ℝ) (ha : 0<a) (s₀ l₀ l s : ℝ) := tagBump a ha (s-s₀,l-l₀)

theorem tag_agrees {lam e sign s₀ l₀ l s : ℝ} {R R₀ L : Smooth} {x : V}
    (r : R x=sign*(s-s₀)) (r₀ : R₀ x=s-s₀) (p : L x=l-l₀) {a : ℝ} (ap : 0<a) :
    tagPhase lam e R L x=labelPhase lam e sign s₀ l₀ l s ∧
      cutoff R₀ L ap x=labelCut a ap s₀ l₀ l s := by
  change Real.exp (-lam*(R x+e*(L x*L x)))=_ ∧ tagBump a ap (R₀ x,L x)=_
  simp [r,r₀,p,labelPhase,labelCut,pow_two]

theorem labelCut_smooth {a : ℝ} (ap : 0<a) (s₀ l₀ l : ℝ) :
    ContDiff ℝ ∞ (labelCut a ap s₀ l₀ l) :=
  (tagBump a ap).contDiff.comp ((contDiff_id.sub contDiff_const).prodMk contDiff_const)

/-- Both flux endpoints, and independently the pressure endpoints, kill the test. -/
theorem labelCut_outer {a : ℝ} (ap : 0<a) {s₀ l₀ l s : ℝ}
    (far : 2*a≤|s-s₀| ∨ 2*a≤|l-l₀|) : labelCut a ap s₀ l₀ l s=0 := by
  apply (tagBump a ap).zero_of_le_dist
  rw [dist_zero_right, Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases far with h|h
  · exact h.trans (le_max_left ..)
  · exact h.trans (le_max_right ..)

theorem phase_deriv (lam e sign s₀ l₀ l s : ℝ) :
    HasDerivAt (labelPhase lam e sign s₀ l₀ l) ((-lam*sign)*labelPhase lam e sign s₀ l₀ l s) s := by
  convert (((((hasDerivAt_id s).sub_const s₀).const_mul sign).add_const (e*(l-l₀)^2)).const_mul (-lam)).exp using 1
  dsimp [labelPhase]; ring

/-- A compact box supplies a single nonzero slope for all pressure slices. -/
theorem compact_tag_slope {S : Set ℝ} (sc : IsCompact S) (sn : S.Nonempty)
    {L R : ℝ} (lr : L≤R) {lam : ℝ} (lp : 0<lam) (e : ℝ) {sign : ℝ} (se : sign≠0) (s₀ l₀ : ℝ) :
    ∃ k>0, ∀ l∈S, (∀ s∈Icc L R,(-lam*sign)*labelPhase lam e sign s₀ l₀ l s≤ -k) ∨
        (∀ s∈Icc L R,k≤(-lam*sign)*labelPhase lam e sign s₀ l₀ l s) := by
  let g := fun z : ℝ×ℝ => lam*|sign| *labelPhase lam e sign s₀ l₀ z.1 z.2
  have cg : Continuous g := by dsimp [g,labelPhase]; fun_prop
  obtain ⟨z,_,hmin⟩ := (sc.prod (isCompact_Icc (a:=L) (b:=R))).exists_isMinOn (sn.prod ⟨L,left_mem_Icc.mpr lr⟩) cg.continuousOn
  have pos : 0<g z := mul_pos (mul_pos lp (abs_pos.mpr se)) (Real.exp_pos _)
  refine ⟨g z,pos,fun l hl => ?_⟩
  rcases lt_or_gt_of_ne se with neg|pos
  · right
    intro s hs
    have h := hmin (show (l,s)∈S ×ˢ Icc L R from ⟨hl,hs⟩)
    simpa only [g,abs_of_neg neg,mul_neg,neg_mul] using h
  · left
    intro s hs
    have base : g z≤g (l,s) := hmin (show (l,s)∈S ×ˢ Icc L R from ⟨hl,hs⟩)
    have h := neg_le_neg base
    simpa only [g,abs_of_pos pos,neg_mul] using h

/-- On the known half, the trace vanishes. Elsewhere, any derivative of this cutoff
is zero on the open unit plateau whenever the true weight exceeds the edge value. -/
theorem commutator_low {a lam e sign s₀ l₀ l s : ℝ} (ap : 0<a) (lp : 0<lam) (ep : 0<e)
    (unit : |sign|=1) {v : ℝ} (known : sign*(s-s₀)<0 → v=0)
    (high : edgeWeight lam e a<labelPhase lam e sign s₀ l₀ l s) :
    deriv (labelCut a ap s₀ l₀ l) s*v=0 := by
  by_cases side : sign*(s-s₀)<0
  · rw [known side,mul_zero]
  have h := high_weight_core lp ep ap (cn (sign*(s-s₀))) (cn (l-l₀)) (x:=0)
    (by simpa only [tagPhase,expScale,add_val,cn_val,mul_val,square,labelPhase,pow_two] using high) (le_of_not_gt side)
  have h' : (sign*(s-s₀),l-l₀)∈ball (0:ℝ×ℝ) a := h
  have mem : (s-s₀,l-l₀)∈ball (0:ℝ×ℝ) a := by
    simpa only [mem_ball_zero_iff,Prod.norm_def,Real.norm_eq_abs,abs_mul,unit,one_mul] using h'
  have nc : Continuous (fun k : ℝ => (k-s₀,l-l₀)) := by fun_prop
  have region := nc.continuousAt.eventually (isOpen_ball.mem_nhds mem)
  have flat : labelCut a ap s₀ l₀ l =ᶠ[𝓝 s] fun _ => (1:ℝ) :=
    region.mono fun _ hx => (tagBump a ap).one_of_mem_closedBall (ball_subset_closedBall hx)
  rw [flat.deriv_eq,deriv_const,zero_mul]

#print axioms compact_tag_slope
#print axioms commutator_low
end QSR.FrontResidual

namespace QSR.FrontInvariant.PhysicalFamily
open QSR.Target QSR.LocalJet QSR.FrontCoordinates QSR.RotationVariation QSR.CircleEnergy
open QSR.FrontGreen QSR.FrontResidual Set
open scoped Interval ContDiff
variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {axis origin : V}

theorem tagged_transport_residual (f : PhysicalFamily ch axis origin) (dom : Domain Ω)
    (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {lam sign a h : ℝ} (lp : 0<lam) (e : ℝ) (se : sign≠0) (ap : 0<a)
    (hp : 0<h) (room : h<f.b/2) (size : 2*a≤h) :
    let s₀ := ψ y
    let l₀ := totalPressure p B y
    let box := Icc (l₀-h) (l₀+h)
    let χ := labelCut a ap s₀ l₀
    let φ := labelPhase lam e sign s₀ l₀
    (∀ s,χ (l₀-h) s=0 ∧ χ (l₀+h) s=0) ∧
    ∃ K≥0, ∀ l∈box, ∀ τ>0,
      let v := ((f.data l).vel zero_lt_one).val
      let U := fun i => (f.cartesianU dom eq qs l i).val
      τ^2*(∫ s in (s₀-h)..(s₀+h),weight τ (φ l) s*((χ l s)^2*energy 1 v s))≤
        K*∫ s in (s₀-h)..(s₀+h),weight τ (φ l) s*((χ l s)^2*(energy 1 v s+secondEnergy 1 U s)+deriv (χ l) s^2*energy 1 v s) := by
  intro s₀ l₀ box χ φ
  have lr (w : ℝ) : w-h≤w+h := by linarith
  have inc (w : ℝ) : Icc (w-h) (w+h)⊆around w (f.b/2) := by
    intro z hz;constructor <;> linarith [hz.1,hz.2]
  have ends (w : ℝ) : |w-h-w|=h ∧ |w+h-w|=h := by
    rw [show w-h-w= -h by ring,show w+h-w=h by ring,abs_neg,abs_of_pos hp];exact ⟨rfl,rfl⟩
  have last (l : ℝ) : χ l (s₀-h)=0 ∧ χ l (s₀+h)=0 := by
    constructor <;> apply labelCut_outer ap <;> left
    · rwa [(ends s₀).1]
    · rwa [(ends s₀).2]
  constructor
  · intro s
    exact ⟨labelCut_outer ap (.inr (by rwa [(ends l₀).1])),labelCut_outer ap (.inr (by rwa [(ends l₀).2]))⟩
  obtain ⟨K,kp,est⟩ := f.weighted_transport_residual dom eq qs isCompact_Icc (inc l₀) (lr s₀) (inc s₀)
  obtain ⟨k,hk,slope⟩ := compact_tag_slope (S:=box) isCompact_Icc ⟨l₀-h,left_mem_Icc.mpr (lr _)⟩ (lr s₀) lp e se s₀ l₀
  refine ⟨K/k^2,by positivity,fun l hl τ ht => ?_⟩
  have cont : Continuous (fun s => (-lam*sign)*labelPhase lam e sign s₀ l₀ l s) := by dsimp [labelPhase];fun_prop
  have h := est l hl ht hk (phase_deriv lam e sign s₀ l₀ l) cont (slope l hl)
    (labelCut_smooth ap s₀ l₀ l) (last l).1 (last l).2
  dsimp only at h ⊢
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hk)]
  convert h using 1; ring

#print axioms tagged_transport_residual
end QSR.FrontInvariant.PhysicalFamily
