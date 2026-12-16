import QSR.AxisStrength
import QSR.AxisCircle
import QSR.AxisGram
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Closed-axis Frenet moments in the original, possibly non-unit-speed parameter. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet Matrix Set MeasureTheory
open scoped ContDiff Interval

/-- Euclidean length for the project's Cartesian realization of three-space. -/
def cartLength (x : V) : ℝ := Real.sqrt (x ⬝ᵥ x)

def curveSpeed (γ : ℝ → V) (t : ℝ) : ℝ := cartLength (deriv γ t)

def curveTangent (γ : ℝ → V) (t : ℝ) : V := (curveSpeed γ t)⁻¹ • deriv γ t

def curveBinormal (γ : ℝ → V) (t : ℝ) : V :=
  let n := curveTangent γ t ×₃ deriv (curveTangent γ) t
  (cartLength n)⁻¹ • n

/-- The signed Frenet ratio, obtained by projecting the binormal derivative on the
    tangent derivative. Both derivatives are taken in the supplied parameter. -/
def curveTurnRatio (γ : ℝ → V) (t : ℝ) : ℝ :=
  let n := deriv (curveTangent γ) t;
  -(n ⬝ᵥ deriv (curveBinormal γ) t) / (n ⬝ᵥ n)

private theorem len_pos {x : V} (hx : x ≠ 0) : 0 < cartLength x :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (show 0 ≤ x ⬝ᵥ x from Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) (Ne.symm (dotProduct_self_eq_zero.not.mpr hx)))

private theorem unit_sq {x : V} (hx : x ≠ 0) :
    ((cartLength x)⁻¹ • x) ⬝ᵥ ((cartLength x)⁻¹ • x) = 1 := by
  have sq := Real.sq_sqrt (show 0 ≤ x ⬝ᵥ x from Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
  change cartLength x ^ 2 = x ⬝ᵥ x at sq
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← sq]
  field_simp [(len_pos hx).ne']
  ring

private theorem dot_smooth {f g : ℝ → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t => f t ⬝ᵥ g t) :=
  (dotCLM.contDiff.comp hf).clm_apply hg

private theorem cross_smooth {f g : ℝ → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t => f t ×₃ g t) :=
  (crossCLM.contDiff.comp hf).clm_apply hg

private theorem d_smooth {f : ℝ → V} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

private theorem dot_const_deriv {f g : ℝ → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {c : ℝ} (h : ∀ t, f t ⬝ᵥ g t = c) (t : ℝ) :
    f t ⬝ᵥ deriv g t + deriv f t ⬝ᵥ g t = 0 := by
  have e := (dotCLM.hasDerivAt_of_bilinear (hf.differentiable (by simp) t).hasDerivAt
    (hg.differentiable (by simp) t).hasDerivAt).deriv
  change deriv (fun x => f x ⬝ᵥ g x) t = _ at e
  rw [funext h, deriv_const] at e
  exact e.symm

private theorem parallel_factor {x y : V} (hx : x ≠ 0) (h : x ×₃ y = 0) :
    y = ((x ⬝ᵥ y)/(x ⬝ᵥ x)) • x := by
  have hi : (x ⬝ᵥ x) • y - (x ⬝ᵥ y) • x = (x ×₃ y) ×₃ x := by
    funext i
    fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  rw [h, LinearMap.map_zero₂, sub_eq_zero] at hi
  have hxx := dotProduct_self_eq_zero.not.mpr hx
  simpa [smul_smul, hxx, div_eq_inv_mul] using congrArg (fun z : V => (x ⬝ᵥ x)⁻¹ • z) hi

private theorem perp_to_pair {t f x : V} (ht : t ⬝ᵥ x = 0) (hf : f ⬝ᵥ x = 0) :
    (t ×₃ f) ×₃ x = 0 := by
  have h : (t ×₃ f) ×₃ x = (t ⬝ᵥ x) • f - (f ⬝ᵥ x) • t := by
    funext i
    fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  simp [h, ht, hf]

private theorem deriv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {L : ℝ} (hf : Function.Periodic f L) : Function.Periodic (deriv f) L := by
  intro t
  rw [← deriv_comp_add_const]
  exact congrArg (fun g : ℝ → E => deriv g t) (funext hf)

private structure FrameData (γ : ℝ → V) : Prop where
  smoothSpeed : ContDiff ℝ ∞ (curveSpeed γ)
  smoothT : ContDiff ℝ ∞ (curveTangent γ)
  smoothF : ContDiff ℝ ∞ (curveBinormal γ)
  smoothR : ContDiff ℝ ∞ (curveTurnRatio γ)
  speedPos : ∀ t, 0 < curveSpeed γ t
  velocity : ∀ t, deriv γ t = curveSpeed γ t • curveTangent γ t
  unitT : ∀ t, curveTangent γ t ⬝ᵥ curveTangent γ t = 1
  unitF : ∀ t, curveBinormal γ t ⬝ᵥ curveBinormal γ t = 1
  normalNonzero : ∀ t, deriv (curveTangent γ) t ≠ 0
  ortho : ∀ t, curveTangent γ t ⬝ᵥ curveBinormal γ t = 0
  turn : ∀ t, deriv (curveBinormal γ) t = (-curveTurnRatio γ t) • deriv (curveTangent γ) t

private theorem frame_data {γ : ℝ → V} (hγ : AxisParam γ)
    (hcurv : ∀ t, deriv γ t ×₃ deriv (deriv γ) t ≠ 0) : FrameData γ := by
  let T := curveTangent γ
  let F := curveBinormal γ
  let v := deriv γ
  let n := fun t => T t ×₃ deriv T t
  have vs : ContDiff ℝ ∞ v := d_smooth hγ.1
  have ds : ContDiff ℝ ∞ (curveSpeed γ) := (dot_smooth vs vs).sqrt fun t =>
    dotProduct_self_eq_zero.not.mpr (hγ.2.1 t)
  have sp (t : ℝ) : 0 < curveSpeed γ t := len_pos (hγ.2.1 t)
  have ts : ContDiff ℝ ∞ T := (ds.inv fun t => (sp t).ne').smul vs
  have vt (t : ℝ) : v t = curveSpeed γ t • T t := by simp [T, curveTangent, smul_smul, (sp t).ne',v]
  have tt (t : ℝ) : T t ⬝ᵥ T t = 1 := unit_sq (hγ.2.1 t)
  have td (t : ℝ) : T t ⬝ᵥ deriv T t = 0 := by
    have e := dot_const_deriv ts ts tt t
    rw [dotProduct_comm (deriv T t)] at e
    linarith
  have dn (t : ℝ) : deriv T t ≠ 0 := by
    intro zero
    have e := ((ds.differentiable (by simp) t).hasDerivAt.smul
      (ts.differentiable (by simp) t).hasDerivAt).deriv
    rw [← funext vt,zero,smul_zero,zero_add] at e
    apply hcurv t
    change v t ×₃ deriv v t = 0
    rw [e, vt, LinearMap.map_smul₂, map_smul, cross_self, smul_zero, smul_zero]
  have ns : ContDiff ℝ ∞ n := cross_smooth ts (d_smooth ts)
  have nn (t : ℝ) : n t ≠ 0 := by
    intro zero
    have e := cross_dot_cross (T t) (deriv T t) (T t) (deriv T t)
    change n t ⬝ᵥ n t = _ at e
    rw [zero,zero_dotProduct,tt,td,one_mul,zero_mul,sub_zero] at e
    exact dn t (dotProduct_self_eq_zero.mp e.symm)
  have cs : ContDiff ℝ ∞ (fun t => cartLength (n t)) := (dot_smooth ns ns).sqrt fun t =>
    dotProduct_self_eq_zero.not.mpr (nn t)
  have fs : ContDiff ℝ ∞ F := (cs.inv fun t => (len_pos (nn t)).ne').smul ns
  have ff (t : ℝ) : F t ⬝ᵥ F t = 1 := unit_sq (nn t)
  have tf (t : ℝ) : T t ⬝ᵥ F t = 0 := by
    change T t ⬝ᵥ (cartLength (n t))⁻¹ • (T t ×₃ deriv T t) = 0
    rw [dotProduct_smul,dot_self_cross,smul_zero]
  have df (t : ℝ) : F t ⬝ᵥ deriv T t = 0 := by
    rw [dotProduct_comm]
    change deriv T t ⬝ᵥ (cartLength (n t))⁻¹ • (T t ×₃ deriv T t) = 0
    rw [dotProduct_smul,dot_cross_self,smul_zero]
  have rs : ContDiff ℝ ∞ (curveTurnRatio γ) :=
    (dot_smooth (d_smooth ts) (d_smooth fs)).neg.div (dot_smooth (d_smooth ts) (d_smooth ts))
      (fun t => dotProduct_self_eq_zero.not.mpr (dn t))
  refine ⟨ds,ts,fs,rs,sp,vt,tt,ff,dn,tf,?_⟩
  intro t
  have fd : F t ⬝ᵥ deriv F t = 0 := by
    have e := dot_const_deriv fs fs ff t
    rw [dotProduct_comm (deriv F t)] at e
    linarith
  have tfd : T t ⬝ᵥ deriv F t = 0 := by
    have e := dot_const_deriv ts fs tf t
    rw [dotProduct_comm (deriv T t),df,add_zero] at e
    exact e
  let m := T t ×₃ F t
  have mn : m ≠ 0 := by
    intro hm
    have e := cross_dot_cross (T t) (F t) (T t) (F t)
    change m ⬝ᵥ m = _ at e
    simp [hm,tt,ff,tf] at e
  have e1 := parallel_factor mn (perp_to_pair (td t) (df t))
  have e2 := parallel_factor mn (perp_to_pair tfd fd)
  have parallel : deriv T t ×₃ deriv F t = 0 := by
    rw [e1,e2,LinearMap.map_smul₂,map_smul,cross_self,smul_zero,smul_zero]
  have e := parallel_factor (dn t) parallel
  simpa [curveTurnRatio,T,F,neg_div] using e

/-- Both closed-axis moment identities, computed in the given parameter. The factor
    `curveSpeed` converts its real integral to arclength. -/
def AxisTurnMoments (γ : ℝ → V) : Prop :=
  (∫ t in (0:ℝ)..(2*Real.pi), deriv (curveTurnRatio γ) t • curveTangent γ t) = 0 ∧
  ∀ o : V, (∫ t in (0:ℝ)..(2*Real.pi), curveSpeed γ t * curveTurnRatio γ t) =
    -(∫ t in (0:ℝ)..(2*Real.pi), deriv (curveTurnRatio γ) t * ((γ t-o) ⬝ᵥ curveTangent γ t))

/-- A regular embedded closed curve of nonvanishing curvature satisfies the two
    Frenet moment identities, with its frame and ratio built from the curve itself. -/
theorem closed_curve_turn_moments {γ : ℝ → V} (hγ : AxisParam γ)
    (hcurv : ∀ t, deriv γ t ×₃ deriv (deriv γ) t ≠ 0) : AxisTurnMoments γ := by
  let L := 2 * Real.pi
  let T := curveTangent γ
  let F := curveBinormal γ
  let r := curveTurnRatio γ
  let A : ℝ → V := fun t => F t + r t • T t
  have frame := frame_data hγ hcurv
  have pg : Function.Periodic γ L := fun t => (hγ.2.2 _ _).mpr ⟨1, by simp [L]⟩
  have pv := deriv_periodic pg
  have pt : Function.Periodic T L := fun t => by simp only [T, curveTangent, curveSpeed, pv t]
  have dt := deriv_periodic pt
  have pf : Function.Periodic F L := fun t => by
    change (cartLength (T (t+L) ×₃ deriv T (t+L)))⁻¹ • (T (t+L) ×₃ deriv T (t+L)) = _
    rw [pt t,dt t]
    rfl
  have pr : Function.Periodic r L := fun t => by
    change -(deriv T (t+L) ⬝ᵥ deriv F (t+L)) / (deriv T (t+L) ⬝ᵥ deriv T (t+L)) = _
    rw [dt t,deriv_periodic pf t]
    rfl
  have pa : Function.Periodic A L := fun t => by simp only [A,pf t,pr t,pt t]
  have dA (t : ℝ) : HasDerivAt A (deriv r t • T t) t := by
    have e := (frame.smoothF.differentiable (by simp) t).hasDerivAt.add
      ((frame.smoothR.differentiable (by simp) t).hasDerivAt.smul
        (frame.smoothT.differentiable (by simp) t).hasDerivAt)
    simpa only [frame.turn,neg_smul,neg_add_cancel_left] using e
  have cs := (contDiff_infty_iff_deriv.mp frame.smoothR).2.continuous
  have intv := (cs.smul frame.smoothT.continuous).intervalIntegrable (μ := volume) 0 L
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dA t) intv]
    have endA : A L = A 0 := by simpa using pa 0
    rw [endA,sub_self]
  · intro o
    let H := fun t => (γ t-o) ⬝ᵥ A t
    have ds (t : ℝ) : HasDerivAt H (curveSpeed γ t * r t + deriv r t * ((γ t-o) ⬝ᵥ T t)) t := by
      have e := dotCLM.hasDerivAt_of_bilinear ((hγ.1.differentiable (by simp) t).hasDerivAt.sub_const o) (dA t)
      change HasDerivAt H ((γ t - o) ⬝ᵥ (deriv r t • T t) + deriv γ t ⬝ᵥ (F t + r t • T t)) t at e
      have tf : curveTangent γ t ⬝ᵥ F t = 0 := frame.ortho t
      have tt : curveTangent γ t ⬝ᵥ T t = 1 := frame.unitT t
      simpa only [dotProduct_smul,smul_eq_mul,frame.velocity,smul_dotProduct,dotProduct_add,
        tf,tt,zero_add,mul_zero,zero_mul,mul_one,one_mul,add_comm,mul_comm] using e
    have i1 := (frame.smoothSpeed.continuous.mul frame.smoothR.continuous).intervalIntegrable (μ := volume) 0 L
    have sub : ContDiff ℝ ∞ (fun t => γ t - o) := hγ.1.sub contDiff_const
    have i2 := (cs.mul (dot_smooth sub frame.smoothT).continuous).intervalIntegrable (μ := volume) 0 L
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ds t) (i1.add i2)
    have eH : H L = H 0 := by
      have endg : γ L = γ 0 := by simpa using pg 0
      have enda : A L = A 0 := by simpa using pa 0
      simp only [H,endg,enda]
    rw [eH,sub_self,intervalIntegral.integral_add i1 i2] at e
    exact eq_neg_of_add_eq_zero_left e

/-- The two moments on the genuine critical axis of an original strong-QS input.
    Neither the Frenet frame, arclength parametrization, nor the moment identities
    are extra data in the hypotheses. -/
theorem strongQS_axis_turn_moments {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ γ : ℝ → V, AxisParam γ ∧ range γ ⊆ Ω ∧
      (∀ x ∈ closure Ω, grad ψ x = 0 ↔ x ∈ range γ) ∧ AxisTurnMoments γ := by
  obtain ⟨γ,hγ,hin,crit,hd⟩ := hq.flux.axis
  have hz t := (crit _ (subset_closure (hin (mem_range_self t)))).mpr (mem_range_self t)
  exact ⟨γ,hγ,hin,crit,closed_curve_turn_moments hγ (axis_curvature_nonzero hΩ hE hq hγ hin hz hd)⟩

/-- Magnitude of the arclength derivative of the unit tangent. -/
def curveCurvature (γ : ℝ → V) (t : ℝ) : ℝ := cartLength (deriv (curveTangent γ) t) / curveSpeed γ t

/-- Signed arclength derivative of the binormal projected onto minus the unit principal normal. -/
def curveTorsion (γ : ℝ → V) (t : ℝ) : ℝ :=
  let n := deriv (curveTangent γ) t;
  -(deriv (curveBinormal γ) t ⬝ᵥ ((cartLength n)⁻¹ • n)) / curveSpeed γ t

theorem curveTurnRatio_eq_torsion_div_curvature {γ : ℝ → V} (hγ : AxisParam γ)
    (hcurv : ∀ t, deriv γ t ×₃ deriv (deriv γ) t ≠ 0) (t : ℝ) :
    curveTurnRatio γ t = curveTorsion γ t / curveCurvature γ t := by
  have fr := frame_data hγ hcurv
  let n := deriv (curveTangent γ) t
  have hn : 0 < cartLength n := len_pos (fr.normalNonzero t)
  have hs := (fr.speedPos t).ne'
  have sq : cartLength n ^ 2 = n ⬝ᵥ n :=
    Real.sq_sqrt (show 0 ≤ n ⬝ᵥ n from Finset.sum_nonneg fun i _ => mul_self_nonneg (n i))
  change -(n ⬝ᵥ deriv (curveBinormal γ) t) / (n ⬝ᵥ n) =
    (-(deriv (curveBinormal γ) t ⬝ᵥ ((cartLength n)⁻¹ • n)) / curveSpeed γ t) / (cartLength n / curveSpeed γ t)
  rw [dotProduct_smul,smul_eq_mul,dotProduct_comm (deriv (curveBinormal γ) t),← sq]
  field_simp [hn.ne',hs]
  ring

/-- A closed curve with constant torsion/curvature ratio has zero ratio and lies in
    a single real plane. The normal is its binormal at the original parameter zero. -/
theorem closed_curve_constant_ratio_planar {γ : ℝ → V} (hγ : AxisParam γ)
    (hcurv : ∀ t, deriv γ t ×₃ deriv (deriv γ) t ≠ 0) {c : ℝ}
    (hc : ∀ t, curveTurnRatio γ t = c) : c = 0 ∧ curveBinormal γ 0 ≠ 0 ∧
      ∀ t, curveBinormal γ 0 ⬝ᵥ γ t = curveBinormal γ 0 ⬝ᵥ γ 0 := by
  have fr := frame_data hγ hcurv
  have eqn := (closed_curve_turn_moments hγ hcurv).2 0
  rw [funext hc] at eqn
  simp only [deriv_const,zero_mul,intervalIntegral.integral_zero,neg_zero,
    intervalIntegral.integral_mul_const] at eqn
  have pos := intervalIntegral.intervalIntegral_pos_of_pos
    (fr.smoothSpeed.continuous.intervalIntegrable (μ := volume) 0 (2*Real.pi))
    fr.speedPos (mul_pos (by norm_num) Real.pi_pos)
  have cz : c = 0 := (mul_eq_zero.mp eqn).resolve_left pos.ne'
  have Fconst (t : ℝ) : curveBinormal γ t = curveBinormal γ 0 :=
    is_const_of_deriv_eq_zero (fr.smoothF.differentiable (by simp))
      (fun s => by rw [fr.turn,hc,cz,neg_zero,zero_smul]) t 0
  have Fn : curveBinormal γ 0 ≠ 0 := by
    intro h
    have e := fr.unitF 0
    rw [h,zero_dotProduct] at e
    norm_num at e
  refine ⟨cz,Fn,?_⟩
  let height := fun t => curveBinormal γ 0 ⬝ᵥ γ t
  have dheight (t : ℝ) : HasDerivAt height 0 t := by
    have e := (dotCLM (curveBinormal γ 0)).hasFDerivAt.comp_hasDerivAt t
      (hγ.1.differentiable (by simp) t).hasDerivAt
    change HasDerivAt height (curveBinormal γ 0 ⬝ᵥ deriv γ t) t at e
    rw [fr.velocity,dotProduct_smul,← Fconst t,dotProduct_comm,fr.ortho,smul_zero] at e
    exact e
  exact fun t => is_const_of_deriv_eq_zero (fun s => (dheight s).differentiableAt)
    (fun s => (dheight s).deriv) t 0

/-- The constant-ratio alternative on the true critical set in the original physical domain. -/
theorem strongQS_axis_constant_ratio_planar {Ω : Set V} {B u : Field} {p ψ : Scalar} {γ : ℝ → V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hγ : AxisParam γ) (hin : range γ ⊆ Ω)
    (crit : ∀ x ∈ closure Ω, grad ψ x = 0 ↔ x ∈ range γ)
    (hd : ∀ t, NormalDefinite ψ (γ t) (deriv γ t)) {c : ℝ}
    (hc : ∀ t, curveTorsion γ t / curveCurvature γ t = c) :
    c = 0 ∧ ∃ a : V, a ≠ 0 ∧ ∀ x ∈ closure Ω, grad ψ x = 0 → a ⬝ᵥ x = a ⬝ᵥ γ 0 := by
  have hz t := (crit _ (subset_closure (hin (mem_range_self t)))).mpr (mem_range_self t)
  have hcurv := axis_curvature_nonzero hΩ hE hq hγ hin hz hd
  obtain ⟨cz,an,all⟩ := closed_curve_constant_ratio_planar hγ hcurv (fun t =>
    (curveTurnRatio_eq_torsion_div_curvature hγ hcurv t).trans (hc t))
  refine ⟨cz,curveBinormal γ 0,an,?_⟩
  intro x hx hz
  obtain ⟨t,rfl⟩ := (crit _ hx).mp hz
  exact all t

/-- An original input has either a planar critical axis with identically zero torsion,
    or two points of the axis with different signed torsion/curvature ratios. -/
theorem strongQS_axis_lancret_alternative {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ γ : ℝ → V, AxisParam γ ∧ range γ ⊆ Ω ∧
      (∀ x ∈ closure Ω, grad ψ x = 0 ↔ x ∈ range γ) ∧ AxisTurnMoments γ ∧
      ((∃ a : V, a ≠ 0 ∧ (∀ t, curveTorsion γ t = 0) ∧
        ∀ x ∈ closure Ω, grad ψ x = 0 → a ⬝ᵥ x = a ⬝ᵥ γ 0) ∨
       ∃ s t, curveTorsion γ s / curveCurvature γ s ≠ curveTorsion γ t / curveCurvature γ t) := by
  obtain ⟨γ,hγ,hin,crit,hd⟩ := hq.flux.axis
  have hz t := (crit _ (subset_closure (hin (mem_range_self t)))).mpr (mem_range_self t)
  have cv := axis_curvature_nonzero hΩ hE hq hγ hin hz hd
  refine ⟨γ,hγ,hin,crit,closed_curve_turn_moments hγ cv,?_⟩
  by_cases h : ∀ t, curveTorsion γ t / curveCurvature γ t = curveTorsion γ 0 / curveCurvature γ 0
  · obtain ⟨hc,a,ha,plane⟩ := strongQS_axis_constant_ratio_planar hΩ hE hq hγ hin crit hd h
    have fr := frame_data hγ cv
    refine Or.inl ⟨a,ha,?_,plane⟩
    intro t
    have hk : 0 < curveCurvature γ t := div_pos (len_pos (fr.normalNonzero t)) (fr.speedPos t)
    exact (div_eq_zero_iff.mp ((h t).trans hc)).resolve_right hk.ne'
  · push_neg at h
    obtain ⟨t,h⟩ := h
    exact Or.inr ⟨t,0,h⟩

/-- A fixed plane forces the signed Frenet torsion to vanish, in the
    original regular parameter of the magnetic axis. -/
theorem plane_axis_torsion_zero {γ : ℝ → V} (hγ : AxisParam γ)
    (hcurv : ∀ t, deriv γ t ×₃ deriv (deriv γ) t ≠ 0)
    {a : V} (ha : a ≠ 0) {d : ℝ} (plane : ∀ t, a ⬝ᵥ γ t = d) (t : ℝ) :
    curveTorsion γ t = 0 := by
  have fr := frame_data hγ hcurv
  have perpendicular {v : ℝ → V} (smooth : ContDiff ℝ ∞ v) {b : ℝ}
      (flat : ∀ s, a ⬝ᵥ v s = b) (s : ℝ) : a ⬝ᵥ deriv v s = 0 := by
    have eqn := ((dotCLM a).hasFDerivAt.comp_hasDerivAt s
      (smooth.differentiable (by simp) s).hasDerivAt).deriv
    change deriv (fun z => a ⬝ᵥ v z) s = a ⬝ᵥ deriv v s at eqn
    rw [funext flat, deriv_const] at eqn
    exact eqn.symm
  have tang (s : ℝ) : a ⬝ᵥ curveTangent γ s = 0 := by
    simp [curveTangent, dotProduct_smul, perpendicular hγ.1 plane s]
  have normal := perpendicular fr.smoothT tang
  let f := fun s => (a ⬝ᵥ curveBinormal γ s) / (a ⬝ᵥ a)
  have eqF (s : ℝ) : curveBinormal γ s = f s • a := by
    apply parallel_factor ha
    have col := perp_to_pair ((dotProduct_comm _ _).trans (tang s))
      ((dotProduct_comm _ _).trans (normal s))
    unfold curveBinormal
    rw [LinearMap.map_smul, ← cross_anticomm (curveTangent γ s ×₃ deriv (curveTangent γ) s) a, col, neg_zero, smul_zero]
  have hf : DifferentiableAt ℝ f t :=
    (((dotCLM a).differentiableAt.comp t
      (fr.smoothF.differentiable (by simp) t)).div_const _)
  have rate := (hf.hasDerivAt.smul_const a).deriv
  change deriv (fun s => f s • a) t = deriv f t • a at rate
  rw [← funext eqF] at rate
  simp [curveTorsion, rate, smul_dotProduct, dotProduct_smul, normal t]

/-- A realized nonzero torsion at one point rules out all output fluxes and
    generators in the conjecture. The input curve only needs to be a regular
    positive-curvature curve of critical points in the domain. -/
theorem axis_torsion_point_refutes_ConjectureA {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {γ : ℝ → V} (hγ : AxisParam γ) (hin : range γ ⊆ Ω)
    (hz : ∀ s, grad ψ (γ s) = 0) (hd : ∀ s, NormalDefinite ψ (γ s) (deriv γ s))
    {t : ℝ} (nonzero : curveTorsion γ t ≠ 0) : ¬ConjectureA := by
  intro claim
  obtain ⟨χ,U,out,kill⟩ := claim Ω B p hΩ hE ⟨ψ,u,hq⟩
  obtain ⟨a,_,d,_,ha,axis⟩ := killing_output_axis_plane_sphere hΩ hE hq out kill
  exact nonzero (plane_axis_torsion_zero hγ (axis_curvature_nonzero hΩ hE hq hγ hin hz hd) ha
    (fun s => (axis _ (subset_closure (hin (mem_range_self s))) (hz s)).1) t)

theorem axis_param_normal_definite {Ω : Set V} {B : Field} {p ψ : Scalar}
    (flux : Flux Ω B p ψ) {γ : ℝ → V} (hγ : AxisParam γ) (hin : range γ ⊆ Ω)
    (hz : ∀ t, grad ψ (γ t) = 0) : ∀ t, NormalDefinite ψ (γ t) (deriv γ t) := by
  obtain ⟨η,hη,hinη,critη,hdη⟩ := flux.axis
  have hzη s := (critη _ (subset_closure (hinη (mem_range_self s)))).mpr (mem_range_self s)
  intro t
  have hx := subset_closure (hin (mem_range_self t))
  obtain ⟨s,hs⟩ := (critη _ hx).mp (hz t)
  have htwo : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hψ := (smoothAt_of_near flux.smoothFlux hx).of_le htwo
  have hψ' : ContDiffAt ℝ 2 ψ (η s) := hs ▸ hψ
  have ht := QSR.Rotation.critical_tangent_kernel hγ hψ hz
  have hs' := QSR.Rotation.critical_tangent_kernel hη hψ' hzη
  rw [← hs] at ht ⊢
  obtain ⟨c,hc⟩ := QSR.AxisHessian.kernel_parallel_tangent (hη.2.1 s) hs' (hdη s) ht
  have hcn : c ≠ 0 := by
    rintro rfl
    exact hγ.2.1 t (by simpa using hc)
  have orth (v : V) (hv : deriv γ t ⬝ᵥ v = 0) : deriv η s ⬝ᵥ v = 0 := by
    rwa [hc, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hcn] at hv
  rcases hdη s with h | h
  · exact Or.inl fun v hv hperp => h v hv (orth v hperp)
  · exact Or.inr fun v hv hperp => h v hv (orth v hperp)

/-- For any regular periodic parametrization of the full critical axis of an input,
    planarity of that physical set is equivalent to vanishing signed Frenet torsion.
    The normal Hessian condition transfers from the witness supplied by the flux. -/
theorem strongQS_critical_axis_planar_iff_torsion_zero {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {γ : ℝ → V} (hγ : AxisParam γ) (hin : range γ ⊆ Ω)
    (crit : ∀ x ∈ closure Ω, grad ψ x = 0 ↔ x ∈ range γ) :
    (∃ (a : V) (d : ℝ), a ≠ 0 ∧ ∀ x ∈ closure Ω, grad ψ x = 0 → a ⬝ᵥ x = d) ↔
      ∀ t, curveTorsion γ t = 0 := by
  have hz t := (crit _ (subset_closure (hin (mem_range_self t)))).mpr (mem_range_self t)
  have hd := axis_param_normal_definite hq.flux hγ hin hz
  constructor
  · rintro ⟨a,d,ha,plane⟩
    exact plane_axis_torsion_zero hγ (axis_curvature_nonzero hΩ hE hq hγ hin hz hd) ha
      (fun t => plane _ (subset_closure (hin (mem_range_self t))) (hz t))
  · intro torsion
    obtain ⟨_,a,ha,plane⟩ := strongQS_axis_constant_ratio_planar hΩ hE hq hγ hin crit hd
      (c := 0) (fun t => by rw [torsion t, zero_div])
    exact ⟨a,a ⬝ᵥ γ 0,ha,plane⟩

open QSR.FluxTransport

private theorem magnetic_axis_frame {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {γ : ℝ → V} (hγ : AxisParam γ) (hin : range γ ⊆ Ω) (hz : ∀ t, grad ψ (γ t) = 0)
    (hd : ∀ t, NormalDefinite ψ (γ t) (deriv γ t)) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ t, B (γ t) = c • curveTangent γ t) ∧
      (∀ t, strength B (γ t) = c*c) ∧
      ∀ t, deriv (curveTangent γ) t =
        (curveSpeed γ t / (2*(c*c))) • grad (strength B) (γ t) := by
  have fr := frame_data hγ (axis_curvature_nonzero hΩ hE hq hγ hin hz hd)
  have hx t := hin (mem_range_self t)
  have sm t := smoothAt_of_near hE.smoothB (subset_closure (hx t))
  have dt t := (hγ.1.differentiable (by simp) t).hasDerivAt
  have db t := ((sm t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dt t)
  let m := fun t => B (γ t) ⬝ᵥ curveTangent γ t
  have scale (t : ℝ) : B (γ t) = m t • curveTangent γ t := by
    obtain ⟨b,hb⟩ := flux_axis_tangency hΩ hE hq.flux hγ hin hz hd t
    simp [m, hb, fr.velocity t, smul_dotProduct, fr.unitT t, smul_smul]
  have square (t : ℝ) : strength B (γ t) = m t * m t := by
    change B (γ t) ⬝ᵥ B (γ t) = _
    rw [scale t, smul_dotProduct, dotProduct_smul, fr.unitT, smul_eq_mul, smul_eq_mul, mul_one]
  have nz (t : ℝ) : m t ≠ 0 := by
    intro h
    exact hE.nonzero _ (subset_closure (hx t)) (by simpa [h] using scale t)
  have md (t : ℝ) : DifferentiableAt ℝ m t :=
    (dotCLM.hasDerivAt_of_bilinear (db t) (fr.smoothT.differentiable (by simp) t).hasDerivAt).differentiableAt
  obtain ⟨_,_,_,same⟩ := axis_generator_and_strength hΩ hE hq hγ hin hz hd
  have fixed : (fun t => m t * m t) = fun _ => strength B (γ 0) :=
    funext fun t => (square t).symm.trans (same t 0)
  have constant (t : ℝ) : deriv m t = 0 := by
    have e := ((md t).hasDerivAt.mul (md t).hasDerivAt).deriv
    change deriv (fun s => m s * m s) t = _ at e
    rw [fixed, deriv_const] at e
    apply (mul_eq_zero.mp (show m t * deriv m t = 0 by linarith only [e])).resolve_left (nz t)
  have eqm (t : ℝ) := is_const_of_deriv_eq_zero md constant t 0
  let c := m 0
  have cn : c ≠ 0 := nz 0
  have rep (t : ℝ) : B (γ t) = c • curveTangent γ t := by simpa only [eqm t] using scale t
  refine ⟨c,cn,rep,fun t => by simpa only [eqm t] using square t,?_⟩
  intro t
  have vel : deriv γ t = (curveSpeed γ t / c) • B (γ t) := by
    rw [fr.velocity, rep, smul_smul, div_mul_cancel₀ _ (nz 0)]
  have rate := ((fr.smoothT.differentiable (by simp) t).hasDerivAt.const_smul c).deriv
  change deriv (fun s => c • curveTangent γ s) t = _ at rate
  have identity : (fun s => c • curveTangent γ s) = B ∘ γ := (funext rep).symm
  rw [identity, (db t).deriv, vel, map_smul, axis_acceleration hΩ hE hq.flux (hx t) (hz t)] at rate
  have result := congrArg (fun v : V => c⁻¹ • v) rate.symm
  simp only [smul_smul, inv_mul_cancel₀ cn, one_smul] at result
  rw [result]
  apply congrArg (fun z : ℝ => z • grad (strength B) (γ t))
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

private theorem length_pos_smul {q : ℝ} (hq : 0 < q) (v : V) :
    cartLength (q • v) = q * cartLength v := by
  unfold cartLength
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq.le]

/-- The two Frenet invariants at every point of the physical axis, evaluated from
    the original magnetic field and its Cartesian derivatives through order two.
    The signed torsion formula also applies if the parameter runs against the field. -/
theorem strongQS_axis_frenet_from_field {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {γ : ℝ → V} (hγ : AxisParam γ) (hin : range γ ⊆ Ω)
    (crit : ∀ x ∈ closure Ω, grad ψ x = 0 ↔ x ∈ range γ) (t : ℝ) :
    let h := strength B
    let x := γ t
    let g := grad h x
    curveCurvature γ t = cartLength g / (2*h x) ∧
      curveTorsion γ t = ((B x ×₃ g) ⬝ᵥ fderiv ℝ (grad h) x (B x)) / (h x * (g ⬝ᵥ g)) := by
  let T := curveTangent γ
  let F := curveBinormal γ
  let g := fun s => grad (strength B) (γ s)
  have hz s := (crit _ (subset_closure (hin (mem_range_self s)))).mpr (mem_range_self s)
  have hd := axis_param_normal_definite hq.flux hγ hin hz
  have fr := frame_data hγ (axis_curvature_nonzero hΩ hE hq hγ hin hz hd)
  obtain ⟨c,cn,rep,H,normal⟩ := magnetic_axis_frame hΩ hE hq hγ hin hz hd
  let q := fun s => curveSpeed γ s / (2*(c*c))
  have qp (s : ℝ) : 0 < q s := div_pos (fr.speedPos s) (mul_pos (by norm_num) (mul_self_pos.mpr cn))
  have n (s : ℝ) : deriv T s = q s • g s := normal s
  have gn (s : ℝ) : g s ≠ 0 := by
    intro e
    exact fr.normalNonzero s (by simpa [e] using n s)
  have orth (s : ℝ) : T s ⬝ᵥ g s = 0 := by
    have o := dot_const_deriv fr.smoothT fr.smoothT fr.unitT s
    change T s ⬝ᵥ deriv T s + deriv T s ⬝ᵥ T s = 0 at o
    rw [dotProduct_comm (deriv T s), n, dotProduct_smul, smul_eq_mul] at o
    apply (mul_eq_zero.mp (show q s * (T s ⬝ᵥ g s) = 0 by linarith only [o])).resolve_left (qp s).ne'
  have length_cross (s : ℝ) : cartLength (T s ×₃ g s) = cartLength (g s) := by
    unfold cartLength
    rw [cross_dot_cross, fr.unitT, orth, one_mul, zero_mul, sub_zero]
  have binormal (s : ℝ) : F s = (cartLength (g s))⁻¹ • (T s ×₃ g s) := by
    change (cartLength (T s ×₃ deriv T s))⁻¹ • (T s ×₃ deriv T s) = _
    rw [n, map_smul, length_pos_smul (qp s), length_cross, smul_smul,
      _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ (qp s).ne', mul_one]
  change curveCurvature γ t = cartLength (g t) / (2 * strength B (γ t)) ∧
    curveTorsion γ t = ((B (γ t) ×₃ g t) ⬝ᵥ _) / (strength B (γ t) * (g t ⬝ᵥ g t))
  constructor
  · change cartLength (deriv T t) / curveSpeed γ t = _
    rw [n, length_pos_smul (qp t), H]
    dsimp only [q]
    field_simp [(fr.speedPos t).ne', cn]
    ring
  · have velocity : deriv γ t = (curveSpeed γ t / c) • B (γ t) := by
      rw [fr.velocity, rep, smul_smul, div_mul_cancel₀ _ cn]
    have hb := smoothAt_of_near hE.smoothB (subset_closure (hin (mem_range_self t)))
    have hs : ContDiffAt ℝ ∞ (strength B) (γ t) :=
      (dotCLM.contDiff.contDiffAt.comp _ hb).clm_apply hb
    have dg : DifferentiableAt ℝ (grad (strength B)) (γ t) :=
      coordGradient.differentiableAt.comp _ ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    have chain := dg.hasFDerivAt.comp_hasDerivAt t (hγ.1.differentiable (by simp) t).hasDerivAt
    rw [velocity, map_smul] at chain
    let J := fderiv ℝ (grad (strength B)) (γ t) (B (γ t))
    have perp (s : ℝ) : F s ⬝ᵥ g s = 0 := by
      rw [binormal, smul_dotProduct, dotProduct_comm (T s ×₃ g s), dot_cross_self, smul_zero]
    have prod := (dotCLM.hasDerivAt_of_bilinear
      (fr.smoothF.differentiable (by simp) t).hasDerivAt chain).deriv
    change deriv (fun s => F s ⬝ᵥ g s) t = F t ⬝ᵥ ((curveSpeed γ t / c) • J) + deriv F t ⬝ᵥ g t at prod
    rw [funext perp, deriv_const, dotProduct_smul, smul_eq_mul] at prod
    have fd : deriv F t ⬝ᵥ g t = -((curveSpeed γ t / c) * (F t ⬝ᵥ J)) := by linarith only [prod]
    have sqg : cartLength (g t) ^ 2 = g t ⬝ᵥ g t :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (g t i))
    change -(deriv F t ⬝ᵥ ((cartLength (deriv T t))⁻¹ • deriv T t)) / curveSpeed γ t =
      ((B (γ t) ×₃ g t) ⬝ᵥ J) / (strength B (γ t) * (g t ⬝ᵥ g t))
    rw [n, length_pos_smul (qp t), smul_smul, _root_.mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (qp t).ne', mul_one, dotProduct_smul, smul_eq_mul, fd,
      binormal, smul_dotProduct, smul_eq_mul, H, rep, LinearMap.map_smul₂,
      smul_dotProduct, smul_eq_mul, ← sqg]
    field_simp [(fr.speedPos t).ne', cn, (len_pos (gn t)).ne']
    ring

/-- Planarity of the full critical set is detected by one scalar built from the
    magnetic field. No parametrization or generator is needed in the test. -/
theorem strongQS_critical_axis_planar_iff_field_triple_zero
    {Ω : Set V} {B u : Field} {p ψ : Scalar} (hΩ : Domain Ω) (hE : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) :
    (∃ (a : V) (d : ℝ), a ≠ 0 ∧ ∀ x ∈ closure Ω, grad ψ x = 0 → a ⬝ᵥ x = d) ↔
      ∀ x ∈ closure Ω, grad ψ x = 0 →
        (B x ×₃ grad (strength B) x) ⬝ᵥ fderiv ℝ (grad (strength B)) x (B x) = 0 := by
  obtain ⟨γ,hγ,hin,crit,hd⟩ := hq.flux.axis
  have hz s := (crit _ (subset_closure (hin (mem_range_self s)))).mpr (mem_range_self s)
  rw [strongQS_critical_axis_planar_iff_torsion_zero hΩ hE hq hγ hin crit]
  constructor
  · intro flat x hx zero
    obtain ⟨s,rfl⟩ := (crit x hx).mp zero
    have g : grad (strength B) (γ s) ≠ 0 := by
      intro vanish
      apply (axis_acceleration_normal_nonzero hΩ hE hq hγ hin hz hd s).2
      rw [axis_acceleration hΩ hE hq.flux (hin (mem_range_self s)) zero, vanish, smul_zero]
    have den : strength B (γ s) * (grad (strength B) (γ s) ⬝ᵥ grad (strength B) (γ s)) ≠ 0 :=
      mul_ne_zero (dotProduct_self_eq_zero.not.mpr (hE.nonzero _ hx)) (dotProduct_self_eq_zero.not.mpr g)
    exact (div_eq_zero_iff.mp (((strongQS_axis_frenet_from_field hΩ hE hq hγ hin crit s).2).symm.trans
      (flat s))).resolve_right den
  · intro triple s
    rw [(strongQS_axis_frenet_from_field hΩ hE hq hγ hin crit s).2,
      triple _ (subset_closure (hin (mem_range_self s))) (hz s), zero_div]

/-- A nonzero magnetic triple at a field-detected axis point of one realized input
    refutes the original existential-output conjecture. All point tests use B alone. -/
theorem magnetic_axis_twist_refutes_ConjectureA {Ω : Set V} {B : Field} {p : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (realized : ∃ ψ u, StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ closure Ω)
    (mark : QSR.VacuumRank.delta B x ≠ 0 ∧ alongB B x = 0 ∧ QSR.VacuumRank.secondAlong B x = 0)
    (twist : (B x ×₃ grad (strength B) x) ⬝ᵥ fderiv ℝ (grad (strength B)) x (B x) ≠ 0) :
    ¬ConjectureA := by
  intro claim
  obtain ⟨χ,U,out,kill⟩ := claim Ω B p hΩ hE realized
  obtain ⟨ψ,u,hq⟩ := realized
  obtain ⟨a,_,d,_,ha,plane⟩ := killing_output_axis_plane_sphere hΩ hE hq out kill
  exact twist ((strongQS_critical_axis_planar_iff_field_triple_zero hΩ hE hq).mp
    ⟨a,d,ha,fun y hy hz => (plane y hy hz).1⟩ x hx ((strongQS_intrinsic_axis hΩ hE hq hx).mpr mark))

/-- With the actual axis parameter oriented along B at the mark, the normalized
    strength gradient and its magnetic cross product are respectively the Frenet
    principal normal and binormal. The speed of the parameter is arbitrary. -/
theorem strongQS_axis_normal_frame_from_field {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {γ : ℝ → V} (hγ : AxisParam γ) (hin : range γ ⊆ Ω)
    (crit : ∀ x ∈ closure Ω, grad ψ x = 0 ↔ x ∈ range γ) (t : ℝ)
    (forward : 0 < B (γ t) ⬝ᵥ deriv γ t) :
    let g := grad (strength B) (γ t)
    let n := deriv (curveTangent γ) t
    (cartLength n)⁻¹ • n = (cartLength g)⁻¹ • g ∧
      curveBinormal γ t = (cartLength (B (γ t)) * cartLength g)⁻¹ • (B (γ t) ×₃ g) := by
  let T := curveTangent γ
  let g := grad (strength B) (γ t)
  have hz s := (crit _ (subset_closure (hin (mem_range_self s)))).mpr (mem_range_self s)
  have hd := axis_param_normal_definite hq.flux hγ hin hz
  have fr := frame_data hγ (axis_curvature_nonzero hΩ hE hq hγ hin hz hd)
  obtain ⟨c,cn,rep,_,normal⟩ := magnetic_axis_frame hΩ hE hq hγ hin hz hd
  rw [rep t, fr.velocity, smul_dotProduct, dotProduct_smul, fr.unitT,
    smul_eq_mul, smul_eq_mul, mul_one] at forward
  have cp := pos_of_mul_pos_left forward (fr.speedPos t).le
  let q := curveSpeed γ t / (2*(c*c))
  have qp : 0 < q := div_pos (fr.speedPos t) (mul_pos (by norm_num) (mul_self_pos.mpr cn))
  have n : deriv T t = q • g := normal t
  have ortho : T t ⬝ᵥ g = 0 := by
    have o := dot_const_deriv fr.smoothT fr.smoothT fr.unitT t
    change T t ⬝ᵥ deriv T t + deriv T t ⬝ᵥ T t = 0 at o
    rw [dotProduct_comm (deriv T t), n, dotProduct_smul, smul_eq_mul] at o
    exact (mul_eq_zero.mp (show q * (T t ⬝ᵥ g) = 0 by linarith only [o])).resolve_left qp.ne'
  have length_cross : cartLength (T t ×₃ g) = cartLength g := by
    unfold cartLength
    rw [cross_dot_cross, fr.unitT, ortho, one_mul, zero_mul, sub_zero]
  have length_b : cartLength (B (γ t)) = c := by
    rw [rep t, length_pos_smul cp]
    simp [cartLength,fr.unitT]
  change (cartLength (deriv T t))⁻¹ • deriv T t = (cartLength g)⁻¹ • g ∧
    (cartLength (T t ×₃ deriv T t))⁻¹ • (T t ×₃ deriv T t) = _
  constructor
  · rw [n, length_pos_smul qp, smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ qp.ne', mul_one]
  · change (cartLength (T t ×₃ deriv T t))⁻¹ • (T t ×₃ deriv T t) =
      (cartLength (B (γ t)) * cartLength g)⁻¹ • (B (γ t) ×₃ g)
    rw [n, map_smul, length_pos_smul qp, length_cross, smul_smul, _root_.mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ qp.ne', mul_one, length_b, rep t, LinearMap.map_smul₂, smul_smul,
      _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ cn, mul_one]

/-- Normalized shear in the first-order section with columns
    κ⁻¹ N + κ S F and κ F, oriented by the magnetic field. -/
def magneticAxisShear (B : Field) (x : V) : ℝ :=
  let g := grad (strength B) x
  let k := cartLength g / (2 * strength B x);
  -(cartLength (B x) * (g ⬝ᵥ grad (alongB B) x)) / (k^2 * QSR.VacuumRank.delta B x)

/-- The physical field determines the unique shear making the two normalized label
    directions orthogonal for the flux Hessian. Both measured quotients have
    nonzero denominators, for either sign of the input flux. -/
theorem strongQS_axis_shear_from_field {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ closure Ω) (hz : grad ψ x = 0) :
    let g := grad (strength B) x
    let k := cartLength g / (2 * strength B x)
    let N := (cartLength g)⁻¹ • g
    let F := (cartLength (B x) * cartLength g)⁻¹ • (B x ×₃ g)
    let H := fun v w : V => fderiv ℝ (grad ψ) x v ⬝ᵥ w
    let d := fderiv ℝ (alongB B) x
    0 < k ∧ k^2 * QSR.VacuumRank.delta B x ≠ 0 ∧ k^2 * d F ≠ 0 ∧ k^2 * H F F ≠ 0 ∧
      magneticAxisShear B x = -(d N) / (k^2 * d F) ∧
      magneticAxisShear B x = -(H N F) / (k^2 * H F F) ∧
      ∀ s : ℝ, H (k⁻¹ • N + (k*s) • F) (k • F) = 0 ↔ s = magneticAxisShear B x := by
  let g := grad (strength B) x
  let j := grad (alongB B) x
  let k := cartLength g / (2 * strength B x)
  let N := (cartLength g)⁻¹ • g
  let F := (cartLength (B x) * cartLength g)⁻¹ • (B x ×₃ g)
  let H := fun v w : V => fderiv ℝ (grad ψ) x v ⬝ᵥ w
  let d := fderiv ℝ (alongB B) x
  let D := QSR.VacuumRank.delta B x
  let C := B x ⬝ᵥ u x
  obtain ⟨_,_,hin,crit,_⟩ := hq.flux.axis
  have inside := hin ((crit x hx).mp hz)
  have Dn : D ≠ 0 := strongQS_axis_rank hΩ hE hq hx hz
  have Cn : C ≠ 0 := (QSR.GermFlux.axis_observations hΩ hE hq inside hz).2.2
  have cross : (B x ×₃ g) ⬝ᵥ j = D := by
    rw [dotProduct_comm]
    exact triple_product_permutation _ _ _
  have lg : 0 < cartLength g := len_pos (fun h => Dn (by simpa [h] using cross.symm))
  have lb := len_pos (hE.nonzero _ hx)
  have hs : 0 < strength B x := Real.sqrt_pos.mp lb
  have kp : 0 < k := div_pos lg (mul_pos (by norm_num) hs)
  have fj : d F = (cartLength (B x) * cartLength g)⁻¹ * D := by
    rw [show d F = F ⬝ᵥ j from (eval_grad _ _ _).symm]
    simp only [F, smul_dotProduct, smul_eq_mul, cross]
  have nj : d N = (cartLength g)⁻¹ * (g ⬝ᵥ j) := by
    rw [show d N = N ⬝ᵥ j from (eval_grad _ _ _).symm]
    simp only [N,smul_dotProduct,smul_eq_mul]
  have fnz : d F ≠ 0 := fj ▸ mul_ne_zero (inv_ne_zero (mul_ne_zero lb.ne' lg.ne')) Dn
  have perp : g ⬝ᵥ F = 0 := by simp only [F, dotProduct_smul, dot_cross_self, smul_zero]
  have row (v : V) : D * H v F = -(C * d v * d F) := by
    have eqn := congrArg (fun z : V => z ⬝ᵥ F) (QSR.GermFlux.axis_flux_hessian hΩ hE hq inside hz v)
    simp only [sub_dotProduct, smul_dotProduct,smul_eq_mul] at eqn
    change D * H v F = C * (_ * (g ⬝ᵥ F) - d v * (j ⬝ᵥ F)) at eqn
    rw [perp,dotProduct_comm j, eval_grad] at eqn
    linear_combination eqn
  have hff : H F F ≠ 0 := by
    intro flat
    have eqn := row F
    rw [flat, mul_zero, zero_eq_neg] at eqn
    exact mul_ne_zero (mul_ne_zero Cn fnz) fnz eqn
  have fromDerivative : magneticAxisShear B x = -(d N) / (k^2 * d F) := by
    change -(cartLength (B x) * (g ⬝ᵥ j)) / (k^2 * D) = _
    rw [fj,nj]
    field_simp [lg.ne', lb.ne', Dn, kp.ne']
    ring
  have fromHessian : magneticAxisShear B x = -(H N F) / (k^2 * H F F) := by
    rw [fromDerivative, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 kp.ne') fnz)
      (mul_ne_zero (pow_ne_zero 2 kp.ne') hff)]
    apply mul_left_cancel₀ Dn
    linear_combination k^2 * (d F) * row N - k^2 * (d N) * row F
  refine ⟨kp,mul_ne_zero (pow_ne_zero 2 kp.ne') Dn,mul_ne_zero (pow_ne_zero 2 kp.ne') fnz,
    mul_ne_zero (pow_ne_zero 2 kp.ne') hff,fromDerivative,fromHessian,?_⟩
  intro s
  change fderiv ℝ (grad ψ) x (k⁻¹ • N + (k*s) • F) ⬝ᵥ k • F = 0 ↔ _
  simp only [map_add, map_smul, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  change k*(k⁻¹ * H N F + k*s*H F F) = 0 ↔ _
  rw [fromHessian, eq_div_iff (mul_ne_zero (pow_ne_zero 2 kp.ne') hff)]
  field_simp [kp.ne']
  constructor <;> intro eqn <;> linear_combination eqn

/-- The full normalized flux Hessian in the triangular label basis is diagonal.
    Its two coefficients, including their product, come from one set of magnetic
    invariants shared by all points of the original critical axis. -/
theorem strongQS_axis_quadratic_profiles {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ h D η : ℝ, 0 < h ∧ D ≠ 0 ∧ η < 0 ∧
      (-D / (4*h^3)) * (4*h^2*η / D) = -η / h ∧
      ∀ x ∈ closure Ω, grad ψ x = 0 →
        strength B x = h ∧ QSR.VacuumRank.delta B x = D ∧
        fderiv ℝ (QSR.VacuumRank.secondAlong B) x = η • fderiv ℝ (strength B) x ∧
        let g := grad (strength B) x
        let k := cartLength g / (2*h)
        let N := (cartLength g)⁻¹ • g
        let F := (cartLength (B x) * cartLength g)⁻¹ • (B x ×₃ g)
        let eX := k⁻¹ • N + (k * magneticAxisShear B x) • F
        let eY := k • F
        ∀ X Y : ℝ, let v := X • eX + Y • eY
          (fderiv ℝ (grad ψ) x v ⬝ᵥ v) / (B x ⬝ᵥ u x) =
            (4*h^2*η / D)*X^2 + (-D / (4*h^3))*Y^2 := by
  obtain ⟨h,D,hp,Dn,invariants⟩ := QSR.AxisGram.axis_gram_invariants hΩ hE hq
  obtain ⟨η,neg,restore⟩ := QSR.GermFlux.axis_uniform_frequency hΩ hE hq
  refine ⟨h,D,η,hp,Dn,neg,by field_simp [Dn,hp.ne']; ring,?_⟩
  intro x hx hz
  obtain ⟨hs,ds,_⟩ := invariants x hx hz
  refine ⟨hs,ds,restore x hx hz,?_⟩
  let g := grad (strength B) x
  let j := grad (alongB B) x
  let k := cartLength g / (2*h)
  let N := (cartLength g)⁻¹ • g
  let F := (cartLength (B x) * cartLength g)⁻¹ • (B x ×₃ g)
  let eX := k⁻¹ • N + (k * magneticAxisShear B x) • F
  let eY := k • F
  let d := fderiv ℝ (alongB B) x
  let C := B x ⬝ᵥ u x
  obtain ⟨_,_,hin,crit,_⟩ := hq.flux.axis
  have inside := hin ((crit x hx).mp hz)
  have Cn : C ≠ 0 := (QSR.GermFlux.axis_observations hΩ hE hq inside hz).2.2
  have cross : (B x ×₃ g) ⬝ᵥ j = D := (dotProduct_comm _ _).trans ((triple_product_permutation _ _ _).trans ds)
  have gp : 0 < cartLength g := len_pos (fun z => Dn (by simpa [z] using cross.symm))
  have bp := len_pos (hE.nonzero _ hx)
  have kp : 0 < k := div_pos gp (mul_pos (by norm_num) hp)
  have sqg : cartLength g ^ 2 = g ⬝ᵥ g :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (g i))
  have sqb : cartLength (B x) ^ 2 = h :=
    (Real.sq_sqrt (show 0 ≤ B x ⬝ᵥ B x from Finset.sum_nonneg fun i _ => mul_self_nonneg (B x i))).trans hs
  have fn : F ⬝ᵥ g = 0 := by simp [F, smul_dotProduct, dotProduct_comm _ g, dot_cross_self]
  have nn : N ⬝ᵥ g = cartLength g := by
    rw [show N ⬝ᵥ g = (cartLength g)⁻¹ * (g ⬝ᵥ g) from smul_dotProduct .., ← sqg]
    field_simp [gp.ne']
    ring
  have fj : d F = (cartLength (B x) * cartLength g)⁻¹ * D := by
    rw [show d F = F ⬝ᵥ j from (eval_grad _ _ _).symm]
    simp only [F, smul_dotProduct, smul_eq_mul, cross]
  obtain ⟨_,_,nonzero,_,shear,_,_⟩ := strongQS_axis_shear_from_field hΩ hE hq hx hz
  rw [hs] at nonzero shear
  change k^2 * d F ≠ 0 at nonzero
  change magneticAxisShear B x = -(d N) / (k^2 * d F) at shear
  have jx : d eX = 0 := by
    simp only [eX,map_add,map_smul,smul_eq_mul,shear]
    field_simp [kp.ne',(mul_ne_zero_iff.mp nonzero).2]
    ring
  have jy : d eY = D/(2*h*cartLength (B x)) := by
    simp only [eY,map_smul,smul_eq_mul,fj,k]
    field_simp [gp.ne',bp.ne',hp.ne']
    ring
  have gx : eX ⬝ᵥ g = 2*h := by
    simp only [eX,add_dotProduct,smul_dotProduct,smul_eq_mul,fn,nn,mul_zero,add_zero,k]
    field_simp [gp.ne',hp.ne']
  have gy : eY ⬝ᵥ g = 0 := by simp only [eY,smul_dotProduct,fn,smul_zero]
  change ∀ X Y : ℝ, (fderiv ℝ (grad ψ) x (X • eX + Y • eY) ⬝ᵥ (X • eX + Y • eY)) / C = _
  intro X Y
  let v := X • eX + Y • eY
  have dg : fderiv ℝ (strength B) x v = X*(2*h) := by
    rw [← eval_grad]
    change v ⬝ᵥ g = _
    simp only [v,add_dotProduct,smul_dotProduct,smul_eq_mul,gx,gy,mul_zero,add_zero]
  have dj : d v = Y*(D/(2*h*cartLength (B x))) := by
    simp only [v,map_add,map_smul,smul_eq_mul,jx,jy,mul_zero,zero_add]
  let Q := fderiv ℝ (grad ψ) x v ⬝ᵥ v
  have qr : D*Q = C*(η*(X*(2*h))^2-(Y*(D/(2*h*cartLength (B x))))^2) := by
    have eqn := congrArg (fun z : V => z ⬝ᵥ v) (QSR.GermFlux.axis_flux_hessian hΩ hE hq inside hz v)
    simp only [smul_dotProduct,sub_dotProduct,smul_eq_mul,ds,restore x hx hz,
      ContinuousLinearMap.smul_apply] at eqn
    rw [dotProduct_comm (grad (strength B) x) v,eval_grad,dotProduct_comm (grad (alongB B) x) v,eval_grad] at eqn
    change D*Q = C*((η * fderiv ℝ (strength B) x v)*fderiv ℝ (strength B) x v-d v*d v) at eqn
    rw [dg,dj] at eqn
    linear_combination eqn
  have magneticDen : (2*h*cartLength (B x))^2 = 4*h^3 := by rw [mul_pow, sqb]; ring
  rw [mul_pow Y, div_pow, magneticDen] at qr
  change Q / C = _
  have qr' := (eq_div_iff Dn).mpr ((mul_comm Q D).trans qr)
  rw [qr']
  field_simp [Cn,Dn,hp.ne']
  ring

#print axioms strongQS_axis_quadratic_profiles
#print axioms strongQS_axis_normal_frame_from_field
#print axioms strongQS_axis_shear_from_field
#print axioms magnetic_axis_twist_refutes_ConjectureA
#print axioms strongQS_axis_frenet_from_field
#print axioms strongQS_critical_axis_planar_iff_field_triple_zero

#print axioms strongQS_critical_axis_planar_iff_torsion_zero
#print axioms plane_axis_torsion_zero
#print axioms axis_torsion_point_refutes_ConjectureA
#print axioms closed_curve_turn_moments
#print axioms strongQS_axis_turn_moments
#print axioms curveTurnRatio_eq_torsion_div_curvature
#print axioms closed_curve_constant_ratio_planar
#print axioms strongQS_axis_constant_ratio_planar
#print axioms strongQS_axis_lancret_alternative
end QSR.Target
