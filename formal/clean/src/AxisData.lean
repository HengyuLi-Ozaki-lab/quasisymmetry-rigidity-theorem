import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import QSR.AxisJerkScalars
import QSR.TokamakFlowTube
import QSR.Release2.circle_front_linear.interior_theorem

/-! Pointwise intrinsic data for A_CHAIN §1 on the original strong input. -/
noncomputable section
namespace QSR.AxisData
open QSR.Target QSR.LocalJet QSR.FluxTransport QSR.VacuumRank Matrix Set Filter
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar}

def Round (Ω : Set V) (ψ : Scalar) : Prop :=
  ∃ a c : V, ∃ r : ℝ, a ≠ 0 ∧ 0 < r ∧ ∀ y : V,
    (y ∈ closure Ω ∧ grad ψ y = 0) ↔ a ⬝ᵥ (y-c) = 0 ∧ (y-c) ⬝ᵥ (y-c) = r

/-- A nonzero intrinsic jerk marker. This is distinct from a seven-state pivot. -/
def Moving (B : Target.Field) (x : V) : Prop :=
  ¬ (fderiv ℝ (strength (material B B)) x (B x) = 0 ∧ magneticAxisTorsion B x = 0)

def curvature (B : Target.Field) (x : V) : ℝ :=
  cartLength (grad (strength B) x) / (2 * strength B x)

def w (B : Target.Field) (a : ℝ) : Scalar := fun x => a * magneticAxisShear B x

def rhs (a b lam k W T : ℝ) : ℝ :=
  -a*b - W^2 + a*(lam - 2*T)/k^2 - a^2/k^4

/-- B is in physical units. Ds is its directional derivative divided by |B|. -/
structure AxisLaws (Ω : Set V) (B : Target.Field) (ψ : Scalar) (h a b lam : ℝ) : Prop where
  positive : 0 < h
  elliptic : 0 < a*b
  laws : ∀ x ∈ closure Ω, grad ψ x = 0 →
    strength B x = h ∧ 0 < curvature B x ∧
    (B x ⬝ᵥ curl (fieldJet B x)) / h = lam ∧
    DifferentiableAt ℝ (w B a) x ∧
    fderiv ℝ (w B a) x (B x) / cartLength (B x) =
      rhs a b lam (curvature B x) (w B a x) (magneticAxisTorsion B x)

private theorem shear_smooth {x : V} (hb : ContDiffAt ℝ ∞ B x)
    (hp : 0 < strength B x) (gp : 0 < grad (strength B) x ⬝ᵥ grad (strength B) x)
    (kp : 0 < curvature B x) (dn : delta B x ≠ 0) :
    DifferentiableAt ℝ (magneticAxisShear B) x := by
  have ratio {f g : Scalar} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
      (gn : g x ≠ 0) : DifferentiableAt ℝ (fun y => f y / g y) x := by
    simpa only [div_eq_mul_inv] using hf.mul (hg.inv gn)
  have regular := data_smooth hb
  have hs := regular.1.differentiableAt (by simp)
  have ds := regular.2.2.2.2.differentiableAt (by simp)
  have gder {f : Scalar} (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ (grad f) x :=
    coordGradient.differentiableAt.comp x ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  have gs := gder regular.1
  have js := gder regular.2.1
  have ms := (dotCLM.differentiableAt.comp x gs).clm_apply js
  have ps := (dotCLM.differentiableAt.comp x gs).clm_apply gs
  have qs := (hs.hasFDerivAt.sqrt hp.ne').differentiableAt
  have ks : DifferentiableAt ℝ (curvature B) x :=
    by
      refine ratio (ps.hasFDerivAt.sqrt gp.ne').differentiableAt (hs.const_mul 2) ?_
      exact mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hp.ne'
  refine ratio (qs.mul ms).neg ((ks.pow 2).mul ds) ?_
  exact mul_ne_zero (pow_ne_zero 2 kp.ne') dn

private theorem rescale {a b lam k S T d : ℝ} (kp : 0 < k)
    (e : 2*T = lam - a/k^2 - k^2*(b+a*S^2+d)) :
    a*d = rhs a b lam k (a*S) T := by
  unfold rhs
  rw [e]
  field_simp
  ring

private theorem physical_data (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ h D η lam : ℝ, AxisLaws Ω B ψ h (-D/(4*h^3)) (4*h^2*η/D) lam ∧ D ≠ 0 ∧
      ∀ x ∈ closure Ω, grad ψ x = 0 →
        delta B x = D ∧ fderiv ℝ (secondAlong B) x = η • fderiv ℝ (strength B) x := by
  obtain ⟨h,D,η,lam,hp,dn,en,data⟩ := strongQS_axis_shear_riccati ho he hq
  let a := -D/(4*h^3)
  let b := 4*h^2*η/D
  have ab : a*b = -η/h := by
    unfold a b
    field_simp
    ring
  refine ⟨h,D,η,lam,⟨hp,ab.symm ▸ div_pos (neg_pos.mpr en) hp,?_⟩,dn,
    fun x hx hz => ⟨(data x hx hz).2.1,(data x hx hz).2.2.1⟩⟩
  intro x hx hz
  obtain ⟨hs,ds,_,curlval,eqn⟩ := data x hx hz
  have hn : 0 < strength B x := hs.symm ▸ hp
  have dx := ds.trans_ne dn
  have gn : grad (strength B) x ≠ 0 := by
    intro e
    apply dx
    simp [delta,numerator,e]
  have gp : 0 < grad (strength B) x ⬝ᵥ grad (strength B) x :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm (dotProduct_self_eq_zero.not.mpr gn))
  have kp : 0 < curvature B x := div_pos (Real.sqrt_pos.mpr gp) (mul_pos (by norm_num) hn)
  have sd := shear_smooth (smoothAt_of_near he.smoothB hx) hn gp kp dx
  have wd := sd.hasFDerivAt.const_mul a
  refine ⟨hs,kp,curlval,wd.differentiableAt,?_⟩
  change fderiv ℝ (fun y => a * magneticAxisShear B y) x (B x) / _ = _
  rw [wd.fderiv]
  change a * fderiv ℝ (magneticAxisShear B) x (B x) / _ = _
  rw [mul_div_assoc]
  apply rescale kp
  unfold curvature magneticAxisTorsion
  rw [hs]
  exact eqn

theorem uniform_data (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ h a b lam : ℝ, AxisLaws Ω B ψ h a b lam := by
  obtain ⟨_,_,_,_,laws,_⟩ := physical_data ho he hq
  exact ⟨_,_,_,_,laws⟩

theorem nonround_data (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (nh : ¬Round Ω ψ) :
    ∃ h a b lam : ℝ, AxisLaws Ω B ψ h a b lam ∧ ∃ x ∈ Ω, grad ψ x = 0 ∧ Moving B x := by
  obtain ⟨h,a,b,lam,laws⟩ := uniform_data ho he hq
  refine ⟨h,a,b,lam,laws,?_⟩
  obtain ⟨_,_,hin,crit,_⟩ := hq.flux.axis
  by_contra n
  apply nh
  apply (strongQS_axis_circle_iff_jerk_zero ho he hq).mpr
  intro y hy hz
  by_contra hn
  apply n
  exact ⟨y,hin ((crit y hy).mp hz),hz,fun s => hn ((strongQS_axis_jerk_zero_iff ho he hq hy hz).mpr s)⟩


/-- The formulas indeed yield the standard signed Frenet scalars. -/
theorem frenet (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {γ : ℝ → V} (curve : AxisParam γ) (hin : range γ ⊆ Ω)
    (crit : ∀ x ∈ closure Ω, grad ψ x = 0 ↔ x ∈ range γ) (t : ℝ) :
    curveCurvature γ t = curvature B (γ t) ∧ curveTorsion γ t = magneticAxisTorsion B (γ t) :=
  strongQS_axis_frenet_from_field ho he hq curve hin crit t

/-- One open interval through the mark, covering the entire axis. The actual return is
exhibited by two distinct times, without a claim about a fundamental period. -/
structure MagneticArc (Ω : Set V) (B : Target.Field) (ψ : Scalar)
    (x : V) (I : Set ℝ) (γ : ℝ → V) : Prop where
  timeOpen : IsOpen I
  timeConvex : Convex ℝ I
  origin : 0 ∈ I
  mark : γ 0 = x
  cover : {y ∈ closure Ω | grad ψ y = 0} = γ '' I
  returns : ∃ s ∈ I, ∃ t ∈ I, s ≠ t ∧ γ s = γ t
  points : ∀ t ∈ I, γ t ∈ Ω ∧ grad ψ (γ t) = 0 ∧
    HasDerivAt γ (B (γ t)) t ∧ AnalyticAt ℝ γ t

theorem magnetic_arc (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ closure Ω) (hz : grad ψ x = 0) :
    ∃ (I : Set ℝ) (γ : ℝ → V), MagneticArc Ω B ψ x I γ := by
  obtain ⟨J,r,T,_,F,rp,tp,tj,_,patch,_,_,axis,seam,_⟩ :=
    strongQS_axis_regular_periodic_flow_tube ho he hq
  obtain ⟨c,_,cn,_,geo⟩ := strongQS_axis_geometry ho he hq
  obtain ⟨t₀,mt,hit⟩ := axis.subset ⟨hx,hz⟩
  let path : ℝ → V := fun t => F (t,0)
  let f : ℝ → ℝ := fun t => t₀ + c⁻¹*t
  let g : ℝ → ℝ := fun t => c*(t - t₀)
  have fg t : f (g t) = t := by simp [f,g,← mul_assoc,cn]
  let I := f ⁻¹' J
  let γ := path ∘ f
  have oI : IsOpen I := patch.timeOpen.preimage (show Continuous f by unfold f; fun_prop)
  have cI : Convex ℝ I := by
    intro s ms t mt' a b ha hb hab
    change f (a • s + b • t) ∈ J
    have aff : f (a • s + b • t) = a • f s + b • f t := by
      simp only [f,smul_eq_mul]
      linear_combination -t₀ * hab
    rw [aff]
    exact patch.timeConvex ms mt' ha hb hab
  have f0 : f 0 = t₀ := by simp [f]
  have inv t (ht : t ∈ J) : g t ∈ I := show f (g t) ∈ J by rwa [fg]
  have z : (0 : ℝ × ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self rp
  have facts (t : ℝ) (ht : t ∈ I) :
      γ t ∈ Ω ∧ grad ψ (γ t) = 0 ∧ HasDerivAt γ (B (γ t)) t := by
    have m : (f t,(0:ℝ × ℝ)) ∈ J ×ˢ Metric.ball 0 r := ⟨ht,z⟩
    have pt : γ t ∈ Ω := patch.inside _ m
    have ct : grad ψ (γ t) = 0 := (axis.symm.subset ⟨f t,ht,rfl⟩).2
    have dp : HasDerivAt path (u (path (f t))) (f t) := by
      rw [← patch.velocity _ m]
      exact ((patch.regular _ m).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (f t)
        ((hasDerivAt_id (f t)).prodMk (hasDerivAt_const (f t) (0:ℝ × ℝ)))
    have df : HasDerivAt f c⁻¹ t := by
      simpa [f] using ((hasDerivAt_id' t).const_mul c⁻¹).const_add t₀
    have d : HasDerivAt γ (c⁻¹ • u (γ t)) t := dp.scomp t df
    rw [(geo _ (subset_closure pt) ct).1,smul_smul,inv_mul_cancel₀ cn,one_smul] at d
    exact ⟨pt,ct,d⟩
  refine ⟨I,γ,oI,cI,show f 0 ∈ J by rwa [f0],?_,?_,?_,?_⟩
  · change F (f 0,0) = x
    rw [f0]
    exact hit
  · rw [axis]
    apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨g t,inv _ ht,by simp [γ,path,fg]⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨f t,ht,rfl⟩
  · refine ⟨g T,inv _ tj,g 0,inv _ patch.zeroMem,?_,?_⟩
    · intro e
      have h := congrArg f e
      rw [fg,fg] at h
      exact tp.ne' h
    · simpa [γ,path,fg] using seam 0 z
  · intro t ht
    obtain ⟨inside,crit,d⟩ := facts t ht
    refine ⟨inside,crit,d,QSR.InteriorMagneticTime.interior_magnetic_time ho he hq.flux
      (subset_closure inside) ?_ ?_⟩
    · obtain ⟨_,_,ab,ends⟩ := tokamak_flux_endpoints ho hq.flux
      intro y hy e
      exact ab (((ends _ (subset_closure inside)).1.mpr crit).symm.trans
        (e.symm.trans ((ends _ hy.1).2.1.mpr hy)))
    · filter_upwards [oI.mem_nhds ht] with s hs using (facts s hs).2.2

variable {x : V} {I : Set ℝ} {γ : ℝ → V} {h a b lam : ℝ}

private theorem analytic_sqrt {f : ℝ → ℝ} {t : ℝ}
    (hf : AnalyticAt ℝ f t) (pos : 0 < f t) : AnalyticAt ℝ (fun s => √(f s)) t := by
  have hl : AnalyticAt ℝ (fun s => Real.log (f s) / 2) t :=
    (hf.log pos).div analyticAt_const (by norm_num : (2:ℝ) ≠ 0)
  apply hl.rexp'.congr
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds pos)] with s hs
  rw [Real.exp_half,Real.exp_log hs]

/-- Along true magnetic time the first and second Frenet scalars are analytic even for
a smooth input. Only the trajectory, not the ambient field, is known to be analytic. -/
theorem MagneticArc.analytic_frenet (arc : MagneticArc Ω B ψ x I γ)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (laws : AxisLaws Ω B ψ h a b lam) {t : ℝ} (ht : t ∈ I) :
    AnalyticAt ℝ (curvature B ∘ γ) t ∧ AnalyticAt ℝ (magneticAxisTorsion B ∘ γ) t := by
  let g := grad (strength B)
  obtain ⟨inside,crit,_,an⟩ := arc.points t ht
  obtain ⟨hs,kp,_⟩ := laws.laws _ (subset_closure inside) crit
  have hn : strength B (γ t) ≠ 0 := hs.trans_ne laws.positive.ne'
  have gn : g (γ t) ≠ 0 := by
    intro e
    apply kp.ne'
    change cartLength (g (γ t)) / _ = 0
    simp [e,cartLength]
  have gp : 0 < g (γ t) ⬝ᵥ g (γ t) :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm (dotProduct_self_eq_zero.not.mpr gn))
  have ba : AnalyticAt ℝ (B ∘ γ) t := by
    apply an.deriv.congr
    filter_upwards [arc.timeOpen.mem_nhds ht] with s hs using (arc.points s hs).2.2.1.deriv
  have ga : AnalyticAt ℝ (g ∘ γ) t := by
    have tmp : AnalyticAt ℝ ((2:ℝ) • deriv (B ∘ γ)) t := ba.deriv.const_smul
    apply tmp.congr
    filter_upwards [arc.timeOpen.mem_nhds ht] with s hs
    obtain ⟨ins,cr,ds,_⟩ := arc.points s hs
    have db := (smoothAt_of_near he.smoothB (subset_closure ins)).differentiableAt (by simp)
    change (2:ℝ) • deriv (B ∘ γ) s = g (γ s)
    rw [(db.hasFDerivAt.comp_hasDerivAt s ds).deriv,axis_acceleration ho he hq.flux ins cr,smul_smul]
    norm_num [g]
  have dg : AnalyticAt ℝ (fun s => fderiv ℝ g (γ s) (B (γ s))) t := by
    apply ga.deriv.congr
    filter_upwards [arc.timeOpen.mem_nhds ht] with s hs
    obtain ⟨ins,_,ds,_⟩ := arc.points s hs
    have sh := (data_smooth (smoothAt_of_near he.smoothB (subset_closure ins))).1
    have gd : DifferentiableAt ℝ g (γ s) :=
      coordGradient.differentiableAt.comp _ ((sh.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    exact (gd.hasFDerivAt.comp_hasDerivAt s ds).deriv
  have ha : AnalyticAt ℝ (strength B ∘ γ) t := (dotCLM.analyticAt_bilinear _).comp₂ ba ba
  have pa : AnalyticAt ℝ (fun s => g (γ s) ⬝ᵥ g (γ s)) t := (dotCLM.analyticAt_bilinear _).comp₂ ga ga
  have ca := (crossCLM.analyticAt_bilinear _).comp₂ ba ga
  have na := (dotCLM.analyticAt_bilinear _).comp₂ ca dg
  constructor
  · refine (analytic_sqrt pa gp).div (analyticAt_const.mul ha) ?_
    exact mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hn
  · refine na.div (ha.mul pa) ?_
    exact mul_ne_zero hn gp.ne'

/-- Arclength increases in the direction of B. -/
def unitCurve (h : ℝ) (γ : ℝ → V) : ℝ → V := γ ∘ (fun s => (√h)⁻¹*s)

/-- The arclength laws are derivative statements for actual one-variable functions. -/
structure UnitLaws (B : Target.Field) (h a b lam : ℝ) (z : ℝ → V) (s : ℝ) : Prop where
  velocity : HasDerivAt z ((√h)⁻¹ • B (z s)) s
  speed : cartLength (deriv z s) = 1
  positive : 0 < curvature B (z s)
  analytic : AnalyticAt ℝ z s ∧ AnalyticAt ℝ (curvature B ∘ z) s ∧
    AnalyticAt ℝ (magneticAxisTorsion B ∘ z) s
  riccati : HasDerivAt (w B a ∘ z)
    (rhs a b lam (curvature B (z s)) (w B a (z s)) (magneticAxisTorsion B (z s))) s
  curvatureRate : HasDerivAt (fun t => curvature B (z t)^2)
    ((√h)⁻¹ * fderiv ℝ (strength (material B B)) (z s) (B (z s)) / h^2) s

theorem MagneticArc.arclength (arc : MagneticArc Ω B ψ x I γ)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (laws : AxisLaws Ω B ψ h a b lam) {s : ℝ} (mem : (√h)⁻¹*s ∈ I) :
    UnitLaws B h a b lam (unitCurve h γ) s := by
  let f : ℝ → ℝ := fun t => (√h)⁻¹*t
  let z := unitCurve h γ
  let A := material B B
  have hp := laws.positive
  have sq : (√h)^2 = h := Real.sq_sqrt hp.le
  have fa : AnalyticAt ℝ f s := analyticAt_const.mul analyticAt_id
  have df : HasDerivAt f (√h)⁻¹ s := by simpa [f] using (hasDerivAt_id' s).const_mul (√h)⁻¹
  obtain ⟨inside,crit,dt,an⟩ := arc.points (f s) mem
  obtain ⟨hs,kp,_,wd,eqn⟩ := laws.laws _ (subset_closure inside) crit
  obtain ⟨ka,ta⟩ := arc.analytic_frenet ho he hq laws mem
  have dz : HasDerivAt z ((√h)⁻¹ • B (z s)) s := dt.scomp s df
  refine ⟨dz,?_,kp,⟨an.comp fa,ka.comp fa,ta.comp fa⟩,?_,?_⟩
  · change cartLength (deriv z s) = 1
    rw [dz.deriv]
    unfold cartLength
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    change √((√h)⁻¹ * ((√h)⁻¹ * strength B (γ (f s)))) = 1
    rw [hs,← mul_assoc,← pow_two,inv_pow,sq,inv_mul_cancel₀ hp.ne',Real.sqrt_one]
  · have dw := wd.hasFDerivAt.comp_hasDerivAt s dz
    rw [map_smul,smul_eq_mul,inv_mul_eq_div] at dw
    change HasDerivAt (w B a ∘ z) (fderiv ℝ (w B a) (γ (f s)) (B (γ (f s))) / √h) s at dw
    have len : cartLength (B (γ (f s))) = √h := congrArg Real.sqrt hs
    rw [len] at eqn
    rw [eqn] at dw
    exact dw
  · have bs := smoothAt_of_near he.smoothB (subset_closure inside)
    have ad : DifferentiableAt ℝ A (z s) :=
      ((bs.fderiv_right (m := ∞) (by simp)).clm_apply bs).differentiableAt (by simp)
    have nd : DifferentiableAt ℝ (strength A) (z s) :=
      (dotCLM.hasFDerivAt_of_bilinear ad.hasFDerivAt ad.hasFDerivAt).differentiableAt
    have d := (nd.hasFDerivAt.comp_hasDerivAt s dz).div_const (h^2)
    rw [map_smul,smul_eq_mul] at d
    apply d.congr_of_eventuallyEq
    filter_upwards [df.continuousAt.preimage_mem_nhds (arc.timeOpen.mem_nhds mem)] with t ht
    obtain ⟨ins,cr,_⟩ := arc.points (f t) ht
    have hs' : strength B (z t) = h := (laws.laws _ (subset_closure ins) cr).1
    let g := grad (strength B) (z t)
    have g2 : g = (2:ℝ) • A (z t) := by
      change g = (2:ℝ) • fderiv ℝ B (z t) (B (z t))
      rw [axis_acceleration (x := z t) ho he hq.flux ins cr,smul_smul]
      norm_num [g,z,unitCurve,f]
    have gg : cartLength g ^ 2 = g ⬝ᵥ g :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (g i))
    change (cartLength g / (2 * strength B (z t)))^2 = strength A (z t) / h^2
    rw [hs',div_pow,gg,g2,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    change (2*(2*(A (z t) ⬝ᵥ A (z t))))/(2*h)^2 = (A (z t) ⬝ᵥ A (z t))/h^2
    field_simp
    ring

theorem UnitLaws.moving_iff {z : ℝ → V} {s : ℝ}
    (d : UnitLaws B h a b lam z s) (hp : 0 < h) :
    Moving B (z s) ↔ ¬ (deriv (fun t => curvature B (z t)^2) s = 0 ∧
      magneticAxisTorsion B (z s) = 0) := by
  unfold Moving
  rw [d.curvatureRate.deriv,div_eq_zero_iff,mul_eq_zero]
  simp [(Real.sqrt_pos.mpr hp).ne',hp.ne']

/-- Cartesian columns of the triangular normal frame in the orientation of B. -/
def label (B : Target.Field) (x : V) (X Y : ℝ) : V :=
  let g := grad (strength B) x
  let k := curvature B x
  let N := (cartLength g)⁻¹ • g
  let F := (cartLength (B x) * cartLength g)⁻¹ • (B x ×₃ g)
  X • (k⁻¹ • N + (k * magneticAxisShear B x) • F) + Y • (k • F)

/-- The observations are normalized before identifying the linear label vector field.
The input flux Hessian uses the factor B·u, which can have either sign. -/
structure FirstFrame (Ω : Set V) (B u : Target.Field) (ψ : Scalar) (h a b : ℝ) : Prop where
  rows : ∀ x ∈ closure Ω, grad ψ x = 0 → ∀ X Y : ℝ,
    let v := label B x X Y
    fderiv ℝ (strength B) x v / (2*h) = X ∧
    fderiv ℝ (alongB B) x v / (2*h*√h) = -a*Y ∧
    fderiv ℝ (secondAlong B) x v / (2*h^2) = -a*b*X ∧
    (fderiv ℝ (grad ψ) x v ⬝ᵥ v) / (B x ⬝ᵥ u x) = b*X^2 + a*Y^2

private theorem label_rows (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {D : ℝ} (hx : x ∈ closure Ω) (hz : grad ψ x = 0)
    (hs : strength B x = h) (hp : 0 < h) (ds : delta B x = D) (dn : D ≠ 0) (X Y : ℝ) :
    fderiv ℝ (strength B) x (label B x X Y) = 2*h*X ∧
    fderiv ℝ (alongB B) x (label B x X Y) / (2*h*√h) = -(-D/(4*h^3))*Y := by
  let g := grad (strength B) x
  let j := grad (alongB B) x
  let k := curvature B x
  let N := (cartLength g)⁻¹ • g
  let F := (cartLength (B x) * cartLength g)⁻¹ • (B x ×₃ g)
  let d := fderiv ℝ (alongB B) x
  let r := fderiv ℝ (strength B) x
  let S := magneticAxisShear B x
  have cross : (B x ×₃ g) ⬝ᵥ j = D := (dotProduct_comm ..).trans ((triple_product_permutation _ _ _).trans ds)
  have gn : g ≠ 0 := fun e => dn (by simpa [e] using cross.symm)
  have gp : 0 < g ⬝ᵥ g :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm (dotProduct_self_eq_zero.not.mpr gn))
  have lg : 0 < cartLength g := Real.sqrt_pos.mpr gp
  have gg : cartLength g ^ 2 = g ⬝ᵥ g := Real.sq_sqrt gp.le
  have lb : cartLength (B x) = √h := congrArg Real.sqrt hs
  have kh : k = cartLength g / (2*h) := by unfold k curvature; rw [hs]
  obtain ⟨kp,_,nzd,_,shear,_⟩ := strongQS_axis_shear_from_field ho he hq hx hz
  change 0 < k at kp
  change k^2 * d F ≠ 0 at nzd
  change S = -(d N) / (k^2 * d F) at shear
  have fj : d F = (√h * cartLength g)⁻¹ * D := by
    rw [show d F = F ⬝ᵥ j from (eval_grad _ _ _).symm]
    simp only [F,smul_dotProduct,smul_eq_mul,cross,lb]
  have fnz := right_ne_zero_of_mul nzd
  have rn : r N = cartLength g := by
    rw [show r N = N ⬝ᵥ g from (eval_grad _ _ _).symm]
    simp only [N,smul_dotProduct,smul_eq_mul,← gg]
    field_simp
    ring
  have rf : r F = 0 := by
    rw [show r F = F ⬝ᵥ g from (eval_grad _ _ _).symm,dotProduct_comm]
    simp only [F,dotProduct_smul,dot_cross_self,smul_zero]
  have dx : k⁻¹ * d N + k*S*d F = 0 := by
    rw [shear]
    field_simp
    ring
  constructor
  · change r (X • (k⁻¹ • N + (k*S) • F) + Y • (k • F)) = _
    simp only [map_add,map_smul,smul_eq_mul,rn,rf,mul_zero,add_zero,kh]
    field_simp
    ring
  · change d (X • (k⁻¹ • N + (k*S) • F) + Y • (k • F)) / _ = _
    simp only [map_add,map_smul,smul_eq_mul,dx,mul_zero,zero_add]
    rw [fj,kh]
    have qp := Real.sqrt_pos.mpr hp
    field_simp
    linear_combination -4 * Y * cartLength g * D * h ^ 2 * Real.sq_sqrt hp.le

theorem uniform_frame (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ h a b lam : ℝ, AxisLaws Ω B ψ h a b lam ∧ FirstFrame Ω B u ψ h a b := by
  obtain ⟨h,D,η,lam,laws,dn,rest⟩ := physical_data ho he hq
  obtain ⟨h',D',η',_,_,_,_,quad⟩ := strongQS_axis_quadratic_profiles ho he hq
  refine ⟨_,_,_,_,laws,⟨?_⟩⟩
  intro y hy hz X Y
  have hp := laws.positive
  obtain ⟨hs,_⟩ := laws.laws y hy hz
  obtain ⟨ds,fre⟩ := rest y hy hz
  obtain ⟨hs',ds',fre',quadratic⟩ := quad y hy hz
  obtain ⟨r1,r2⟩ := label_rows ho he hq hy hz hs hp ds dn X Y
  refine ⟨?_,r2,?_,?_⟩
  · rw [r1]; field_simp
  · rw [fre,ContinuousLinearMap.smul_apply,smul_eq_mul,r1]
    field_simp
    ring
  · have hmatch := hs'.symm.trans hs
    have dmatch := ds'.symm.trans ds
    have ematch : η' = η := by
      have eqn := congrArg (fun l : V →L[ℝ] ℝ => l (label B y 1 0)) (fre'.symm.trans fre)
      have e1 := (label_rows ho he hq hy hz hs hp ds dn 1 0).1
      simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,e1,mul_one] at eqn
      exact mul_right_cancel₀ (by positivity : 2*h ≠ 0) eqn
    rw [hmatch,dmatch,ematch] at quadratic
    unfold label curvature
    rw [hs]
    exact quadratic X Y

/-- In the two normalized observation rows, the magnetic derivative acts on labels by
j(X,Y) = (−aY,bX). This does not assert existence of a nonlinear label chart. -/
theorem FirstFrame.label_generator (frame : FirstFrame Ω B u ψ h a b)
    (ell : 0 < a*b) (hx : x ∈ closure Ω) (hz : grad ψ x = 0) (X Y U V₀ : ℝ) :
    (fderiv ℝ (strength B) x (label B x U V₀) / (2*h) =
        fderiv ℝ (alongB B) x (label B x X Y) / (2*h*√h) ∧
      fderiv ℝ (alongB B) x (label B x U V₀) / (2*h*√h) =
        fderiv ℝ (secondAlong B) x (label B x X Y) / (2*h^2)) ↔
      U = -a*Y ∧ V₀ = b*X := by
  obtain ⟨rU,rV,_⟩ := frame.rows _ hx hz U V₀
  obtain ⟨_,rY,rXY,_⟩ := frame.rows _ hx hz X Y
  rw [rU,rV,rY,rXY,mul_assoc]
  exact and_congr_right fun _ => mul_right_inj' (neg_ne_zero.mpr (left_ne_zero_of_mul ell.ne'))

theorem nonround_frame (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (nh : ¬ Round Ω ψ) :
    ∃ (h a b lam : ℝ) (x : V) (I : Set ℝ) (γ : ℝ → V),
      AxisLaws Ω B ψ h a b lam ∧ FirstFrame Ω B u ψ h a b ∧
      MagneticArc Ω B ψ x I γ ∧ Moving B x ∧
      (∀ s : ℝ, (√h)⁻¹*s ∈ I → UnitLaws B h a b lam (unitCurve h γ) s) ∧
      ¬ (deriv (fun t => curvature B (unitCurve h γ t)^2) 0 = 0 ∧ magneticAxisTorsion B x = 0) := by
  obtain ⟨h,a,b,lam,laws,frame⟩ := uniform_frame ho he hq
  obtain ⟨_,_,_,_,_,x,hx,hz,moving⟩ := nonround_data ho he hq nh
  obtain ⟨I,γ,arc⟩ := magnetic_arc ho he hq (subset_closure hx) hz
  have all (s : ℝ) (hs : (√h)⁻¹*s ∈ I) := arc.arclength ho he hq laws hs
  refine ⟨h,a,b,lam,x,I,γ,laws,frame,arc,moving,all,?_⟩
  have base : unitCurve h γ 0 = x := by simpa [unitCurve] using arc.mark
  have at0 := (all 0 (by simpa using arc.origin)).moving_iff laws.positive
  rw [base] at at0
  exact at0.mp moving

/-- Noncircularity supplies a nonzero arclength marker in a genuine analytic chart
whose image covers the whole axis. -/
theorem nonround_arc (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (nh : ¬ Round Ω ψ) :
    ∃ (h a b lam : ℝ) (x : V) (I : Set ℝ) (γ : ℝ → V),
      AxisLaws Ω B ψ h a b lam ∧ MagneticArc Ω B ψ x I γ ∧ Moving B x ∧
      (∀ s : ℝ, (√h)⁻¹*s ∈ I → UnitLaws B h a b lam (unitCurve h γ) s) ∧
      ¬ (deriv (fun t => curvature B (unitCurve h γ t)^2) 0 = 0 ∧ magneticAxisTorsion B x = 0) := by
  obtain ⟨h,a,b,lam,y,J,δ,laws,_,arc,moving,all,mark⟩ := nonround_frame ho he hq nh
  exact ⟨h,a,b,lam,y,J,δ,laws,arc,moving,all,mark⟩

#print axioms uniform_data
#print axioms nonround_data
#print axioms frenet
#print axioms magnetic_arc
#print axioms MagneticArc.analytic_frenet
#print axioms MagneticArc.arclength
#print axioms UnitLaws.moving_iff
#print axioms nonround_arc
#print axioms FirstFrame.label_generator
#print axioms uniform_frame
#print axioms nonround_frame

end QSR.AxisData
