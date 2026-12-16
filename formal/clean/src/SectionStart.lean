import DiskFinish

/-! An affine transverse plane, normalized by the measured label vectors.
No change of flux or of the marked point is made. -/
noncomputable section
namespace QSR.Integration.Plate
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open QSR.Current Set Filter Matrix
open scoped ContDiff Topology
open private oriented_label from Physical

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {c q K lam ε : ℝ}
  {m : Mark Ω B Ψ}

def labelLinear (B : Target.Field) (x : V) : Plane →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (label B x 1 0) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (label B x 0 1)

theorem labelLinear_apply (B : Target.Field) (x : V) (z : Plane) :
    labelLinear B x z = label B x z.1 z.2 := by
  simp [labelLinear,label]

def start (B : Target.Field) (x : V) (z : Plane) := x + labelLinear B x z

theorem start_zero (B : Target.Field) (x : V) : start B x 0 = x := by
  simp [start]

theorem start_smooth (B : Target.Field) (x : V) :
    ContDiff ℝ ∞ (start B x) :=
  contDiff_const.add (labelLinear B x).contDiff

theorem start_deriv (B : Target.Field) (x : V) (z : Plane) :
    HasFDerivAt (start B x) (labelLinear B x) z :=
  (labelLinear B x).hasFDerivAt.const_add x

theorem pullback_hessian {R : Plane → V} {L : Plane →L[ℝ] V} {w : ℝ}
    (lin : ∀ z, HasFDerivAt R L z)
    (sm : ∀ᶠ z : Plane in 𝓝 0, ContDiffAt ℝ ∞ Ψ (R z))
    (f : Plane → ℝ) (fs : smooth f)
    (eq : ∀ z, f z = (Ψ (R z)-Ψ (R 0))/w)
    (z : Plane) :
    fderiv ℝ (fderiv ℝ f) 0 z z =
      (fderiv ℝ (grad Ψ) (R 0) (L z) ⬝ᵥ L z)/w := by
  have first : (fun y => fderiv ℝ f y z) =ᶠ[𝓝 (0 : Plane)]
      fun y => dotCLM (L z) (grad Ψ (R y)) * w⁻¹ := by
    filter_upwards [sm] with y hs
    have D := ((((hs.differentiableAt (by simp)).hasFDerivAt.comp y (lin y)).sub_const
      (Ψ (R 0))).mul_const' w⁻¹)
    have F : f = fun y => ((Ψ ∘ R) y - Ψ (R 0))*w⁻¹ :=
      funext fun t => (eq t).trans (div_eq_mul_inv _ _)
    rw [F,D.fderiv]
    change fderiv ℝ Ψ (R y) (L z) * w⁻¹ = ((L z) ⬝ᵥ grad Ψ (R y))*w⁻¹
    rw [eval_grad]
  have sg : ContDiffAt ℝ ∞ (grad Ψ) (R 0) :=
    coordGradient.contDiff.contDiffAt.comp (R 0) (sm.self_of_nhds.fderiv_right (m:=∞) (by simp))
  have g := (sg.differentiableAt (by simp)).hasFDerivAt.comp 0 (lin 0)
  have v := ((dotCLM (L z)).hasFDerivAt.comp 0 g).mul_const' w⁻¹
  have dd := (fs.self_of_nhds.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have a := (ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp 0 dd.hasFDerivAt
  have key := DFunLike.congr_fun (a.unique (v.congr_of_eventuallyEq first)) z
  change fderiv ℝ (fderiv ℝ f) 0 z z =
    ((L z) ⬝ᵥ fderiv ℝ (grad Ψ) (R 0) (L z))*w⁻¹ at key
  rw [key,dotProduct_comm,div_eq_mul_inv]

theorem startPlane (ho : Domain Ω) (_he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (ax : Physical.Axis Ω B u p Ψ c q K lam ε)
    (ready : Ready u m) :
    ∃ R : Plane → V, (∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ R w) ∧ R 0 = m.x ∧
      colAt R (1,0) 0 = label B m.x 1 0 ∧ colAt R (0,1) 0 = label B m.x 0 1 ∧
      (let f := fun z => (Ψ (R z) - Ψ m.x)/(c*q^2)
       smooth f ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
       ∀ z : Plane, fderiv ℝ (fderiv ℝ f) 0 z z = m.b*z.1^2 + m.a*z.2^2) := by
  let R := start B m.x
  let f := fun z => (Ψ (R z) - Ψ m.x)/(c*q^2)
  have reg := m.arc.points 0 m.arc.origin
  rw [m.arc.mark] at reg
  have e : R 0 = m.x := start_zero B m.x
  have r : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ R w :=
    Eventually.of_forall fun _ => (start_smooth _ _).contDiffAt
  have mem : ∀ᶠ z in 𝓝 (0:Plane), R z ∈ Ω :=
    r.self_of_nhds.continuousAt (ho.isOpen.mem_nhds (e.symm ▸ reg.1))
  have sf : ∀ᶠ z in 𝓝 (0:Plane), ContDiffAt ℝ ∞ Ψ (R z) :=
    mem.mono fun _ hz => smoothAt_of_near hq.flux.smoothFlux (subset_closure hz)
  have fs : smooth f := by
    filter_upwards [r,sf] with z hr hz
    exact ((hz.comp z hr).sub contDiffAt_const).div_const _
  have cols (z : Plane) : colAt R z 0 = label B m.x z.1 z.2 := by
    unfold colAt R
    rw [(start_deriv _ _ 0).fderiv,labelLinear_apply]
  refine ⟨R,r,e,cols (1,0),cols (0,1),fs,?_,?_,?_⟩
  · simp [e]
  · have a := (((sf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp 0
      (start_deriv B m.x 0)).sub_const (Ψ m.x)).mul_const' (c*q^2)⁻¹
    have eg : f = fun y => ((Ψ ∘ R) y - Ψ m.x)*(c*q^2)⁻¹ :=
      funext fun _ => div_eq_mul_inv _ _
    change fderiv ℝ f 0 = 0
    rw [eg,a.fderiv]
    apply ContinuousLinearMap.ext
    intro z
    change fderiv ℝ Ψ (R 0) (labelLinear B m.x z)*(c*q^2)⁻¹ = 0
    rw [← eval_grad,e,reg.2.1,dotProduct_zero,zero_mul]
  · intro z
    have ev (v : Plane) : f v = (Ψ (R v)-Ψ (R 0))/(c*q^2) := by rw [e]
    change fderiv ℝ (fderiv ℝ f) 0 z z = _
    rw [pullback_hessian (start_deriv B m.x) sf f fs ev z,start_zero,labelLinear_apply]
    obtain ⟨hs,uc,_⟩ := ax.data _ (subset_closure reg.1) reg.2.1
    have eq : B m.x ⬝ᵥ u m.x = c*q^2 := by
      rw [uc,dotProduct_smul,smul_eq_mul]
      exact congrArg (c*·) hs
    rw [← eq]
    exact (ready.calibrated.rows m.x (subset_closure reg.1) reg.2.1 z.1 z.2).2.2.2

theorem startMass (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (ax : Physical.Axis Ω B u p Ψ c q K lam ε)
    (_ready : Ready u m) {R : Plane → V}
    (sm : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ R w)
    (orig : R 0 = m.x) (xCol : colAt R (1,0) 0 = label B m.x 1 0)
    (yCol : colAt R (0,1) 0 = label B m.x 0 1) :
    mass u c q R 0 = 1 ∧ smooth (mass u c q R) := by
  have reg := m.arc.points 0 m.arc.origin
  rw [m.arc.mark] at reg
  constructor
  · have x := (ax.data _ (subset_closure reg.1) reg.2.1).2.1
    have a : (c*q)⁻¹ * c = q⁻¹ := by field_simp [ax.ratio,ax.speed.ne']
    rw [mass,area,orig,xCol,yCol,x,smul_smul,a]
    exact oriented_label ho he hq ax reg.1 reg.2.1
  · have mem : ∀ᶠ z in 𝓝 (0:Plane), R z ∈ Ω :=
      sm.self_of_nhds.continuousAt (ho.isOpen.mem_nhds (orig.symm ▸ reg.1))
    filter_upwards [sm,mem] with z sz hz
    have su := (smoothAt_of_near hq.smoothU (subset_closure hz)).comp z sz
    have sa (d : Plane) : ContDiffAt ℝ ∞ (colAt R d) z :=
      (sz.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=d))
    have ar : ContDiffAt ℝ ∞ (area R) z :=
      (crossCLM.contDiff.contDiffAt.comp z (sa (1,0))).clm_apply (sa (0,1))
    exact (dotCLM.contDiff.contDiffAt.comp z
      ((contDiffAt_const (c:=(c*q)⁻¹)).smul su)).clm_apply ar

end QSR.Integration.Plate
