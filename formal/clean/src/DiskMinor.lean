import DiskPlane

/-! The first magnetic minor is forced by the first volume coefficients.
The new input only asks for a smooth initial 2-disk with finite geometric data. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open QSR.Current QSR.VacuumRank Set Filter Matrix
open scoped ContDiff Topology
open private oriented_label split from Physical

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
  {c q K lam ε : ℝ} {m : Mark Ω B Ψ} {R : Plane → V}

namespace Plate

theorem area_dot (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (ax : Physical.Axis Ω B u p Ψ c q K lam ε) (sh : Shape m u c q K R) (v : V) :
    v ⬝ᵥ area R 0 = v ⬝ᵥ (q⁻¹ • B m.x) := by
  have reg := m.arc.points 0 m.arc.origin
  rw [m.arc.mark] at reg
  obtain ⟨hx,hz,_⟩ := reg
  obtain ⟨sq,_⟩ := ax.data _ (subset_closure hx) hz
  let T := q⁻¹ • B m.x
  have tt : T ⬝ᵥ T = 1 := by
    unfold T
    rw [smul_dotProduct,dotProduct_smul,show B m.x ⬝ᵥ B m.x = q^2 from sq,
      smul_eq_mul,smul_eq_mul]
    field_simp [ax.speed.ne']
    ring
  have bg : B m.x ⬝ᵥ grad (strength B) m.x = 0 :=
    (eval_grad _ _ _).trans (QSR.GermFlux.axis_observations ho he hq hx hz).1
  have norm (l n : ℝ) : label B m.x l n ⬝ᵥ T = 0 := by
    rw [dotProduct_comm]
    simp only [T,label,smul_dotProduct,dotProduct_smul,dotProduct_add,dot_self_cross,
      bg,smul_zero,add_zero]
  let X := label B m.x 1 0
  let Y := label B m.x 0 1
  have id : T ⬝ᵥ (X ×₃ Y) = 1 := oriented_label ho he hq ax hx hz
  have key := congrArg (fun b : V => b ⬝ᵥ T) (split v T X Y)
  rw [id] at key
  simp only [one_smul,add_dotProduct,sub_dotProduct,smul_dotProduct,tt,
    show X ⬝ᵥ T = 0 from norm 1 0,show Y ⬝ᵥ T = 0 from norm 0 1,
    smul_zero,sub_zero,add_zero,smul_eq_mul,mul_one,mul_zero] at key
  rw [area,sh.xCol,sh.yCol]
  exact key.symm

theorem dot_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → V} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (d : E) : fderiv ℝ (fun y => f y ⬝ᵥ g y) x d =
    f x ⬝ᵥ fderiv ℝ g x d + fderiv ℝ f x d ⬝ᵥ g x :=
  DFunLike.congr_fun (dotCLM.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv d

theorem diff_identity (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (ax : Physical.Axis Ω B u p Ψ c q K lam ε) (sh : Shape m u c q K R) (d : Plane) :
    fderiv ℝ (minor B q R) 0 d - fderiv ℝ (mass u c q R) 0 d =
      fderiv ℝ (strength B) m.x (colAt R d 0) / q^2 := by
  have reg := m.arc.points 0 m.arc.origin
  rw [m.arc.mark] at reg
  obtain ⟨hx,hz,_⟩ := reg
  obtain ⟨_,uc,j,_⟩ := ax.data _ (subset_closure hx) hz
  have db := (smoothAt_of_near he.smoothB (subset_closure hx)).differentiableAt (by simp)
  have du := (smoothAt_of_near hq.smoothU (subset_closure hx)).differentiableAt (by simp)
  let v := colAt R d 0
  have cov : grad (fun z => u z ⬝ᵥ B z) m.x = 0 := by
    have e := hq.covectorEq _ hx
    change current B m.x ×₃ u m.x + _ = 0 at e
    simpa only [j,uc,LinearMap.map_smul₂,map_smul,LinearMap.smul_apply,cross_self,smul_zero,
      zero_add] using e
  have dz : fderiv ℝ (fun z => u z ⬝ᵥ B z) m.x v = 0 := by
    rw [←eval_grad,cov,dotProduct_zero]
  rw [dot_diff du db,uc,smul_dotProduct,smul_eq_mul] at dz
  have dR := sh.sm.self_of_nhds
  have sa (a : Plane) : ContDiffAt ℝ ∞ (fun z => colAt R a z) 0 :=
    (dR.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have da : DifferentiableAt ℝ (area R) 0 :=
    ((crossCLM.contDiff.contDiffAt.comp 0 (sa (1,0))).clm_apply (sa (0,1))).differentiableAt (by simp)
  have bv : DifferentiableAt ℝ B (R 0) := by rw [sh.orig]; exact db
  have uv : DifferentiableAt ℝ u (R 0) := by rw [sh.orig]; exact du
  have i := (bv.hasFDerivAt.comp 0 (dR.differentiableAt (by simp)).hasFDerivAt).const_smul q⁻¹
  have a := (uv.hasFDerivAt.comp 0 (dR.differentiableAt (by simp)).hasFDerivAt).const_smul (c*q)⁻¹
  unfold minor mass strength
  erw [dot_diff i.differentiableAt da,dot_diff a.differentiableAt da,dot_diff db db,
    i.fderiv,a.fderiv]
  change (q⁻¹ • B (R 0) ⬝ᵥ fderiv ℝ (area R) 0 d +
    (q⁻¹ • fderiv ℝ B (R 0) v) ⬝ᵥ area R 0) -
    ((c*q)⁻¹ • u (R 0) ⬝ᵥ fderiv ℝ (area R) 0 d +
    ((c*q)⁻¹ • fderiv ℝ u (R 0) v) ⬝ᵥ area R 0) =
    (B m.x ⬝ᵥ fderiv ℝ B m.x v + fderiv ℝ B m.x v ⬝ᵥ B m.x)/q^2
  rw [sh.orig,uc,smul_smul,show (c*q)⁻¹*c = q⁻¹ by field_simp [ax.ratio,ax.speed.ne'],
    add_sub_add_left_eq_sub,area_dot ho he hq ax sh,area_dot ho he hq ax sh]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [show fderiv ℝ u m.x v ⬝ᵥ B m.x = -(c * (B m.x ⬝ᵥ fderiv ℝ B m.x v)) by linarith only [dz]]
  field_simp [ax.ratio,ax.speed.ne']
  ring

theorem first (f : Plane → ℝ) : coeff f 1 0 = fderiv ℝ f 0 (1,0) ∧
    coeff f 1 1 = fderiv ℝ f 0 (0,1) := by
  have zero : layer (0,1) 0 f = f := by funext z; simp [layer]
  simp [coeff,zero,layer,partialD]

theorem forced (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (ax : Physical.Axis Ω B u p Ψ c q K lam ε) (ready : Ready u m)
    (sh : Shape m u c q K R) :
    coeff (minor B q R) 1 0 = 1 ∧ coeff (minor B q R) 1 1 = 0 := by
  have reg := m.arc.points 0 m.arc.origin
  rw [m.arc.mark] at reg
  obtain ⟨hx,hz,_⟩ := reg
  have frame := ready.calibrated
  rw [(ax.matches m.laws (subset_closure hx) hz).1] at frame
  have ident (d : Plane) (l n : ℝ) (hit : colAt R d 0 = label B m.x l n) :
      fderiv ℝ (minor B q R) 0 d - fderiv ℝ (mass u c q R) 0 d = 2*l := by
    rw [diff_identity ho he hq ax sh,hit]
    exact (show _ = 2 * (fderiv ℝ (strength B) m.x (label B m.x l n)/(2*q^2)) from by ring).trans
      (congrArg (fun t => 2*t) (frame.rows _ (subset_closure hx) hz l n).1)
  have ix := ident (1,0) 1 0 sh.xCol
  have iy := ident (0,1) 0 1 sh.yCol
  rw [←(first _).1,←(first _).1,sh.mx] at ix
  rw [←(first _).2,←(first _).2,sh.my] at iy
  constructor <;> linarith

end Plate

/-- No moving-chart input, no common profile input, no first magnetic
minor input. This still asks for an actual initial disk germ. -/
def LocalLift : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ c q K lam ε, Physical.Axis Ω B u p Ψ c q K lam ε →
    (∃ m : Mark Ω B Ψ, Ready u m) →
    ∃ (m : Mark Ω B Ψ) (R : Plane → V), Ready u m ∧ Plate.Shape m u c q K R

theorem diskLift_of_local (loc : LocalLift) : DiskLift := by
  intro Ω B p Ψ u ho he hq c q K lam ε ax hit
  obtain ⟨m,R,ready,sh⟩ := loc Ω B p Ψ u ho he hq c q K lam ε ax hit
  obtain ⟨ix,iy⟩ := Plate.forced ho he hq ax ready sh
  obtain ⟨P,C,F,ini⟩ := Plate.recover ho he hq ax ready sh ix iy
  exact ⟨m,P,C,F,ready,ini⟩

end QSR.Integration
