import DiskGauge
import DiskPropagate

/-! State the residual initial data using only a map of a real two-disk
into physical space. Canonical flow and scalar profiles have been removed. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open QSR.Current Set Filter Matrix
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {F : Z → V}
  {c q K lam ε : ℝ} {P C : ℝ → ℝ} {m : Mark Ω B Ψ} {R : Plane → V}

namespace Plate

def colAt (R : Plane → V) (d : Plane) (z : Plane) := fderiv ℝ R z d

def area (R : Plane → V) (z : Plane) := colAt R (1,0) z ×₃ colAt R (0,1) z

def mass (u : Target.Field) (c q : ℝ) (R : Plane → V) (z : Plane) :=
  ((c*q)⁻¹ • u (R z)) ⬝ᵥ area R z

def minor (B : Target.Field) (q : ℝ) (R : Plane → V) (z : Plane) :=
  (q⁻¹ • B (R z)) ⬝ᵥ area R z

def radial (B : Target.Field) (q : ℝ) (R : Plane → V) (z : Plane) :=
  z.1*((B (R z) ⬝ᵥ colAt R (1,0) z)/q) + z.2*((B (R z) ⬝ᵥ colAt R (0,1) z)/q)

def gauge (B : Target.Field) (q K : ℝ) (R : Plane → V) : Prop :=
  Agree 4 (coeff (radial B q R)) (Moving.radialCurl K (coeff (minor (current B) q R)))

structure Shape (m : Mark Ω B Ψ) (u : Target.Field) (c q K : ℝ) (R : Plane → V) : Prop where
  sm : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ R w
  orig : R 0 = m.x
  xCol : colAt R (1,0) 0 = label B m.x 1 0
  yCol : colAt R (0,1) 0 = label B m.x 0 1
  labels : ∀ᶠ z : Plane in 𝓝 0, (Ψ (R z) - Ψ m.x)/(c*q^2) = quad m.a m.b z
  mx : coeff (mass u c q R) 1 0 = -1
  my : coeff (mass u c q R) 1 1 = 0
  radial : gauge B q K R

theorem columns (base : (fun z => F (0,z)) =ᶠ[𝓝 0] R)
    (atF : ∀ᶠ z : Plane in 𝓝 0, At Ω u c q F (0,z)) (d : Plane) :
    ∀ᶠ z : Plane in 𝓝 0, Physical.col F (0,d) (0,z) = colAt R d z := by
  let L := ContinuousLinearMap.inr ℝ ℝ Plane
  filter_upwards [eventually_eventually_nhds.mpr base,atF] with z ez hz
  have der := (hz.smooth.differentiableAt (by norm_num)).hasFDerivAt.comp z L.hasFDerivAt
  have dR : R =ᶠ[𝓝 z] F ∘ L := (show (fun w => F (0,w)) =ᶠ[𝓝 z] R from ez).symm
  exact (DFunLike.congr_fun (der.congr_of_eventuallyEq dR).fderiv d).symm

theorem transport (he : Equilibrium Ω B p)
    (base : (fun z => F (0,z)) =ᶠ[𝓝 0] R)
    (atF : ∀ᶠ z : Plane in 𝓝 0, At Ω u c q F (0,z)) :
    Moving.massAt F 0 = coeff (mass u c q R) ∧
    Moving.minorAt B q F 0 = coeff (minor B q R) ∧
    coeff (ray B q F 0) = coeff (radial B q R) ∧
    coeff (fun z => transverseCurl B q F (0,z)) = coeff (minor (current B) q R) := by
  have xc := columns base atF (1,0)
  have yc := columns base atF (0,1)
  change ∀ᶠ z in 𝓝 (0:Plane), F (0,z) = R z at base
  refine ⟨Taylor.congr ?_,Taylor.congr ?_,Taylor.congr ?_,Taylor.congr ?_⟩ <;>
    filter_upwards [atF,base,xc,yc] with z hz h hx hy
  · unfold M
    rw [hz.velocity,h,Physical.X,Physical.Y,hx,hy]
    rfl
  · unfold I Physical.magnetic
    rw [h,Physical.X,Physical.Y,hx,hy]
    rfl
  · unfold ray beta
    rw [h,Physical.X,Physical.Y,hx,hy]
    rfl
  · rw [hz.curl_current he,h,Physical.X,Physical.Y,hx,hy]
    rfl

theorem recover (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (ax : Physical.Axis Ω B u p Ψ c q K lam ε) (ready : Ready u m)
    (sh : Shape m u c q K R)
    (ix : coeff (minor B q R) 1 0 = 1) (iy : coeff (minor B q R) 1 1 = 0) :
    ∃ (P C : ℝ → ℝ) (F : Z → V), Moving.Disk m u p K c q P C F := by
  have reg := m.arc.points 0 m.arc.origin
  rw [m.arc.mark] at reg
  obtain ⟨P,C,pm,sp,sc,pair⟩ := AxisProfile.representatives ho he hq (subset_closure reg.1) reg.2.1
  obtain ⟨F,base,run⟩ := Moving.extend ho he hq ax ready R sh.sm sh.orig
  have atF := (run 0).2.2.regular ax.ratio ax.speed
  obtain ⟨massEq,minorEq,rayEq,curlEq⟩ := transport he base atF
  have origin : F (0,0) = m.x := base.self_of_nhds.trans sh.orig
  have cm : (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝 (F (0,0))] C ∘ Ψ :=
    origin.symm ▸ pair _ reg.1 reg.2.1
  have sg : ∀ᶠ t in 𝓝 (Ψ m.x), ContDiffAt ℝ ∞ C t :=
    Eventually.of_forall fun _ => sc.contDiffAt
  have lab : (fun z => flux Ψ c q (Ψ m.x) F (0,z)) =ᶠ[𝓝 (0:Plane)] fun z =>
      morse m.a m.b (0,z) := by
    filter_upwards [base,sh.labels] with z eq h
    unfold flux
    rw [eq]
    exact h
  refine ⟨P,C,F,pm,?_,sp,sg,fun i => (run i.val).1,fun i => (run i.val).2.1,
    fun i => (run i.val).2.2,?_,?_,lab,?_,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨ins,cr,_⟩ := Moving.point m i.property
    rw [(run i.val).1]
    exact pair _ ins cr
  · rw [origin]
    exact (columns base atF (1,0)).self_of_nhds.trans sh.xCol
  · rw [origin]
    exact (columns base atF (0,1)).self_of_nhds.trans sh.yCol
  · rw [massEq,sh.mx]
  · rw [massEq,sh.my]
  · rw [minorEq,ix]
  · rw [minorEq,iy]
  · have pr := (profiles_at_mark m Moving.blank ho he hq ax atF.self_of_nhds origin pm
      (pair _ reg.1 reg.2.1 |>.filter_mono nhdsWithin_le_nhds) sp sg).2
    have curl := Moving.curl_reading _ ho he hq ax.ratio ax.speed (run 0).2.2 (run 0).2.1
      pm cm (by rw [origin]; exact sp) (Eventually.of_forall fun _ => sc.contDiffAt) pr lab
    rw [←curl,rayEq,curlEq]
    exact sh.radial

end Plate
end QSR.Integration
