import DiskProfiles

/-! Eliminate both one-variable representatives from the chart hypothesis.
The target in the fourth-order radial normalization is the actual
quadratic transverse curl at the initial disk. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open Set Filter Matrix
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {F : Z → V}
  {c q K lam ε : ℝ} {P C : ℝ → ℝ} {m : Mark Ω B Ψ}

namespace Moving

def radialCurl (K : ℝ) (w : Series ℝ) : Series ℝ := fun n i =>
  if n = 3 ∧ i = 1 then K/2
  else if n = 4 ∧ 1 ≤ i ∧ i ≤ 3 then w 2 (i-1) / (4-(i:ℝ))
  else 0

def physicalGauge (B : Target.Field) (q K : ℝ) (F : Z → V) : Prop :=
  Agree 4 (coeff (ray B q F 0))
    (radialCurl K (coeff (fun z => transverseCurl B q F (0,z))))

theorem moments (he : Equilibrium Ω B p) (g : Germ F 0)
    (atF : ∀ᶠ z : Plane in 𝓝 0, At Ω u c q F (0,z)) :
    smooth (fun z => M F (0,z)) ∧ smooth (fun z => I B q F (0,z)) := by
  have ds : ContDiff ℝ ∞ (fun z : Plane => ((0:ℝ),z)) := contDiff_const.prodMk contDiff_id
  have t : Tendsto (fun z : Plane => ((0:ℝ),z)) (𝓝 0) (𝓝 (0,0)) :=
    ds.continuous.continuousAt.tendsto
  have colSm (d : Z) : ∀ᶠ z : Plane in 𝓝 0, ContDiffAt ℝ ∞ (fun w => col F d (0,w)) z :=
    (t.eventually (g.column d)).mono fun z hz => hz.comp z ds.contDiffAt
  have area : ∀ᶠ z : Plane in 𝓝 0, ContDiffAt ℝ ∞
      (fun w => col F Physical.X (0,w) ×₃ col F Physical.Y (0,w)) z := by
    filter_upwards [colSm Physical.X,colSm Physical.Y] with z hx hy
    exact (crossCLM.contDiff.contDiffAt.comp z hx).clm_apply hy
  constructor
  · filter_upwards [area,colSm Physical.S] with z ha hs
    exact (dotCLM.contDiff.contDiffAt.comp z hs).clm_apply ha
  · filter_upwards [area,atF,t.eventually g] with z ha hz hf
    have b := (smoothAt_of_near he.smoothB (subset_closure hz.inside)).comp z
      (hf.comp z ds.contDiffAt)
    have mb : ContDiffAt ℝ ∞ (fun w : Plane => magnetic B q F (0,w)) z :=
      (contDiffAt_const (c:=q⁻¹)).smul b
    exact (dotCLM.contDiff.contDiffAt.comp z mb).clm_apply ha

theorem curl_reading {ι : Type*} (d : Params ℝ ι) {e : ℝ}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (cn : c ≠ 0) (qp : 0 < q) (flow : FlowAt Ω u c q F 0) (g : Germ F 0)
    (pm : ∀ y ∈ closure Ω, p y = P (Ψ y))
    (cm : (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝 (F (0,0))] C ∘ Ψ)
    (sp : ∀ᶠ t in 𝓝 (Ψ (F (0,0))), ContDiffAt ℝ ∞ P t)
    (sc : ∀ᶠ t in 𝓝 (Ψ (F (0,0))), ContDiffAt ℝ ∞ C t)
    (r : Profiles d c q e P C)
    (lab : (fun z => flux Ψ c q e F (0,z)) =ᶠ[𝓝 (0:Plane)] fun z => morse d.a d.b (0,z)) :
    radialCurl d.K₀ (coeff (fun z => transverseCurl B q F (0,z))) =
      rawRadial d (massAt F 0) (minorAt B q F 0) := by
  let U : Plane → ℝ := fun z => M F (0,z)
  let W : Plane → ℝ := fun z => I B q F (0,z)
  let dp := deriv (pressure P c q e) ∘ quad d.a d.b
  let dc := deriv (pairing C c q e) ∘ quad d.a d.b
  have reg := flow.regular cn qp
  obtain ⟨su,sw⟩ := moments he g reg
  obtain ⟨sdp,wdp⟩ := profileP d r.ps r.p1 r.p2
  obtain ⟨_,_,sdc,wdc⟩ := profileC d r.cs r.c0 r.c1 r.c2
  have identity : (fun z => transverseCurl B q F (0,z)) =ᶠ[𝓝 0]
      fun z => (-1:ℝ)*((U*dp+W*dc) z) := by
    filter_upwards [reg,flow.profiles hq cn qp pm cm sp sc,lab] with z hz rp hl
    have h := (hz.profile_equations ho he hq e rp.1 rp.2.1 rp.2.2.1 rp.2.2.2).2
    rw [hl] at h
    simp only [U,W,dp,dc,Pi.add_apply,Pi.mul_apply,Function.comp_apply,h,morse,quad]
    ring
  have ja := Taylor.congr identity
  have pur : smooth U := su
  have pwr : smooth W := sw
  rw [Taylor.const_mul ((pur.prod sdp).plus (pwr.prod sdc)),Taylor.add
    (pur.prod sdp) (pwr.prod sdc),Taylor.mul pur sdp,Taylor.mul pwr sdc] at ja
  have aa := Agree.product (· * ·) (Agree.refl 3 (coeff U)) wdp
  have ab := Agree.product (· * ·) (Agree.refl 3 (coeff W)) wdc
  rw [ja]
  funext n i
  simp only [radialCurl,rawRadial,Pi.add_apply,Pi.neg_apply,neg_one_mul,
    aa 2 (by decide) (i-1),ab 2 (by decide) (i-1)]
  rfl

end Moving
end QSR.Integration
