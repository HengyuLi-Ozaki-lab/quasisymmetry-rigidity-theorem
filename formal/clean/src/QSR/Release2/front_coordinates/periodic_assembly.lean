import QSR.Release2.front_coordinates.periodic_profile
import QSR.Release2.front_coordinates.transverse_periodic

noncomputable section
namespace QSR.FrontPeriodic
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.ProjectedTransport QSR.TransverseFlux Matrix Set Filter Function Metric
open scoped Topology ContDiff

/-- Local coefficients required for the projected transport alone. -/
structure TransportCoeffs (I J : Set ℝ) where
  a : ℝ×ℝ→ℝ
  C : ℝ×ℝ→ℝ
  g : ℝ×ℝ→ℝ
  b : ℝ×ℝ→ℝ
  ν : ℝ×ℝ→ℝ
  sa : ∀ v∈I ×ˢ J, ContDiffAt ℝ ∞ a v
  sc : ∀ v∈I ×ˢ J, ContDiffAt ℝ ∞ C v
  sg : ∀ v∈I ×ˢ J, ContDiffAt ℝ ∞ g v
  sb : ∀ v∈I ×ˢ J, ContDiffAt ℝ ∞ b v
  nonA : ∀ v∈I ×ˢ J, a v≠0
  nonG : ∀ v∈I ×ˢ J, g v≠0

variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {K₀ M I J : Set ℝ}

def transportData (cb : Clamp K₀ I) (cr : Clamp M J) (coef : TransportCoeffs I J)
    (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) (a o : V) (sam : Sampling I J Ω) (l : ℝ) : Data 1 :=
  let raw := physical_data eq qs a o sam coef.b coef.g coef.sb coef.sg coef.nonG
  { a := fun r => coef.a (cb.pair cr (l,r))
    C := fun r => coef.C (cb.pair cr (l,r))
    b := fun r => coef.b (cb.pair cr (l,r))
    sa := (cb.scalar_smooth cr coef.sa).comp (contDiff_const.prodMk contDiff_id)
    sc := (cb.scalar_smooth cr coef.sc).comp (contDiff_const.prodMk contDiff_id)
    sb := (cb.scalar_smooth cr coef.sb).comp (contDiff_const.prodMk contDiff_id)
    an r := coef.nonA _ ⟨cb.inside l,cr.inside r⟩
    delta := cb.extendRow cr raw.delta l
    s := cb.extendRow cr raw.s l
    innerU := cb.extendRow cr raw.innerU l
    transverseU := cb.extendRow cr raw.transverseU l }

def sampleSlice (sam : Sampling I J Ω) (l : ℝ) (q : ℝ×ℝ) : V := sam.E (coordinates sam.r₀ sam.l₀ (l,q))

/-- Construction of the frozen Chart. The input row is purely physical on an open flux
interval; the canonical-profile certificates and all four variation traces are recovered. -/
def assemble (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {P : ℝ→ℝ}
    (sys : ProfileSystem Ω B u p ψ P) (a o : V) (cb : Clamp K₀ I) (cr : Clamp M J)
    (sam : Sampling I J Ω) (coef : TransportCoeffs I J) (openJ : IsOpen J)
    {l : ℝ} (lk : l∈K₀) (row : ∀ q : ℝ×ℝ, q.1∈J →
      let x := sampleSlice sam l
      let v := (l,q.1)
      ψ (x q)=q.1 ∧ totalPressure p B (x q)=l ∧
      act B (totalPressure p B) (x q)=coef.g v ∧ pairing B u (x q)=coef.C v ∧
      u (x q)=coef.ν v • fderiv ℝ x q (0,1) ∧
      (∃ k : ℝ, transverse B p (x q)=k • fderiv ℝ x q (1,0)+(-(coef.a v*coef.g v)) • fderiv ℝ x q (0,1)) ∧
      -(coef.a v*coef.g v)*coef.b v=(l-2*P q.1)*coef.ν v) :
    Chart (transportData cb cr coef eq qs a o sam l) M Ω B u p ψ P a o := by
  let x := sampleSlice sam l
  let d := transportData cb cr coef eq qs a o sam l
  have ll : cb.val l=l := (cb.germ _ lk).self_of_nhds
  have li : l∈I := ll ▸ cb.inside l
  have rr {r : ℝ} (hr : r∈M) : cr.val r=r := (cr.germ _ hr).self_of_nhds
  have rj {r : ℝ} (hr : r∈M) : r∈J := by simpa only [rr hr] using cr.inside r
  have dx {q : ℝ×ℝ} (h : q.1∈J) : ContDiffAt ℝ ∞ x q :=
    (sam.smooth (l,q) ⟨li,h⟩).comp q ((coordinates_smooth ..).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have eqA {r : ℝ} (h : r∈M) : d.a r=coef.a (l,r) := by simp [d,transportData,Clamp.pair,ll,rr h]
  have eqb {r : ℝ} (h : r∈M) : d.b r=coef.b (l,r) := by simp [d,transportData,Clamp.pair,ll,rr h]
  have pg (q : ℝ×ℝ) (hq : q.1∈M) : ∀ᶠ y in 𝓝 (x q), TokamakRegularProfileAt Ω B u p ψ P d.C y := by
    let path := fun s => x (s,q.2)
    have pathD : DifferentiableAt ℝ path q.1 := ((dx (q:=(q.1,q.2)) (rj hq)).differentiableAt (by simp)).comp (f:=fun s : ℝ => (s,q.2)) (g:=x) q.1
      (((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)).differentiableAt)
    have nbh : ∀ᶠ s in 𝓝 q.1, s∈J := openJ.mem_nhds (rj hq)
    have f : (fun s => ψ (path s)) =ᶠ[𝓝 q.1] id := nbh.mono fun s hs => (row (s,q.2) hs).1
    have dot : (fun s => tokamakGeneratorDot B u (path s)) =ᶠ[𝓝 q.1] d.C := by
      filter_upwards [nbh,cr.germ _ hq] with s hs k
      change cr.val s=s at k
      change u (path s) ⬝ᵥ B (path s)=coef.C (cb.val l,cr.val s)
      rw [dotProduct_comm,ll,k]
      exact (row (s,q.2) hs).2.2.2.1
    exact profile_from_radial_trace qs sys (sam.inside (l,q) ⟨li,rj hq⟩) pathD f dot
  exact {
    x
    smoothAt := fun q h => (dx (rj h)).differentiableAt (by simp)
    period := fun r h => sam.per (l,r) ⟨li,rj h⟩
    label := l
    g := fun r => coef.g (l,r)
    ν := fun r => coef.ν (l,r)
    gn := fun r h => coef.nonG _ ⟨li,rj h⟩
    regular := pg
    flux := fun q h => (row q (rj h)).1
    pressure := fun q h => (row q (rj h)).2.1
    magneticSpeed := fun q h => (row q (rj h)).2.2.1
    generator := fun q h => (row q (rj h)).2.2.2.2.1
    angularZ := fun q h => by
      have h₀ := (row q (rj h)).2.2.2.2.2.1
      rw [←eqA h] at h₀
      exact h₀
    bCoefficient := fun r h => by
      have h₀ := (row (r,0) (rj h)).2.2.2.2.2.2
      rw [←eqA h,←eqb h] at h₀
      exact h₀
    deltaTrace := fun q h => by simp [d,transportData,physical_data,Clamp.extendRow,Clamp.args,Sampling.observe,x,sampleSlice,ll,rr h]
    sTrace := fun q h => by simp [d,transportData,physical_data,Clamp.extendRow,Clamp.args,Sampling.observe,x,sampleSlice,ll,rr h]
    innerTrace := fun q h => by simp [d,transportData,physical_data,Clamp.extendRow,Clamp.args,Sampling.observe,x,sampleSlice,ll,rr h]
    transverseTrace := fun q h => by simp [d,transportData,physical_data,divide_by_labels,labels,Clamp.extendRow,Clamp.args,Sampling.observe,x,sampleSlice,ll,rr h] }

#print axioms assemble
end QSR.FrontPeriodic
