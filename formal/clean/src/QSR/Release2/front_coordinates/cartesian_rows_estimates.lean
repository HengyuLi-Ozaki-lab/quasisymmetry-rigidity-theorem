import QSR.Release2.front_coordinates.cartesian_rows

/-! The compact Green and complete-circle estimates for the actual input fields.
All constants precede the two labels, and the pressure derivative is taken in
the same physical periodic coordinates as the radial and angular derivatives. -/
noncomputable section
namespace QSR.FrontInvariant
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FrontMark QSR.FluxTransport
open QSR.FrontCoordinates QSR.FrontPeriodic QSR.ProjectedTransport QSR.FrontGreen
open Matrix Set Filter Function Metric
open scoped Topology ContDiff

namespace PhysicalFamily
variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}

/-- Joint germs let every derivative in the energy estimates be read on the actual
sample. In particular the pressure derivative is a true slice derivative. -/
theorem cartesian_trace_germs (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) {v : Three} (hv : v∈strip
      (around (totalPressure p B y) (f.b/2)) (around (ψ y) (f.b/2))) :
    let x := fun z : Three => pressureSlice F H (ψ y) (z.1-totalPressure p B y) z.2
    (fun z : Three => (f.data z.1).delta z.2) =ᶠ[𝓝 v] (fun z => act (K a o) ψ (x z)) ∧
    ∀ i, (fun z : Three => f.cartesianU dom eq qs z.1 i z.2) =ᶠ[𝓝 v] (fun z => corrected (K a o) B p (x z) i) := by
  let A := around (totalPressure p B y) (f.b/2)
  let D := around (ψ y) (f.b/2)
  have hp : ∀ᶠ z : Three in 𝓝 v, z.1∈A ∧ z.2.1∈D :=
    (continuous_fst.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hv.1)).and
    ((continuous_fst.comp continuous_snd).continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hv.2))
  constructor
  · filter_upwards [hp] with z hz
    have half : f.b/2≤f.b := (half_lt_self f.bp).le
    obtain ⟨ct,cx,_⟩ := f.charts z.1 (around_mono _ half hz.1)
    rw [ct.deltaTrace z.2 (around_mono _ half hz.2),cx]
  · intro i
    filter_upwards [hp] with z hz
    exact (f.cartesian_samples dom eq qs hz.1 hz.2 i).1

theorem physical_admissible_trial (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {l : ℝ} (hl : l∈around (totalPressure p B y) (f.b/2)) :
    let bg := (f.cartesianBackground dom eq qs).b l
    let I := around (ψ y) (f.b/2)
    ∃ j : Admissible bg I, j.d=f.data l ∧ j.U=f.cartesianU dom eq qs l ∧
      j.dL=(fun q => deriv (fun h => act (K a o) ψ (pressureSlice F H (ψ y) (h-totalPressure p B y) q)) l) ∧
      (∀ s∈I, f.ε≤|bg.A.mean s|) ∧ (∀ s∈I, bg.g s≠0) := by
  intro bg I
  have half : f.b/2≤f.b := (half_lt_self f.bp).le
  obtain ⟨c,x,label,g,_⟩ := f.charts l (around_mono _ half hl)
  let ct := restrictChart c (around_mono (ψ y) half)
  let m := assemble_frame ch dom eq qs f.br f.frame f.cb f.cr hl ct x label
  obtain ⟨ma,mh,mb,mean⟩ := m.property
  have fr (q : ℝ×ℝ) (hq : q.1∈I) : bg.A q=m.val.A q ∧ bg.H q=m.val.H q ∧
      bg.bθ q=m.val.bθ q ∧ bg.g q.1=ct.g q.1 :=
    ⟨congrArg (fun k : Loop 1 => k q) ma.symm,congrArg (fun k : Loop 1 => k q) mh.symm,
      congrArg (fun k : Loop 1 => k q) mb.symm,(f.cartesian_speed dom eq qs hl hq).trans (g _).symm⟩
  let j := m.val.physicalTrial bg isOpen_Ioo dom eq qs (f.cartesianU dom eq qs l) ⟨rfl,rfl⟩ fr (by
    intro q hq i
    have cx : ct.x=pressureSlice F H (ψ y) (l-totalPressure p B y) := x
    rw [cx,←(fr q hq).2.2.2]
    exact f.cartesian_samples dom eq qs hl hq i)
  refine ⟨j,rfl,rfl,?_,?_,?_⟩
  · funext q
    change deriv (fun h => act (K a o) ψ (pressureSlice F H (ψ y) (h-totalPressure p B y) q)) ct.label=_
    rw [show ct.label=l from label]
  · intro s hs
    have idA : m.val.A=bg.A := ma
    rw [←idA]; exact mean s hs
  · intro s hs
    rw [(fr (s,0) hs).2.2.2]
    exact ct.gn s hs

/-- Uniform estimates on an arbitrary compact pressure set and closed flux interval
inside the common physical chart. The three left sides are the reconstructed force,
its radial derivative, and the full three-coordinate flux jet. -/
theorem compact_physical_estimates (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) {S : Set ℝ} (sc : IsCompact S)
    (sl : S⊆around (totalPressure p B y) (f.b/2)) {L R : ℝ} (band : Icc L R⊆around (ψ y) (f.b/2)) :
    ∃ M≥0, ∃ N≥0, ∃ K₀≥0, ∀ l∈S, ∀ s∈Icc L R,
      let d := f.data l
      let U := f.cartesianU dom eq qs l
      let deltaL := fun q => deriv (fun h => act (K a o) ψ (pressureSlice F H (ψ y) (h-totalPressure p B y) q)) l
      energy 1 (d.F zero_lt_one).val s≤M*firstEnergy 1 (fun i => (U i).val) s ∧
      energy 1 (d.F zero_lt_one).dr.val s≤N*secondEnergy 1 (fun i => (U i).val) s ∧
      energy 1 d.delta.val s+energy 1 d.delta.dr.val s+energy 1 d.delta.dt.val s+energy 1 deltaL s≤
        K₀*dataEnergy 1 U (d.vel zero_lt_one).val s := by
  let bg := f.cartesianBackground dom eq qs
  have az (l) (hl : l∈S) (s) (hs : s∈Icc L R) : (bg.b l).A.mean s≠0 := by
    obtain ⟨_,_,_,_,mean,_⟩ := f.physical_admissible_trial dom eq qs (sl hl)
    exact abs_pos.mp (f.ep.trans_le (mean s (band hs)))
  have gn (l) (hl : l∈S) (s) (hs : s∈Icc L R) : (bg.b l).g s≠0 := by
    obtain ⟨_,_,_,_,_,sp⟩ := f.physical_admissible_trial dom eq qs (sl hl)
    exact sp s (band hs)
  obtain ⟨M,hm,N,hn,force⟩ := bg.compact_green_estimates zero_lt_one sc isOpen_Ioo band
  obtain ⟨k,hk,jet⟩ := bg.compact_complete_circle_L2 zero_lt_one sc isOpen_Ioo band az gn
  refine ⟨M,hm,N,hn,k,hk,fun l hl s hs => ?_⟩
  obtain ⟨j,jd,ju,jp,_,_⟩ := f.physical_admissible_trial dom eq qs (sl hl)
  have ff := force l hl j s hs
  have jj := jet l hl j s hs
  rw [jd,ju] at ff
  rw [jd,ju,jp] at jj
  exact ⟨ff.1,ff.2,jj⟩

#print axioms cartesian_trace_germs
#print axioms physical_admissible_trial
#print axioms compact_physical_estimates
end PhysicalFamily

/-- Original pure stopping-front inputs yield a common rectangle of positive area,
uniformly controlling the true three-coordinate flux jet and both Green-force norms. -/
theorem original_front_circle_estimates {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {z : V} (iz : z∈Ω) (pos : 0 < |ψ z-α|)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ z-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (nonconstant : ∃ y∈closure Ω, ψ y=ψ z ∧ strength B y≠strength B z)
    (pure : ∀ y∈closure Ω, ψ y=ψ z → B y ⬝ᵥ u y=0) :
    ∃ y∈Ω, ψ y=ψ z ∧ ∃ J r H F, ∃ ch : ActualChart Ω B u p ψ y J r H F, ∃ f : PhysicalFamily ch a o,
      ∃ h>0, ∃ M≥0, ∃ N≥0, ∃ K₀≥0, ∀ l∈Icc (totalPressure p B y-h) (totalPressure p B y+h),
      ∀ s∈Icc (ψ y-h) (ψ y+h),
        let d := f.data l
        let U := f.cartesianU dom eq qs l
        let deltaL := fun q => deriv (fun k => act (K a o) ψ (pressureSlice F H (ψ y) (k-totalPressure p B y) q)) l
        energy 1 (d.F zero_lt_one).val s≤M*firstEnergy 1 (fun i => (U i).val) s ∧
        energy 1 (d.F zero_lt_one).dr.val s≤N*secondEnergy 1 (fun i => (U i).val) s ∧
        energy 1 d.delta.val s+energy 1 d.delta.dr.val s+energy 1 d.delta.dt.val s+energy 1 deltaL s≤
          K₀*dataEnergy 1 U (d.vel zero_lt_one).val s := by
  obtain ⟨y,iy,level,J,r,H,F,ch,⟨f⟩⟩ := original_physical_family dom eq qs ax axisValue iz pos covered nonconstant pure
  let h := f.b/4
  have inc (x : ℝ) : Icc (x-h) (x+h)⊆around x (f.b/2) := by
    intro k hk
    dsimp [h] at hk
    constructor <;> linarith [f.bp,hk.1,hk.2]
  exact ⟨y,iy,level,J,r,H,F,ch,f,h,div_pos f.bp (by norm_num),
    f.compact_physical_estimates dom eq qs isCompact_Icc (inc _) (inc _)⟩

#print axioms original_front_circle_estimates
end QSR.FrontInvariant
