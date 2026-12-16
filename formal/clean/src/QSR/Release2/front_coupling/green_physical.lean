import QSR.Release2.front_coupling.green_uniform
import QSR.Release2.front_coupling.projected_transport

/-! Physical sampling on the complete angle circle, with a fixed second transverse label. -/
noncomputable section
namespace QSR.FrontGreen
open QSR.ProjectedTransport QSR.LocalJet QSR.Target QSR.FluxTransport QSR.RotationVariation QSR.Rotation
open Filter Set Matrix MeasureTheory
open scoped Topology ContDiff
open private radial_der from QSR.Release2.circle_front_linear.circle_energy

private theorem loop_dr {T : ℝ} (f : Loop T) : f.dr.val=dr f.val := by
  funext p
  exact (radial_der f.smooth p.1 p.2).deriv.symm

theorem projected_source_formula {T : ℝ} (d : Data T) (ht : 0<T) :
    (d.F ht).val=source T (kernel T d.a (fun r => deriv d.C r/d.a r)) d.H₀.val (dr d.bs.val) := by
  have g : (d.G ht).val=conv T (kernel T d.a (fun r => deriv d.C r/d.a r)) (center T d.H₀.val) :=
    funext fun p => (conv_kernel_is_recover T d.a (fun r => deriv d.C r/d.a r) _ p).symm
  change center T d.bs.dr.val-(d.G ht).dr.val=_
  rw [loop_dr,loop_dr,g]
  rfl

private def SameCircles (r : ℝ) (g h : Cyl) := ∀ᶠ s in 𝓝 r, ∀ t, g (s,t)=h (s,t)

private theorem SameCircles.dr {r : ℝ} {g h : Cyl} (same : SameCircles r g h) : SameCircles r (dr g) (dr h) := by
  refine same.eventually_nhds.mono (fun s hs θ => ?_)
  have eqn : (fun t => g (t,θ)) =ᶠ[𝓝 s] fun t => h (t,θ) := hs.mono fun t ht => ht θ
  exact eqn.deriv_eq

private theorem SameCircles.center {T r : ℝ} {g h : Cyl} (same : SameCircles r g h) :
    SameCircles r (center T g) (center T h) := by
  filter_upwards [same] with s eqn θ
  simp only [QSR.FrontGreen.center,eqn]

private theorem SameCircles.conv {T r : ℝ} {g h : Cyl} (same : SameCircles r g h) (k : Cyl) :
    SameCircles r (conv T k g) (conv T k h) := by
  filter_upwards [same] with s eqn θ
  simp only [QSR.FrontGreen.conv,eqn]

private theorem dr_row {m : ℕ} {T : ℝ} (D U : Fin m→Cyl)
    (sD : ∀ i, regular T (D i)) (sU : ∀ i, regular T (U i)) :
    dr (row D U)=row (fun i => dr (D i)) U+row D (fun i => dr (U i)) := by
  funext p
  have di (i : Fin m) := (dr_has (sD i).1 p.1 p.2).mul (dr_has (sU i).1 p.1 p.2)
  have full := (HasDerivAt.sum (u:=Finset.univ) (fun i _ => di i)).deriv
  simpa [row,dr,Finset.sum_apply,Finset.sum_add_distrib,Pi.mul_apply,Pi.add_apply] using full

namespace Chart
variable {T L R : ℝ} {d : Data T} {I : Set ℝ} {Ω : Set V} {B u : Field} {p ψ : Scalar} {P : ℝ→ℝ} {axis origin : V}

/-- Fixed coefficient rows on the chart (with smooth periodic extensions) and arbitrary
variations. The physical expressions are only identified on the open chart, including at
the endpoints of the smaller compact band via their full radial germs. -/
theorem projected_physical_source_estimates (c : QSR.ProjectedTransport.Chart d I Ω B u p ψ P axis origin)
    (ht : 0<T) (oi : IsOpen I) (band : Icc L R ⊆ I)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (A D : Fin 3→Cyl) (sA : ∀ i, regular T (A i)) (sD : ∀ i, regular T (D i))
    (Dphys : ∀ q : ℝ×ℝ, q.1∈I → ∀ i, D i q=2*d.b q.1*B (c.x q) i)
    (Aphys : ∀ q : ℝ×ℝ, q.1∈I → ∀ i,
      A i q = d.C q.1*(grad (totalPressure p B) (c.x q) i/c.g q.1) - u (c.x q) i - deriv d.C q.1*D i q) :
    ∃ M≥0, ∃ N≥0, ∀ U : Fin 3→Cyl, (∀ i, regular T (U i)) →
    (∀ q : ℝ×ℝ, q.1∈I → ∀ i, U i q=corrected (K axis origin) B p (c.x q) i) →
    ∀ r∈Icc L R, energy T (d.F ht).val r≤M*firstEnergy T U r ∧
      energy T (d.F ht).dr.val r≤N*secondEnergy T U r := by
  let k := kernel T d.a (fun r => deriv d.C r/d.a r)
  have sb := (contDiff_infty_iff_deriv.mp d.sc).2.div d.sa d.an
  obtain ⟨M,m,N,n,uniform⟩ := uniform_green_source_estimates (L:=L) (R:=R) ht d.sa sb d.an A
    (fun i => dr (D i)) D sA (fun i => (sD i).dr) sD
  refine ⟨M,m,N,n,fun U su sample r hr => ?_⟩
  have physical (s θ : ℝ) (hs : s∈I) :
      d.bs (s,θ)=row D U (s,θ) ∧ d.H₀ (s,θ)=row A U (s,θ) := by
    obtain ⟨d₁,a₁⟩ := c.physical_source_blocks oi ho he hq hs θ
    rw [d₁,a₁,act,←eval_grad]
    constructor <;>
      simp only [row,Finset.sum_apply,Pi.mul_apply,dotProduct,Fin.sum_univ_three,Aphys (s,θ) hs,Dphys (s,θ) hs,sample (s,θ) hs,div_eq_mul_inv] <;> ring
  have near : ∀ᶠ s in 𝓝 r, s∈I := oi.mem_nhds (band hr)
  have h₀ : SameCircles r d.H₀.val (row A U) :=
    near.mono (fun s hs θ => (physical s θ hs).2)
  have bs : SameCircles r d.bs.val (row D U) :=
    near.mono (fun s hs θ => (physical s θ hs).1)
  let test := fieldSource T k A (fun i => dr (D i)) D U
  have agree : SameCircles r (d.F ht).val test := by
    rw [projected_source_formula d ht]
    have hh := bs.dr
    rw [dr_row D U sD su] at hh
    filter_upwards [hh.center (T:=T),((h₀.center (T:=T)).conv (T:=T) k).dr] with s s₁ s₀ θ
    exact congrArg₂ (·-·) (s₁ θ) (s₀ θ)
  have final := uniform U su r hr
  have e : energy T (d.F ht).val r=energy T test r := by
    simp only [energy,agree.self_of_nhds]
  have e' : energy T (d.F ht).dr.val r=energy T (dr test) r := by
    simp only [loop_dr,energy,agree.dr.self_of_nhds]
  rw [e,e']
  exact final
end Chart

#print axioms projected_source_formula
#print axioms Chart.projected_physical_source_estimates
end QSR.FrontGreen
