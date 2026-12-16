import QSR.Release2.front_coupling.projected_mean_physical

/-! Application of real-space rotations and the magnetic transport to the
uniform L² estimate on one complete circle. -/
noncomputable section
namespace QSR.ProjectedTransport
open QSR.FrontGreen QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation Set Matrix
open scoped Topology ContDiff
set_option maxHeartbeats 900000

structure Background (T : ℝ) where
  a : ℝ→ℝ
  C : ℝ→ℝ
  g : ℝ→ℝ
  smoothA : ContDiff ℝ ∞ a
  smoothC : ContDiff ℝ ∞ C
  a_ne : ∀ r, a r≠0
  A : Loop T
  H : Loop T
  bθ : Loop T
  S : Fin 3→Loop T
  D : Fin 3→Loop T
  A₀ : Fin 3→Loop T
  N : Fin 3→Loop T

private def componentRow {T : ℝ} (D U : Fin 3→Loop T) := FrontGreen.row (fun i => (D i).val) (fun i => (U i).val)

/-- Every member is an arbitrary variation on this fixed background. Membership
specifies only the unprojected rows and sample identifications. -/
structure Admissible {T : ℝ} (b : Background T) (I : Set ℝ) where
  d : Data T
  U : Fin 3→Loop T
  X : Loop T
  dL : Cyl
  fixed : d.a=b.a ∧ d.C=b.C
  raw : ∀ r∈I, ∀ t, d.RawAt r t
  row : ∀ r∈I, ∀ t, b.A (r,t)*d.delta (r,t)+b.H (r,t)*d.s (r,t)+X.dt (r,t)=0
  field : ∀ r∈I, ∀ t, dL (r,t)=(-componentRow b.N U (r,t)-b.bθ (r,t)*d.delta.dt (r,t))/b.g r
  sample : ∀ r∈I, ∀ t, d.s (r,t)=componentRow b.S U (r,t) ∧ d.bs (r,t)=componentRow b.D U (r,t) ∧
    d.H₀ (r,t)=componentRow b.A₀ U (r,t)

/-- One constant is chosen before every admissible variation and radius.
The right side contains v,U,∂rU,∂θU only. -/
theorem complete_circle_L2 {T L R : ℝ} (ht : 0<T) {I : Set ℝ} (op : IsOpen I) (band : Icc L R ⊆ I)
    (b : Background T) (Az : ∀ r∈Icc L R, b.A.mean r≠0)
    (gn : ∀ r∈Icc L R, b.g r≠0) (cg : ContinuousOn b.g (Icc L R)) :
    ∃ M≥0, ∀ j : Admissible b I, ∀ r∈Icc L R,
      energy T j.d.delta.val r+energy T j.d.delta.dr.val r+energy T j.d.delta.dt.val r+energy T j.dL r ≤
        M*dataEnergy T j.U (j.d.vel ht).val r := by
  let d := fun j : Admissible b I => j.d
  let U := fun j : Admissible b I => j.U
  have lo := physical_low_order ht op band d U b.S b.D b.A₀ b.N b.smoothA b.smoothC b.a_ne
    (fun j => j.fixed) (fun j => j.sample)
  exact uniform_complete_trace ht op band d b.smoothA b.smoothC b.a_ne (fun j => j.fixed)
    b.A b.H b.bθ (fun j => j.X) Az gn cg (fun j => j.raw) (fun j => j.row)
    (fun j => componentRow b.N j.U) (fun j => j.dL)
    (fun j => (row_regular (fun i => ⟨(b.N i).smooth,(b.N i).period⟩) (fun i => ⟨(j.U i).smooth,(j.U i).period⟩)).1.continuous)
    (fun j r hr => j.field r (band hr)) lo

namespace MeanFrame
variable {T : ℝ} {d : Data T} {I : Set ℝ} {Ω : Set V} {B u : Field} {p ψ : Scalar} {P : ℝ→ℝ}
  {axis origin : V} {c : Chart d I Ω B u p ψ P axis origin}

/-- No energy bound or angular transport identity is supplied by the physical
caller. The coefficient extensions are compared directly to Cartesian
components of B,u,grad(total pressure),grad(ψ), and to the chart frame. -/
def physicalTrial (m : MeanFrame c) (b : Background T) (op : IsOpen I) (ho : Domain Ω)
    (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) (U : Fin 3→Loop T)
    (fixed : d.a=b.a ∧ d.C=b.C)
    (frame : ∀ q : ℝ×ℝ, q.1∈I → b.A q=m.A q ∧ b.H q=m.H q ∧ b.bθ q=m.bθ q ∧ b.g q.1=c.g q.1)
    (samples : ∀ q : ℝ×ℝ, q.1∈I → ∀ i,
      U i q = corrected (K axis origin) B p (c.x q) i ∧
      b.S i q=2*B (c.x q) i ∧ b.D i q=2*d.b q.1*B (c.x q) i ∧
      b.A₀ i q=d.C q.1*(grad (totalPressure p B) (c.x q) i/c.g q.1)-u (c.x q) i-deriv d.C q.1*b.D i q ∧
      b.N i q=grad ψ (c.x q) i) : Admissible b I where
  d := d
  U := U
  X := m.observable
  dL := m.dL
  fixed := fixed
  raw := fun _ hr t => (c.raw_and_s op ho he qs hr t).1
  row := by
    intro r hr t
    rw [(frame (r,t) hr).1,(frame (r,t) hr).2.1]
    exact m.true_rotation_row op hr t
  field := by
    intro r hr t
    rw [m.true_pressure_derivative op ho he qs hr t,(frame (r,t) hr).2.2.1,(frame (r,t) hr).2.2.2]
    have u₀ (i : Fin 3) := (samples (r,t) hr i).1
    have n₀ (i : Fin 3) := (samples (r,t) hr i).2.2.2.2
    simp only [componentRow,FrontGreen.row,Finset.sum_apply,Pi.mul_apply,dotProduct,Fin.sum_univ_three,u₀,n₀]
    ring
  sample := by
    intro r hr t
    have sv := (c.raw_and_s op ho he qs hr t).2
    obtain ⟨dv,av⟩ := c.physical_source_blocks op ho he qs hr t
    rw [sv,dv,av,act,←eval_grad]
    have u₀ (i : Fin 3) := (samples (r,t) hr i).1
    have s₀ (i : Fin 3) := (samples (r,t) hr i).2.1
    have d₀ (i : Fin 3) := (samples (r,t) hr i).2.2.1
    have a₀ (i : Fin 3) := (samples (r,t) hr i).2.2.2.1
    constructor
    · simp only [componentRow,FrontGreen.row,Finset.sum_apply,Pi.mul_apply,dotProduct,Fin.sum_univ_three,s₀,u₀]
      ring
    · constructor <;> simp only [componentRow,FrontGreen.row,Finset.sum_apply,Pi.mul_apply,dotProduct,Fin.sum_univ_three,a₀,d₀,u₀,div_eq_mul_inv] <;> ring

end MeanFrame
end QSR.ProjectedTransport
