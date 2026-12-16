import Period
import Shear

/-! Exact reduction at a real periodic, calibrated, analytic mark.
A conditional application of the tensor recursion follows separately. -/
noncomputable section
namespace QSR.Integration
open QSR.LocalJet QSR.Target QSR.AxisData QSR.Projection QSR.Projection.Gauged Set

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar}

/-- All fields here will be proved for a true nonround input. -/
structure Ready (u : Target.Field) (m : Mark Ω B ψ) : Prop where
  full : m.I = univ
  calibrated : FirstFrame Ω B u ψ m.h m.a m.b
  periodic : ∃ P : ℝ, 0 < P ∧ Function.Periodic m.path P
  analytic : ∀ s : ℝ, AnalyticAt ℝ m.path s ∧ AnalyticAt ℝ (curvature B ∘ m.path) s ∧
    AnalyticAt ℝ (magneticAxisTorsion B ∘ m.path) s ∧
    AnalyticAt ℝ (w B m.a ∘ m.path) s ∧ AnalyticAt ℝ (magneticAxisShear B ∘ m.path) s
  curl : ∀ (r : Remaining) (s : m.interval), axialCurl (frame (m.params r)) s = m.lam

theorem nonround_ready (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u)
    (nr : ¬ Round Ω ψ) : ∃ m : Mark Ω B ψ, Ready u m := by
  obtain ⟨h,a,b,lam,x,_,_,laws,fr,arc,mov,_,_⟩ := nonround_frame ho he q nr
  obtain ⟨P,z,pos,period,_,circle⟩ := arc.periodic_extension he
  have units (s : ℝ) := circle.arclength ho he q laws (s:=s) (mem_univ _)
  have base : unitCurve h z 0 = x := by simpa [unitCurve] using circle.mark
  have obs := (units 0).moving_iff laws.positive
  rw [base] at obs
  let m : Mark Ω B ψ := ⟨h,a,b,lam,x,univ,z,laws,circle,mov,fun s _ => units s,obs.mp mov⟩
  refine ⟨m,rfl,fr,?_,?_,m.first_curl⟩
  · have hp := Real.sqrt_pos.mpr laws.positive
    refine ⟨√h * P,mul_pos hp pos,?_⟩
    intro s
    change z ((√h)⁻¹*(s+√h*P)) = z ((√h)⁻¹*s)
    rw [mul_add,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul,period]
  · intro s
    have a₀ := (units s).analytic
    have mem : s ∈ m.interval := mem_univ _
    exact ⟨a₀.1,a₀.2.1,a₀.2.2,m.analytic_w mem,m.analytic_S mem⟩

theorem nonround_iff_ready (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u) :
    ¬ Round Ω ψ ↔ ∃ m : Mark Ω B ψ, Ready u m := by
  refine ⟨nonround_ready ho he q,?_⟩
  rintro ⟨m,_⟩ c
  exact (round_iff_no_mark ho he q).mp c ⟨m⟩

def NoReady : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u →
    ∀ m : Mark Ω B ψ, Ready u m → False

theorem noMark_iff_noReady : NoMark ↔ NoReady := by
  constructor
  · exact fun O Ω B p ψ u ho he q m _ => O Ω B p ψ u ho he q ⟨m⟩
  · rintro ex Ω B p ψ u ho he q ⟨m⟩
    obtain ⟨m',f⟩ := nonround_ready ho he q (fun c => (round_iff_no_mark ho he q).mp c ⟨m⟩)
    exact ex Ω B p ψ u ho he q m' f

theorem conjectureA_iff_periodic_and_weighted : ConjectureA ↔ NoReady ∧ WeightedWitnesses := by
  rw [conjectureA_iff_no_mark_and_estimates,noMark_iff_noReady]

/-- Missing geometric calculation. At least one actual marked circuit must
satisfy all three tensor degrees with the same choice of constants. -/
def ChartLift : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u →
    (∃ m : Mark Ω B ψ, Ready u m) → ∃ m : Mark Ω B ψ, Ready u m ∧ m.Tensors

/-- Only true equilibria are quantified here. Additional necessary
identities at higher orders may be used to rule out such marks. -/
def ExcludeRows : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u →
    ∀ m : Mark Ω B ψ, Ready u m → m.Rows → False

theorem noReady_of_lift_exclusion (lift : ChartLift) (ex : ExcludeRows) : NoReady := by
  intro O F P f v dom eq q m c
  obtain ⟨m',c',t⟩ := lift O F P f v dom eq q ⟨m,c⟩
  exact ex O F P f v dom eq q m' c' (m'.tensors_iff_rows.mp t)

/-- Conditional only. In particular this is not a term of type ConjectureA. -/
theorem conjectureA_of_lift_exclusion_collar
    (lift : ChartLift) (ex : ExcludeRows) (cb : CollarBound) : ConjectureA :=
  conjectureA_iff_periodic_and_weighted.mpr
    ⟨noReady_of_lift_exclusion lift ex,weightedWitnesses_of_collarBound cb⟩

end QSR.Integration
