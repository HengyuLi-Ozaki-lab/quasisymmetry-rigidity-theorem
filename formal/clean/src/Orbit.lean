import Ord
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! At an ordinary return the seven measured coordinates suffice. Uniqueness
is used at a single regular chart. Analytic continuation then passes every
singular instant without division. -/
noncomputable section
namespace QSR.Integration.Ord
open QSR.Target QSR.AxisData QSR.LocalJet Set Filter
open scoped Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}
  {A : Data} {r : Remaining}

theorem period_deriv {f : ℝ → Pair} {P : ℝ} (p : Function.Periodic f P) :
    Function.Periodic (deriv f) P := by
  intro x
  rw [← deriv_comp_add_const f P x,show (fun y => f (y+P)) = f from funext p]

theorem periods (ready : Ready u m) :
    ∃ P : ℝ, 0 < P ∧ Function.Periodic m.path P ∧
      Function.Periodic (J m) P ∧ ∀ b, Function.Periodic (state m b) P := by
  obtain ⟨P,hp,h⟩ := ready.periodic
  have p : Function.Periodic (J m) P := by
    intro t
    simp only [J,Pivot.k,S,Function.comp_apply,h t]
  have p1 := period_deriv p
  have p2 := period_deriv p1
  have p3 := period_deriv p2
  refine ⟨P,hp,h,p,fun b t => ?_⟩
  simp only [state,Function.comp_apply,jet,low,p t,p1 t,p2 t,p3 t]

theorem return_time (ready : Ready u m) (h : Identification m r A) (rows : m.CorrectRows r)
    {s d : ℝ} {b : Bool} (ord : Pivot.Ordinary m s) (valid : A.pivot b (low m s) ≠ 0)
    (hit : state m b s = state m b (s+d)) : Function.Periodic (J m) d := by
  have loweq : low m s = low m (s+d) := congrArg Prod.fst hit
  have hd : A.det (low m s) ≠ 0 := by
    rw [(symbols ready h s).2.2.2.2]
    exact (Pivot.ordinary_iff ready s).mp ord
  have second : Pivot.Ordinary m (s+d) := by
    apply (Pivot.ordinary_iff ready (s+d)).mpr
    rw [← (symbols ready h (s+d)).2.2.2.2,← loweq]
    exact hd
  have vb : A.pivot b (low m (s+d)) ≠ 0 := by rw [← loweq]; exact valid
  let f := state m b
  let g := fun t => f (t+d)
  have shifted : ∀ᶠ t in 𝓝 s, HasDerivAt g (A.flow b (g t)) t := by
    have tend : Tendsto (fun t : ℝ => t+d) (𝓝 s) (𝓝 (s+d)) :=
      (continuous_id.add continuous_const).continuousAt
    filter_upwards [tend.eventually (eventual_solution ready h rows second vb)] with t ht
    exact HasDerivAt.comp_add_const t d ht
  have equal : f =ᶠ[𝓝 s] g :=
    A.unique (h.a.symm ▸ m.a_ne) (Pivot.positive ready s) hd valid
      (eventual_solution ready h rows ord valid) shifted hit
  have loc : J m =ᶠ[𝓝 s] (fun t => J m (t+d)) := by
    filter_upwards [equal] with t ht
    exact congrArg (fun x : State => x.1.1) ht
  have sh (t : ℝ) : AnalyticAt ℝ (fun t => J m (t+d)) t :=
    (analytic_J ready (t+d)).comp (f:=fun t => t+d) (analyticAt_id.add analyticAt_const)
  have glob : J m = (fun t => J m (t+d)) := AnalyticOnNhd.eq_of_frequently_eq (z₀:=s)
    (fun t _ => analytic_J ready t) (fun t _ => sh t)
    (loc.filter_mono nhdsWithin_le_nhds).frequently
  exact fun x => (congrFun glob x).symm

structure Orbit (m : Mark Ω B Ψ) (A : Data) : Prop where
  periodic : ∃ P : ℝ, 0 < P ∧ Function.Periodic m.path P ∧
    Function.Periodic (J m) P ∧ ∀ b, Function.Periodic (state m b) P
  hasRegular : ∃ s, Pivot.Ordinary m s
  singular : ∀ L : Set ℝ, IsCompact L → {s ∈ L | ¬ Pivot.Ordinary m s}.Finite
  run : ∀ s, Pivot.Ordinary m s →
    ∃ b : Bool, A.pivot b (low m s) ≠ 0 ∧
      ContDiffAt ℝ 1 (A.flow b) (state m b s) ∧
      (∀ᶠ t in 𝓝 s, HasDerivAt (state m b) (A.flow b (state m b t)) t) ∧
      deriv (state m b) s = A.flow b (state m b s) ∧ A.flow b (state m b s) ≠ 0
  recur : ∀ s d b, Pivot.Ordinary m s → A.pivot b (low m s) ≠ 0 →
    state m b s = state m b (s+d) → Function.Periodic (J m) d

theorem orbit_of_rows (ready : Ready u m) (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (h : Identification m r A) (rows : m.CorrectRows r)
    (ord : ∃ s, Pivot.Ordinary m s) : Orbit m A :=
  ⟨periods ready,ord,fun _ => Pivot.finite_singular ready ord,
    fun _ => regular_chart ready ho he hq h rows,fun _ _ _ => return_time ready h rows⟩

/-- One choice of the two remainders for each tuple of constants. -/
abbrev Model := ℝ → ℝ → ℝ → Remaining → Data

def Represents (model : Model) : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining), Ready u m → m.Sections u p r →
    (∃ s, Pivot.Ordinary m s) → Identification m r (model m.a m.b m.lam r)

def NoOrbit (model : Model) : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining), Ready u m → m.Sections u p r → m.CorrectRows r →
    let A := model m.a m.b m.lam r
    Identification m r A → Orbit m A → False

theorem exclude_of_model {model : Model} (rep : Represents model) (absent : NoOrbit model) :
    ExcludeOrdinary := by
  intro O F P f v ho he hq m r ready sec rows ord _
  have h := rep O F P f v ho he hq m r ready sec ord
  exact absent O F P f v ho he hq m r ready sec rows h (orbit_of_rows ready ho he hq h rows ord)

end QSR.Integration.Ord
