import Arc
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Primitive period of the measured curvature and shear. The two coordinates
may separately have smaller periods, and the period of the spatial axis may
be a multiple of this one. The seven-coordinate comparison always fixes the
chart, with a nonzero pivot at the first ordinary instant. -/
noncomputable section
namespace QSR.Integration.Ord
open QSR.Target QSR.LocalJet Set

def periodGroup {E : Type*} (f : ℝ → E) : AddSubgroup ℝ where
  carrier := {d | Function.Periodic f d}
  zero_mem' := by intro x; rw [add_zero]
  add_mem' := fun h k => Function.Periodic.add_period h k
  neg_mem' := fun h => Function.Periodic.neg h

/-- A dense group of translations would force the observable to be constant,
by continuity on the closure. The other alternative gives a least generator. -/
theorem primitive_of_continuous {E : Type*} [TopologicalSpace E] [T2Space E]
    {f : ℝ → E} (hf : Continuous f) (hn : f ≠ fun _ => f 0)
    (hp : ∃ p : ℝ, 0 < p ∧ Function.Periodic f p) :
    ∃ p, IsLeast {d | Function.Periodic f d ∧ 0 < d} p ∧
      periodGroup f = AddSubgroup.zmultiples p := by
  have nb : periodGroup f ≠ ⊥ := by
    obtain ⟨p,pp,hp⟩ := hp
    have h : p ∈ periodGroup f := hp
    intro he
    rw [he,AddSubgroup.mem_bot] at h
    exact pp.ne' h
  have nd : ¬Dense (periodGroup f : Set ℝ) := by
    intro hd
    apply hn
    apply Continuous.ext_on hd hf continuous_const
    intro d h
    change Function.Periodic f d at h
    simpa only [zero_add] using h 0
  obtain ⟨p,hp⟩ := not_not.mp (mt ((periodGroup f).dense_of_no_min nb) nd)
  exact ⟨p,hp,(AddSubgroup.cyclic_of_min hp).trans
    (AddSubgroup.zmultiples_eq_closure p).symm⟩

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {A : Data} {P d s t a : ℝ} {b : Bool}

structure Primitive (m : Mark Ω B Ψ) (P : ℝ) : Prop where
  least : IsLeast {d | Function.Periodic (J m) d ∧ 0 < d} P
  group : periodGroup (J m) = AddSubgroup.zmultiples P

theorem Orbit.primitive (orb : Orbit m A) (h : Ready u m) : ∃! P, Primitive m P := by
  have hf : Continuous (J m) :=
    continuous_iff_continuousAt.mpr fun s => (analytic_J h s).continuousAt
  have hn : J m ≠ fun _ => J m 0 := by
    intro hit
    rcases orb.generator h with k | r
    · apply (k univ isOpen_univ univ_nonempty).1
      apply (finite_singleton (Pivot.k m 0)).subset
      rintro _ ⟨s,_,rfl⟩
      exact congrArg Prod.fst (congrFun hit s)
    · apply (r univ isOpen_univ univ_nonempty).1
      apply (finite_singleton (S m 0)).subset
      rintro _ ⟨s,_,rfl⟩
      exact congrArg Prod.snd (congrFun hit s)
  obtain ⟨p,hp,_,per,_⟩ := orb.periodic
  obtain ⟨P,lo,g⟩ := primitive_of_continuous hf hn ⟨p,hp,per⟩
  exact ⟨P,⟨lo,g⟩,fun _ h => h.least.unique lo⟩

theorem periodic_J_iff :
    Function.Periodic (J m) d ↔ Function.Periodic (Pivot.k m) d ∧ Function.Periodic (S m) d :=
  ⟨fun h => ⟨fun s => congrArg Prod.fst (h s),fun s => congrArg Prod.snd (h s)⟩,
    fun h s => Prod.ext (h.1 s) (h.2 s)⟩

theorem Primitive.pos (h : Primitive m P) : 0 < P := h.least.1.2

theorem Primitive.least_common (h : Primitive m P) :
    IsLeast {d | (Function.Periodic (Pivot.k m) d ∧ Function.Periodic (S m) d) ∧ 0 < d} P := by
  simpa only [periodic_J_iff] using h.least

theorem Primitive.periodic_iff (h : Primitive m P) :
    Function.Periodic (J m) d ↔ ∃ n : ℤ, (n : ℝ)*P = d := by
  change d ∈ periodGroup (J m) ↔ _
  rw [h.group,AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul]

theorem Primitive.common_iff (h : Primitive m P) :
    (Function.Periodic (Pivot.k m) d ∧ Function.Periodic (S m) d) ↔
      ∃ n : ℤ, (n : ℝ)*P = d := periodic_J_iff.symm.trans h.periodic_iff

theorem periodic_jet_iff : Function.Periodic (jet m) d ↔ Function.Periodic (J m) d := by
  refine ⟨fun h s => congrArg (fun x : Jet => x.1.1) (h s),?_⟩
  intro h s
  have h1 := period_deriv h
  have h2 := period_deriv h1
  have h3 := period_deriv h2
  simp only [jet,low,h s,h1 s,h2 s,h3 s]

theorem periodic_state_iff : Function.Periodic (state m b) d ↔ Function.Periodic (J m) d :=
  ⟨fun h s => congrArg (fun x : State => x.1.1) (h s),
    fun h s => congrArg (Data.project b) (periodic_jet_iff.mpr h s)⟩

theorem Primitive.path_period (h : Primitive m P) (p : Function.Periodic m.path d) :
    ∃ n : ℤ, (n : ℝ)*P = d := by
  apply h.periodic_iff.mp
  intro t
  simp only [J,Pivot.k,S,Function.comp_apply,p t]

theorem Orbit.return_iff (orb : Orbit m A) (h : Primitive m P)
    (reg : Pivot.Ordinary m s) (ok : A.pivot b (low m s) ≠ 0) :
    state m b s = state m b t ↔ ∃ n : ℤ, (n : ℝ)*P = t-s := by
  rw [← h.periodic_iff]
  have eq : s + (t-s) = t := by ring
  constructor
  · intro hit
    exact orb.recur s (t-s) b reg ok (by rw [eq,hit])
  · intro per
    simpa only [eq] using ((periodic_state_iff (b:=b)).mpr per s).symm

theorem Primitive.unique_Ico (h : Primitive m P) (hs : s ∈ Ico a (a+P))
    (ht : t ∈ Ico a (a+P)) (per : Function.Periodic (J m) (t-s)) : s = t := by
  obtain ⟨as,sa⟩ := hs
  obtain ⟨at',ta⟩ := ht
  rcases lt_trichotomy s t with lt | eq | gt
  · have pp := h.least.2 (show t-s ∈ {d | Function.Periodic (J m) d ∧ 0 < d} from
      ⟨per,sub_pos.mpr lt⟩)
    linarith
  · exact eq
  · have pp := h.least.2 (show -(t-s) ∈ {d | Function.Periodic (J m) d ∧ 0 < d} from
      ⟨per.neg,by linarith⟩)
    linarith

/-- Only the first time needs to be known to be ordinary. -/
theorem Orbit.no_revisit (orb : Orbit m A) (h : Primitive m P)
    (hs : s ∈ Ico a (a+P)) (ht : t ∈ Ico a (a+P))
    (reg : Pivot.Ordinary m s) (ok : A.pivot b (low m s) ≠ 0)
    (hit : state m b s = state m b t) : s = t :=
  h.unique_Ico hs ht (h.periodic_iff.mpr ((orb.return_iff h reg ok).mp hit))

theorem Orbit.chart_simple (orb : Orbit m A) (h : Primitive m P) (a : ℝ) (b : Bool) :
    InjOn (state m b) {s ∈ Ico a (a+P) | Pivot.Ordinary m s ∧ A.pivot b (low m s) ≠ 0} :=
  fun _ hs _ ht => orb.no_revisit h hs.1 ht.1 hs.2.1 hs.2.2

theorem Orbit.jet_simple (orb : Orbit m A) (h : Primitive m P) (a : ℝ) :
    InjOn (jet m) {s ∈ Ico a (a+P) | Pivot.Ordinary m s} := by
  intro s hs t ht hit
  obtain ⟨b,ok,_⟩ := orb.run s hs.2
  exact orb.no_revisit h hs.1 ht.1 hs.2 ok (congrArg (Data.project b) hit)

end QSR.Integration.Ord
