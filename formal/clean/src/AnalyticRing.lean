import Arc
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! The ambient ring consists of complex-valued real analytic functions
on the entire arclength line. A nonempty open arc detects all equalities.
No domain property of the ring of arbitrary functions is used. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open Filter Set QSR.Target QSR.LocalJet
open scoped Topology

def axis : Subalgebra ℂ (ℝ → ℂ) where
  carrier := {f | ∀ s, AnalyticAt ℝ f s}
  add_mem' := fun hf hg s => (hf s).add (hg s)
  mul_mem' := fun hf hg s => (hf s).mul (hg s)
  algebraMap_mem' := fun _ _ => analyticAt_const
  zero_mem' := fun _ => analyticAt_const
  one_mem' := fun _ => analyticAt_const

abbrev R := ↥axis

theorem analytic (a : R) (s : ℝ) : AnalyticAt ℝ a.val s := a.property s

def value (s : ℝ) : R →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : ℝ => ℂ) s).comp axis.val

theorem unique {a b : R} {s : ℝ} (eq : a.val =ᶠ[𝓝 s] b.val) : a = b :=
  Subtype.ext (AnalyticOnNhd.eq_of_eventuallyEq
    (fun x _ => analytic a x) (fun x _ => analytic b x) eq)

def onArc (U : Set ℝ) : R →ₐ[ℂ] (U → ℂ) where
  toFun f s := f.val s
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem faithful {U : Set ℝ} (op : IsOpen U) (ne : U.Nonempty) :
    Function.Injective (onArc U) := by
  intro a b eq
  obtain ⟨s,hs⟩ := ne
  apply unique (s:=s)
  filter_upwards [op.mem_nhds hs] with t ht
  exact congrFun eq ⟨t,ht⟩

theorem arc_ne {a : R} (ha : a ≠ 0) {U : Set ℝ} (op : IsOpen U) (ne : U.Nonempty) :
    ∃ s ∈ U, a.val s ≠ 0 := by
  by_contra! zero
  exact ha (faithful op ne (funext fun s => zero _ s.property))

instance axis_no_zero_divisors : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b h
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    obtain ⟨s,_,hs⟩ := arc_ne ha isOpen_univ univ_nonempty
    apply unique (s:=s)
    filter_upwards [(analytic a s).continuousAt.eventually_ne hs] with t ht
    have he : a.val t * b.val t = 0 := congrArg (value t) h
    exact (mul_eq_zero.mp he).resolve_left ht

instance axis_domain : IsDomain R := NoZeroDivisors.to_isDomain R

abbrev K := FractionRing R

def inc : R →ₐ[ℂ] K := { algebraMap R K with commutes' := fun _ => rfl }

theorem inc_injective : Function.Injective inc := IsFractionRing.injective R K

theorem inc_ne {a : R} (ha : a ≠ 0) : inc a ≠ 0 :=
  fun h => ha (inc_injective (h.trans (map_zero inc).symm))

theorem fractions (x : K) : ∃ a b : R, b ≠ 0 ∧ inc a / inc b = x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (A:=R) x
  exact ⟨a,b,nonZeroDivisors.ne_zero hb,e⟩

theorem arc_fraction_eq {a b c d : R} (hb : b ≠ 0) (hd : d ≠ 0)
    {U : Set ℝ} (op : IsOpen U) (ne : U.Nonempty) :
    inc a / inc b = inc c / inc d ↔
      ∀ s ∈ U, b.val s ≠ 0 → d.val s ≠ 0 → a.val s / b.val s = c.val s / d.val s := by
  rw [div_eq_div_iff (inc_ne hb) (inc_ne hd), ← map_mul, ← map_mul, inc_injective.eq_iff]
  constructor
  · intro eq s _ bs ds
    exact (div_eq_div_iff bs ds).mpr (congrArg (value s) eq)
  · intro eq
    obtain ⟨s,hs,hbd⟩ := arc_ne (mul_ne_zero hb hd) op ne
    have n := not_or.mp (mt mul_eq_zero.mpr (show b.val s * d.val s ≠ 0 from hbd))
    apply unique (s:=s)
    filter_upwards [op.mem_nhds hs,(analytic b s).continuousAt.eventually_ne n.1,
      (analytic d s).continuousAt.eventually_ne n.2] with t ht bt dt
    exact (div_eq_div_iff bt dt).mp (eq t ht bt dt)

def lift (f : ℝ → ℝ) (hf : ∀ s, AnalyticAt ℝ f s) : R :=
  ⟨fun s => (f s : ℂ),fun s => (Complex.ofRealCLM.analyticAt _).comp (hf s)⟩

theorem free_in_ring {f : ℝ → ℝ} (hf : ∀ s, AnalyticAt ℝ f s) (free : FreeArc f) :
    Transcendental ℂ (lift f hf) := by
  rw [transcendental_iff]
  intro p hp
  apply (free univ isOpen_univ univ_nonempty).2 p
  intro s _
  change Polynomial.aeval (value s (lift f hf)) p = 0
  rw [Polynomial.aeval_algHom_apply,hp,map_zero]

theorem free_in_field {f : ℝ → ℝ} (hf : ∀ s, AnalyticAt ℝ f s) (free : FreeArc f) :
    Transcendental ℂ (inc (lift f hf)) := by
  rw [transcendental_iff]
  intro p hp
  rw [Polynomial.aeval_algHom_apply] at hp
  exact transcendental_iff.mp (free_in_ring hf free) p
    (inc_injective (hp.trans (map_zero inc).symm))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {A : Data}

def curvature (h : Ready u m) : R := lift (Pivot.k m) (fun s => (h.analytic s).2.1)
def shear (h : Ready u m) : R := lift (S m) (fun s => (h.analytic s).2.2.2.2)

theorem orbit_free (h : Ready u m) (orb : Orbit m A) :
    Transcendental ℂ (inc (curvature h)) ∨ Transcendental ℂ (inc (shear h)) := by
  rcases orb.generator h with hk | hs
  · exact Or.inl (free_in_field _ hk)
  · exact Or.inr (free_in_field _ hs)

end QSR.Integration.Ord.AxisField
