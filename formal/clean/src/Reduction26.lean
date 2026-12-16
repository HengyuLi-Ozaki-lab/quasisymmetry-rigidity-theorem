import Place26
import Scale26

/-! The coefficient field embeds in the residue field. In particular
ordinary denominators remain invertible, with no discreteness hypothesis. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open IsLocalRing
set_option maxHeartbeats 950000
variable {F : Type*} [Field F] [Algebra ℂ F] {V : ValuationSubring F}
    {E : IntermediateField ℂ F}

def restrictBase (EV : ∀ x ∈ E, x ∈ V) : E →+* V :=
  (algebraMap E F).codRestrict V (fun y => EV _ y.property)

def reduceBase (EV : ∀ x ∈ E, x ∈ V) : E →+* ResidueField V :=
  (residue V).comp (restrictBase EV)

theorem reduce_ne (EV : ∀ x ∈ E, x ∈ V) {x : F} (hx : x ∈ E) (ne : x ≠ 0) :
    reduceBase EV ⟨x,hx⟩ ≠ 0 := by
  intro eq
  have z := (reduceBase EV).injective (eq.trans (map_zero _).symm)
  exact ne (congrArg Subtype.val z)

theorem residue_charZero (EV : ∀ x ∈ E, x ∈ V) : CharZero (ResidueField V) := by
  let G := (reduceBase EV).comp (algebraMap ℂ E)
  refine ⟨fun n m eq => Nat.cast_injective (R:=ℂ) (G.injective ?_)⟩
  rwa [map_natCast,map_natCast]

theorem exists_scale {x y : F} (bad : ¬ (IsAlgebraic E x ∧ IsAlgebraic E y)) :
    ∃ V : ValuationSubring F, (∀ z ∈ E, z ∈ V) ∧ Nonempty (Scale V x y) := by
  by_cases hx : IsAlgebraic E x
  · obtain ⟨V,EV,out⟩ := place_of_transcendental E (fun hy => bad ⟨hx,hy⟩)
    exact ⟨V,EV,scale_of_pole (.inr out)⟩
  obtain ⟨V,EV,out⟩ := place_of_transcendental E hx
  exact ⟨V,EV,scale_of_pole (.inl out)⟩

variable {d : Derivation ℂ F F} {k j : F} (f : Fiber d k j)

def Fiber.Polar (c : Scale V f.s f.m) : Prop :=
  (∃ a b : V, ((c.e : F)^2 * f.ell)^2 + (a : F)*((c.e : F)^2 * f.ell) + (b : F) = 0) ∧
  ∃ w : V, (w : F) = (c.e : F)^2 * d f.s ∧ residue V w = 0

theorem Fiber.polar_lift {c : Scale V f.s f.m}
    (h : f.Polar c) :
    ∃ l w : V, (l : F) = (c.e : F)^2 * f.ell ∧
      (w : F) = (c.e : F)^2 * d f.s ∧ residue V w = 0 := by
  obtain ⟨⟨a,b,root⟩,w,hw,hz⟩ := h
  exact ⟨⟨_,quadratic_mem root⟩,w,rfl,hw,hz⟩

end QSR.Integration.Ord.AxisField
