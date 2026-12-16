import Assembly38
import Over39
import Vertical39

/-! A normalized pole over the larger base containing the radial derivative.
The two branches of the top balance coincide at this pole. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet IsLocalRing
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 240000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (f : Fiber δ (inc (curvature h)) (inc (shear h)))

def AngularPole : Prop :=
  ∃ (O : ValuationSubring K) (_ : ∀ x ∈ f.radialField, x ∈ O)
    (EV : ∀ x ∈ L h 1, x ∈ O) (c : Scale O f.s f.m) (l w : O),
    f.m ∉ O ∧ f.VerticalPoint c l w ∧
    reduceBase EV ⟨f.N,f.Nz_mem.1⟩ / reduceBase EV ⟨f.z,f.Nz_mem.2⟩ +
      reduceBase EV ⟨f.z,f.Nz_mem.2⟩ ≠ 0

theorem angular_iff (sc : ScaledBounds h f) :
    ¬ IsAlgebraic f.radialField f.m ↔ AngularPole h f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  constructor
  · intro bad
    obtain ⟨O,base,out⟩ := place_of_transcendental f.radialField bad
    have EV : ∀ x ∈ L h 1, x ∈ O := fun x hx => base x (f.first_radial hx)
    have hs := base _ f.s_radial
    obtain ⟨e,em,ne,small⟩ := pole_inverse out
    let t : O := ⟨f.s,hs⟩
    let c : Scale O f.s f.m := ⟨e,e*t,1,ne,small,rfl,em.symm,.inr rfl⟩
    have zero : residue O c.s = 0 := by
      change residue O (e*t) = 0
      rw [map_mul,small,zero_mul]
    obtain ⟨_,l,w,el,ew,rw0,rl⟩ := sc O EV c
    have hn := reduce_ne EV f.Nz_mem.1 f.N_ne
    have l0 : residue O l = 0 := by
      rw [zero,zero_pow (by decide : 2 ≠ 0),add_zero] at rl
      rcases mul_eq_zero.mp rl with a|b
      · exact a
      exact (mul_eq_zero.mp b).resolve_left (pow_ne_zero 2 hn)
    exact ⟨O,base,EV,c,l,w,out,⟨rfl,zero,el,l0,ew,rw0⟩,f.nonzero_at_pole EV hs out⟩
  · rintro ⟨O,base,_,_,_,_,out,_⟩ alg
    exact out (f.finite_m alg base)

theorem AngularPole.no_row (pole : AngularPole h f) : ¬ f.VerticalRow := by
  obtain ⟨O,base,EV,c,l,w,out,pt,neq⟩ := pole
  exact fun row => neq (f.vertical_zero row EV pt)

structure OverRadial : Prop where
  alg : IsAlgebraic f.radialField f.m
  same : Algebra.trdeg ℂ (intrinsic h) = Algebra.trdeg ℂ f.radialField
  five : Algebra.trdeg ℂ (intrinsic h) ≤ 5
  four : ¬ BaseIndependent h → Algebra.trdeg ℂ (intrinsic h) ≤ 4

theorem of_radial (ext : ThirdExtension h f) (a : IsAlgebraic f.radialField f.m) :
    OverRadial h f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have eq := ext.same.trans (f.over_radial a)
  exact ⟨a,eq,eq.le.trans f.height_five,fun dep => eq.le.trans (f.height_four dep)⟩

theorem pole_or_finite (ext : ThirdExtension h f) (sc : ScaledBounds h f) :
    AngularPole h f ∨ OverRadial h f := by
  by_cases a : IsAlgebraic f.radialField f.m
  · exact .inr (of_radial h f ext a)
  · exact .inl ((angular_iff h f sc).mp a)

theorem vertical_bound (ext : ThirdExtension h f) (sc : ScaledBounds h f)
    (row : f.VerticalRow) : OverRadial h f :=
  (pole_or_finite h f ext sc).resolve_left (fun p => AngularPole.no_row h f p row)

end QSR.Integration.Ord.AxisField
