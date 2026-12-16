import Profiles34
import Normal34

/-! Propagate the three observed normal offsets through the entire sequence.
Only the comparison at index zero uses the explicit normal formulas. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2100000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

private theorem acceleration {F : Type*} [Field F] [CharZero F]
    {a k : F} (ha : a ≠ 0) (hk : k ≠ 0) (j p q : F) :
    let A := a/(8*k^5)
    let t := j*k^2
    let X := 4*k/a*p
    let Y := 2*k^4/a*q
    A*((1-t^2)*X - 2*t*Y) = p/(2*k^4)-j^2*p/2-j*k*q/2 ∧
    A*(-2*k^2*(t*X+Y)) = -k*q/2-j*p ∧ A*(-k^4*X) = -p/2 := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> field_simp [hk,ha] <;> ring_nf

theorem normal_seq (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    f.Seq 0 ((q h r).u 0 ()) (QU0 h r) ∧
    f.Seq 0 ((q h r).u 1 ()) (QU1 h r) ∧
    f.Seq 0 ((q h r).u 2 ()) (QU2 h r) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have dl := (measured_fourth h r f rows mf).2.2
  have transport {x y : K} {X : ℕ → K} (hx : f.Seq 0 x X) (off : y-X 0 ∈ L h 1) :
      f.Seq 0 y X :=
    hx.transport ds dl (((hx 0).test y).mpr (Fiber.W.base off))
  obtain ⟨hx,hy⟩ := measured_slopes h r f rows mf
  have sx : f.Seq 0 (δ f.x) (fun n => Xlead h r (n+1)) := by
    intro n
    rw [zero_add,← Function.iterate_succ_apply]
    exact hx n
  have sy : f.Seq 0 (δ f.y) (fun n => Ylead h r (n+1)) := by
    intro n
    rw [zero_add,← Function.iterate_succ_apply]
    exact hy n
  have a : (fr h r).a ∈ L h 0 := (L h 0).algebraMap_mem (m.a:ℂ)
  have nz : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have km : k h ∈ L h 0 := (pair_mem δ (k h) (j h) (le_refl 0)).1
  have jm : j h ∈ L h 0 := (pair_mem δ (k h) (j h) (le_refl 0)).2
  have two : (2:K) ∈ L h 0 := by simpa using (L h 0).natCast_mem 2
  have eight : (8:K) ∈ L h 0 := by simpa using (L h 0).natCast_mem 8
  have am : amp h r ∈ L h 0 := div_mem a (mul_mem eight (pow_mem km 5))
  have tm : tilt h ∈ L h 0 := mul_mem jm (pow_mem km 2)
  have c0 : 1-tilt h^2 ∈ L h 0 := sub_mem (one_mem _) (pow_mem tm 2)
  have c1 : -2*k h^2 ∈ L h 0 := mul_mem (neg_mem two) (pow_mem km 2)
  have c2 : -k h^4 ∈ L h 0 := neg_mem (pow_mem km 4)
  have e0 : f.Seq 0 _ (QU0 h r) := Fiber.Seq.scale ds dl am
    ((sx.scale ds dl c0).sub (sy.scale ds dl (mul_mem two tm)))
  have e1 : f.Seq 0 _ (QU1 h r) := Fiber.Seq.scale ds dl am
    (((sx.scale ds dl tm).add sy).scale ds dl c1)
  have e2 : f.Seq 0 _ (QU2 h r) := Fiber.Seq.scale ds dl am (sx.scale ds dl c2)
  obtain ⟨u0,u1,u2⟩ := normal_offsets h r
  have eq : QU0 h r 0 = δ (δ (k h))/(2*(k h)^4)-(j h)^2*δ (δ (k h))/2-
        j h*k h*δ (δ (j h))/2 ∧
      QU1 h r 0 = -k h*δ (δ (j h))/2-j h*δ (δ (k h)) ∧
      QU2 h r 0 = -δ (δ (k h))/2 :=
    acceleration nz (coeff h r).hk (j h) (δ (δ (k h))) (δ (δ (j h)))
  refine ⟨transport e0 ?_,transport e1 ?_,transport e2 ?_⟩
  · rwa [eq.1]
  · rwa [eq.2.1]
  · rwa [eq.2.2]

end QSR.Integration.Ord.AxisField.Third
