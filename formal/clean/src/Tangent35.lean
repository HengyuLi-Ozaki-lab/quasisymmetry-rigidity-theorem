import QuadraticRot35

/-! The principal cubic tangent slots, with uniform bounds for all
derivatives. The radial summand in the pure quadratic slot disappears
from the principal symbols because every slot here starts after one derivative. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2300000

private theorem slot_forms {F : Type*} [Field F] [CharZero F] (a k j X Z : F) (hk : k ≠ 0) :
    let b := a/(8*k^5)
    let c := j*k^2
    let U0 := b*((1-c^2)*X-2*c*Z)
    let U1 := b*(-2*k^2*(c*X+Z))
    let U2 := b*(-k^4*X)
    let H := b*((c^2-1)*Z-2*c*X)
    let V0 := b*(2*k^2*(c*Z-X))
    let V1 := b*(k^4*Z);
    -(U0/k+k*j*H)/3 = -(a/(24*k^6))*((1-3*c^2)*X+(c^3-3*c)*Z) ∧
    -(U1/k+k*j*V0+k*H)/3 = -(a/(24*k^6))*(3*k^2*(-2*c*X+(c^2-1)*Z)) ∧
    -(U2/k+k*j*V1+k*V0)/3 = -(a/(24*k^6))*(3*k^4*(-X+c*Z)) ∧
    -(k*V1)/3 = -(a/(24*k^6))*(k^6*Z) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp (config := { maxDischargeDepth := 40 }) [hk] <;> ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

private theorem principal_slots (n : ℕ) :
    -(QU0 h r (n+1)/k h+k h*j h*QH h r f (n+1))/3 = CT h r 0 n ∧
    -(QU1 h r (n+1)/k h+k h*j h*QV0 h r (n+1)+k h*QH h r f (n+1))/3 = CT h r 1 n ∧
    -(QU2 h r (n+1)/k h+k h*j h*QV1 h r (n+1)+k h*QV0 h r (n+1))/3 = CT h r 2 n ∧
    -(k h*QV1 h r (n+1))/3 = CT h r 3 n := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  simp only [QH,if_neg (Nat.succ_ne_zero n),add_zero]
  exact slot_forms (fr h r).a (k h) (j h) (Xlead h r (n+2)) (Ylead h r (n+2)) (coeff h r).hk

theorem tangent_seq (rows : FieldRows h r) (mf : MeasuredFiber h f) : TangentSeq h r f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have dl := (measured_fourth h r f rows mf).2.2
  have three : (3:K) ∈ L h 0 := by simpa using (L h 0).natCast_mem 3
  have km : k h ∈ L h 0 := (pair_mem δ (k h) (j h) (le_refl 0)).1
  have jm : j h ∈ L h 0 := (pair_mem δ (k h) (j h) (le_refl 0)).2
  have kj := mul_mem km jm
  have slot {b z t : K} {X Y : ℕ → K} (hb : f.W 1 b) (hz : f.Seq 1 z X)
      (eq : t = -(b+z)/3) (rep : ∀ n, -(X n)/3 = Y n) : f.Seq 1 t Y := by
    rw [eq]
    apply (((Fiber.Seq.low ds dl hb).add hz).neg.div ds dl three).congr
    intro n
    rw [zero_add]
    exact rep n
  have cf := coeff h r
  have a := quadratic h r f
  let x := domainParams h r
  let w := q h r
  have ck : x.K₀ ∈ L h 1 := (L h 1).algebraMap_mem (r.K₀:ℂ)
  obtain ⟨h0,h1,h2,h3⟩ := Tangent.nweights x w f cf.a cf.b ck cf.tau
    cf.bx.2.1 cf.bx.2.2 cf.bym.2.1 cf.bym.2.2 a.t a.u a.v a.pure
  have hz : x.D (fun _ => 0) () = 0 := δ.map_zero
  have b := quad_seq h r f rows mf
  have d0 := (b.u0.rate.div ds dl km).add (b.pure.rate.scale ds dl kj)
  have d1 := ((b.u1.rate.div ds dl km).add (b.v0.rate.scale ds dl kj)).add
    (b.pure.rate.scale ds dl km)
  have d2 := ((b.u2.rate.div ds dl km).add (b.v1.rate.scale ds dl kj)).add
    (b.v0.rate.scale ds dl km)
  have d3 := b.v1.rate.scale ds dl km
  have e := principal_slots h r f
  intro i
  fin_cases i
  · exact slot h0 d0 (Tangent.tangent0 x w () cf.hk hz) (fun n => (e n).1)
  · exact slot h1 d1 (Tangent.tangent1 x w () cf.hk hz) (fun n => (e n).2.1)
  · exact slot h2 d2 (Tangent.tangent2 x w () cf.hk hz) (fun n => (e n).2.2.1)
  · exact slot h3 d3 (Tangent.tangent3 x w () cf.hk hz) (fun n => (e n).2.2.2)

end QSR.Integration.Ord.AxisField.Third
