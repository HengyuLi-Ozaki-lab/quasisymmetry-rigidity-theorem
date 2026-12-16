import Shapes35

/-! From the leading tangent sequence to the normal and the three
volume-determined binormal slots. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2100000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem normal_cubic (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (t : TangentSeq h r f) : NormalSeq h r f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have dl := (measured_fourth h r f rows mf).2.2
  have cf := coeff h r
  have lo := lower_bound h r f cf (quadratic h r f) ds
  have km : k h ∈ L h 0 := (pair_mem δ (k h) (j h) (le_refl 0)).1
  have wt (i) : f.W 2 ((p h r).t i ()) := (t i 0).bound
  intro i
  have diff : f.W 2 (k h * (p h r).u i () - δ ((p h r).t i ())) :=
    u_difference (v:=f) (fr h r) (g h r) cf.hk (fun _ => rfl) cf.a cf.b wt lo.lng i
  have s := (((t i).rate.transport ds dl diff).div ds dl km)
  rw [mul_div_cancel_left₀ _ cf.hk] at s
  apply s.congr
  intro n
  unfold CT CU
  rw [show n+1+2 = n+3 from rfl]
  simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]
  ring

private theorem tail_identity (b c X Z a : K) (i : Fin 3) :
    b * (-(0 + b * (((3:K)-i.val)*(-a*re3 b (c*b^2) X Z i.castSucc) -
      c*((i.val:K)+1)*(-a*re3 b (c*b^2) X Z i.succ)))) / ((i.val:K)+1) =
      a * im3 b (c*b^2) X Z i := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have slot (x y z w : K) : ![x,y,z,w] 2 = z := rfl
  fin_cases i <;> norm_num [re3,im3,slot] <;> ring

theorem tail_cubic (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (U : NormalSeq h r f) : TailSeq h r f := by
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have dl := (measured_fourth h r f rows mf).2.2
  have lo := lower_bound h r f (coeff h r) (quadratic h r f) ds
  have pair : k h ∈ L h 0 ∧ j h ∈ L h 0 := pair_mem δ (k h) (j h) (le_refl 0)
  intro i
  have iv : (i.val:K) ∈ L h 0 := (L h 0).natCast_mem _
  have inc := add_mem iv (one_mem _)
  have seq := Fiber.Seq.scale ds dl pair.1
    (((U i.castSucc).scale ds dl (sub_mem ((L h 0).natCast_mem 3) iv)).sub
      ((U i.succ).scale ds dl (mul_mem pair.2 inc)))
  have s := ((((Fiber.Seq.low ds dl (lo.vol i)).add seq).neg.scale ds dl pair.1).div ds dl inc)
  rw [mul_comm (k h)] at s
  apply s.congr
  intro n
  exact tail_identity (k h) (j h) (Xlead h r (n+3)) (Ylead h r (n+3))
    ((fr h r).a/(24*k h^7)) i

end QSR.Integration.Ord.AxisField.Third
