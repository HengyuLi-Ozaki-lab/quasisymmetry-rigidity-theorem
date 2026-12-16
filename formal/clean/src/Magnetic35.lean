import Shapes35

/-! The quadratic magnetic coefficient has the same weight-two part
as the arclength derivative of the quadratic position. This uses
the current and the complete fourth-degree inverse of the density. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third.LowerWeight
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 1200000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem current_origin (c : Params K Unit) (i : ℕ) :
    current c 0 i = if i = 0 then 1 else 0 := by
  simp [current,density,term,form,Gauged.ψ]

theorem inv_origin (c : Params K Unit) (i : ℕ) :
    invM4 c 0 i = if i = 0 then 1 else 0 := by
  have e := invM4_through_four c (n:=0) (by decide) i
  simp only [conv,zero_add,Finset.sum_range_one] at e
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ i))] at e
  · simpa [density,term,form] using e
  · intro j _ hj
    simp [density,term,form,hj]

theorem conv_two {A : Series K} {B : Series (Vec K)}
    (a : ∀ n i, A n i ∈ L h 1) (init : ∀ i, A 0 i = if i = 0 then 1 else 0)
    (b : Tab f cap B) (i : ℕ) : VecW f 0 (conv scale A B 2 i - B 2 i) := by
  have first : (∑ j ∈ Finset.range (i+1), scale (A 0 j) (B (2-0) (i-j))) = B 2 i := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ i))]
    · simp [init,scale]
    · intro j _ hj
      simp [init,hj,scale]
  rw [conv,Finset.sum_range_succ',first,add_sub_cancel_right]
  apply VecW.sum
  intro n _
  apply VecW.sum
  intro j _
  have b' := b (2-(n+1)) (i-j)
  have c : cap (2-(n+1)) = 0 := if_pos (by omega)
  rw [c] at b'
  exact b'.by_scalar (a (n+1) j)

theorem arc_two (cf : Coeff h r) (a : Quad h r f) (i : ℕ) (hi : i ≤ 2) :
    VecW f 1 (restrict 3 (arc (domainParams h r) (P h r) ()) 2 i - diff (P h r () 2 i)) := by
  let u := P h r () 2 i
  have v : VecW f 1 u := two h r f a i
  rw [restrict,if_pos (show 2 < 3 ∧ i ≤ 2 from ⟨by decide,hi⟩)]
  change VecW f 1 ((δ u.1 - k h*u.2.1,
    δ u.2.1 + k h*u.1 - (fr h r).τ ()*u.2.2,
    δ u.2.2 + (fr h r).τ ()*u.2.1) - (δ u.1,δ u.2.1,δ u.2.2))
  have eq : (δ u.1 - k h*u.2.1,
      δ u.2.1 + k h*u.1 - (fr h r).τ ()*u.2.2,
      δ u.2.2 + (fr h r).τ ()*u.2.1) - (δ u.1,δ u.2.1,δ u.2.2) =
      (-(k h*u.2.1),k h*u.1 - (fr h r).τ ()*u.2.2,(fr h r).τ ()*u.2.1) := by
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> abel
  rw [eq]
  exact ⟨(Fiber.W.left cf.km v.2.1).neg,
    (Fiber.W.left cf.km v.1).sub (Fiber.W.left cf.tau v.2.2),.left cf.tau v.2.1⟩

theorem magnetic_two (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (i : ℕ) (hi : i ≤ 2) :
    VecW f 1 (divided (domainParams h r) 3 (P h r) () 2 i - diff (P h r () 2 i)) := by
  have cf := coeff h r
  have a := quadratic h r f
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have c := domain_data h r
  have t := conv_two h f (base_mem h c.inv_complete) (inv_origin _) (num h r f cf a ds) i
  have v := conv_two h f (base_mem h c.cur) (current_origin _) (velocity h r f cf a ds) i
  have ang : VecW f 1 (jterm (domainParams h r) (restrict 3 (P h r ())) 2 i) :=
    ((position h r f cf a).spin cf) 2 i
  have z := ((t.up (show 0 ≤ 1 by decide)).add ((v.up (show 0 ≤ 1 by decide)).add ang)).add
    (arc_two h r f cf a i hi)
  rw [divided,restrict,if_pos (show 2 < 3 + 1 ∧ i ≤ 2 from ⟨by decide,hi⟩)]
  simp only [numerator,Pi.add_apply] at z ⊢
  convert z using 1
  abel

end QSR.Integration.Ord.AxisField.Third.LowerWeight
