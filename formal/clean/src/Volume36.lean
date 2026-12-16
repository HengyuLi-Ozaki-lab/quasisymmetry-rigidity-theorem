import Assembly35

/-! The quadratic terms of the volume obstruction come entirely from
the two-dimensional Jacobian of the normal and binormal displacements. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open private Tangent.cc20 Tangent.cc21 Tangent.cc22 from Tangent30
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2500000
attribute [local instance] axisModule subModuleSelf subModuleBase

section Series
variable {F : Type} [Field F]

private theorem p10 {α : Type} (x : Params F α) (p : Position F α 2) (q : Position F α 3) (s : α) :
    pos x p q s 1 0 = (0,1/x.k s,x.k s*x.S s) := rfl
private theorem p11 {α : Type} (x : Params F α) (p : Position F α 2) (q : Position F α 3) (s : α) :
    pos x p q s 1 1 = (0,0,x.k s) := rfl
private theorem p2i {α : Type} (x : Params F α) (p : Position F α 2) (q : Position F α 3) (s : α) (i : ℕ) :
    pos x p q s 2 i = posVec p s i := rfl

private noncomputable def jac (c : Params F Unit) (w : Position F Unit 2) : Series (Vec F) :=
  let X := restrict 3 (pos c w (emptyPos 3) ())
  conv cross (dX X) (dY X)

private theorem jac_zero (c : Params F Unit) (w : Position F Unit 2) (hk : c.k () ≠ 0) (i : ℕ) :
    jac c w 0 i = if i = 0 then (1,0,0) else 0 := by
  simp only [jac,conv,Nat.zero_add,Finset.range_one,Finset.sum_singleton,tsub_zero]
  cases i with
  | zero =>
    norm_num [dX,dY,scale,restrict,p10,p11,p2i,cross,hk]
  | succ i =>
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = 0
    · subst j
      simp [dX,dY,scale,restrict,cross]
    · by_cases one : j = 1
      · subst j
        simp [dX,dY,scale,cross]
      · have lt : ¬ j ≤ 1 := by omega
        simp [dX,dY,scale,restrict,lt,cross]

private theorem jac_quadratic (c : Params F Unit) (w : Position F Unit 2) :
    (jac c w 2 0).1 = 2*(w.u 0 ()*w.v 0 ()-w.h ()*w.u 1 ()) ∧
    (jac c w 2 1).1 = 4*(w.u 0 ()*w.v 1 ()-w.h ()*w.u 2 ()) ∧
    (jac c w 2 2).1 = 2*(w.u 1 ()*w.v 1 ()-w.v 0 ()*w.u 2 ()) := by
  refine ⟨?_,?_,?_⟩ <;>
    norm_num [jac,Tangent.cc20,Tangent.cc21,Tangent.cc22,dX,dY,cross,scale,restrict,p10,p11,p2i,
      posVec,atY,vCoeff] <;> ring!

private theorem separate_volume (V H : Series (Vec F))
    (hv : ∀ i, V 0 i = if i = 0 then (1,0,0) else 0)
    (hh : ∀ i, H 0 i = if i = 0 then (1,0,0) else 0) (i : ℕ) :
    conv dot V H 2 i = (H 2 i).1 +
      (∑ j ∈ Finset.range (i+1), dot (V 1 j) (H 1 (i-j))) + (V 2 i).1 := by
  have first : (∑ j ∈ Finset.range (i+1), dot (V 0 j) (H 2 (i-j))) = (H 2 i).1 := by
    rw [Finset.sum_eq_single 0]
    · simp [hv,dot]
    · intro j _ ne
      simp [hv,ne,dot]
    · simp
  have last : (∑ j ∈ Finset.range (i+1), dot (V 2 j) (H 0 (i-j))) = (V 2 i).1 := by
    rw [Finset.sum_eq_single i]
    · simp [hh,dot]
    · intro j hj ne
      have hi := Finset.mem_range.mp hj
      have nz : i-j ≠ 0 := by omega
      simp [hh,nz,dot]
    · simp
  unfold conv
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
  exact congrArg₂ (· + ·) (congrArg (· + _) first) last
end Series

open LowerWeight
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

private theorem volume_drop (cf : Coeff h r) (a : Quad h r f) (ds : f.W 1 (δ f.s))
    (i : Fin 3) : f.W 1 ((g h r).vol i () - (jac (domainParams h r) (q h r) 2 i.val).1) := by
  let V := restrict 3 (arc (domainParams h r) (P h r) ())
  let H := jac (domainParams h r) (q h r)
  have Xw := position h r f cf a
  have Hv : Tab f (fun n => n) H :=
    Xw.dx.wedge Xw.dy (by intro n d hd; omega)
  have Vw := velocity h r f cf a ds
  have vm : f.W 1 (∑ j ∈ Finset.range (i.val+1), dot (V 1 j) (H 1 (i.val-j))) := by
    apply VecW.scalar_sum
    intro j _
    exact (Vw 1 j).inner (Hv 1 (i.val-j))
  have va : ∀ j, V 0 j = if j = 0 then (1,0,0) else 0 := by
    intro j
    cases j <;> simp [V,restrict,arc]
  have vt : f.W 1 (V 2 i.val).1 := by
    have hi : i.val ≤ 2 := Nat.le_of_lt_succ i.isLt
    simp only [V,restrict,if_pos (show 2 < 3 ∧ i.val ≤ 2 from ⟨by decide,hi⟩)]
    change f.W 1 (δ (atY (q h r).t i.val ()) - k h * atY (q h r).u i.val ())
    simp only [atY,dif_pos i.isLt]
    exact (f.first_weight _ (a.t i)).sub (Fiber.W.left cf.km (a.u i))
  have den := base_mem h (domain_data h r).den 2 i.val
  change f.W 1 (conv dot V H 2 i.val - density (domainParams h r) 2 i.val - (H 2 i.val).1)
  rw [separate_volume V H va (jac_zero _ _ cf.hk),add_assoc,sub_right_comm,add_sub_cancel_left]
  exact (vm.add vt).sub (Fiber.W.of_mem den)

theorem volume_three (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let w := q h r
    f.W 1 ((g h r).vol 0 () - 2*(w.u 0 () * w.v 0 () - w.h () * w.u 1 ())) ∧
    f.W 1 ((g h r).vol 1 () - 4*(w.u 0 () * w.v 1 () - w.h () * w.u 2 ())) ∧
    f.W 1 ((g h r).vol 2 () - 2*(w.u 1 () * w.v 1 () - w.v 0 () * w.u 2 ())) := by
  intro w
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have v := volume_drop h r f (coeff h r) (quadratic h r f) ds
  obtain ⟨x,y,z⟩ := jac_quadratic (domainParams h r) w
  rw [←x,←y,←z]
  exact ⟨v 0,v 1,v 2⟩

end QSR.Integration.Ord.AxisField.Third
