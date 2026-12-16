import StaticW0
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

/-- For a one-dimensional intrinsic field every integral element has zero
residual derivative at a logarithmically regular pole of k. -/
theorem regularW0 (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O)
    (out : k h ∉ O) (mx : X h ∈ O) :
    (∀ z ∈ intrinsic h, δ z / z ∈ O) ∧
    (∀ z ∈ intrinsic h, z ∈ O → Reduces O (δ z) 0) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have reg : (1:K) * δ (k h) / k h ∈ O := by rw [one_mul]; exact mx
  simpa only [one_mul] using
    pole_clockW0 (l2.trans f.second_tuple_layer) rank co mk out reg

theorem boundedW0 (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0)
    (reg : ∀ z ∈ intrinsic h, δ z / z ∈ O)
    (still : ∀ z ∈ intrinsic h, z ∈ O → Reduces O (δ z) 0)
    {w : ResidueField O} (hw : Reduces O (W h) w) :
    Reduces O (U h) 0 ∧ w^2 = -(putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : CharZero (ResidueField O) := co.characteristic
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun n _ => seeds δ _ _ n)
  have dw := still _ (low (first_coords h).2.1) (as_member hw)
  have c := (co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ))
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize 2
  have err : Reduces O (error68 h) 0 := error_small68 h co st reg 0
  have q := err.sub ((dw.add (hw.pow 2)).add c)
  change Reduces O (error68 h - (δ (W h)+W h^2+q68 h)) _ at q
  rw [error68,add_sub_cancel_left,zero_add] at q
  have hu := q.div two two_ne_zero
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hu
  let v := (0 - (w^2 + putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ))) / 2
  change Reduces O (U h) v at hu
  have ric : putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ) + 2*v + w^2 = 0 := by
    unfold v
    ring
  have zv : v = 0 := by
    by_contra nv
    have du := still _ (low (first_coords h).2.2.1) (as_member hu)
    obtain ⟨ix,iy,jet⟩ := regular_xy68 h reg
    have hx : Reduces O (X h) _ := Reduces.self (⟨_,(jet 0).1⟩ : O)
    have hy := (du.div hu nv).add (two.mul hx)
    rw [zero_div,zero_add] at hy
    have dx := still _ ix (jet 0).1
    have dy := still _ iy (jet 0).2
    have ddx := still _ (intrinsic_stable h _ ix) (jet 1).1
    have ddy := still _ (intrinsic_stable h _ iy) (jet 1).2
    obtain ⟨a,r₀,g⟩ := faces68 h r rows co st reg hw hu hx hy dx dy ddx ddy nv rowG68
    exact nv (staticW0 ric a r₀ g)
  rw [zv] at hu ric
  exact ⟨hu,by linear_combination ric⟩

end QSR.Integration.Ord.AxisField.Lower
