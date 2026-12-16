import YRead50

/-! Transport the two contracted cubic projections before taking derivatives.
The first uses the vanishing second curl. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

private theorem three :
    (realBridge h).rel (fun _ => 3) 3 := by
  simpa only [map_ofNat] using (realBridge h).base 3

theorem baseG_real (rows : FieldRows h r) :
    (realBridge h).rel (fun s => Lead.baseG (Lead.par m r) (low m s.val)) (GY h r) := by
  rw [base_eq_G h r rows]
  let T := realBridge h
  have P : T.PosRel (Lead.tri m r) (p h r) := (domain_data h r).pos3
  obtain ⟨a,b,_⟩ := coordinates h
  have A : T.rel (fun s => Lead.k (low m s.val)^2) (k h^2) := by
    simpa only [pow_two] using T.mul a a
  have J : T.rel (fun s => Lead.j (low m s.val)^2) (j h^2) := by
    simpa only [pow_two] using T.mul b b
  have ne (s : m.interval) : Lead.k (low m s.val)^2 ≠ 0 :=
    pow_ne_zero 2 (Pivot.positive h s.val).ne'
  have f := T.sub (T.add (T.mul (T.neg A) (P.t 1))
      (T.mul (T.mul (T.mul T.two A) b) (P.t 2)))
    (T.mul (T.add (T.div (three h) A ne) (T.mul (T.mul (three h) A) J)) (P.t 3))
  let t := fun i => (p h r).t i ()
  have eq : GY h r = -(k h^2)*t 1 + 2*k h^2*j h*t 2 -
      (3/k h^2 + 3*k h^2*j h^2)*t 3 := by
    change -(k h^2)*t 1 + 2*k h^2*j h*t 2 -
      3*(1/k h^2 + k h^2*j h^2)*t 3 = _
    ring
  rw [eq]
  exact f

theorem wThird_real :
    (realBridge h).rel (Lead.wThird m r) (Cubic.Y (fr h r) (p h r)) := by
  let T := realBridge h
  have P : T.PosRel (Lead.tri m r) (p h r) := (domain_data h r).pos3
  obtain ⟨a,b,_⟩ := coordinates h
  have ne (s : m.interval) : Lead.k (low m s.val) ≠ 0 := (Pivot.positive h s.val).ne'
  have f := T.sub (T.sub (T.mul a (P.v 1))
      (T.mul (T.div (three h) a ne) (P.u 3)))
    (T.mul (T.mul (T.mul (three h) a) b) (P.v 2))
  rw [Cubic.Y,mul_div_right_comm]
  exact f

theorem gLower_real (rows : FieldRows h r) :
    (realBridge h).rel (Lead.gLower m r)
      (Cubic.Y (fr h r) (p h r) - δ (GY h r)) := by
  have a := baseG_real h r rows
  rw [base_eq_G h r rows] at a
  have e : Lead.gLower m r = fun s => Lead.wThird m r s - m.D (Lead.G m r) s := by
    funext s
    rw [lower_eq_W h r]
    ring
  rw [e]
  exact (realBridge h).sub (wThird_real h r) (real_rate h a)

theorem yLower_real (rows : FieldRows h r) :
    (realBridge h).rel (Lead.yLower m r)
      (Cubic.Y0 δ (fr h r) (g h r) (p h r)) := by
  have e : Lead.yLower m r = fun s => -m.D (Lead.wThird m r) s :=
    funext fun s => eq_neg_of_add_eq_zero_right (lower_eq_Y h r rows s)
  have a : δ (Cubic.Y (fr h r) (p h r)) + Cubic.Y0 δ (fr h r) (g h r) (p h r) = 0 :=
    (cubic_rows h rows).2.2
  rw [e,eq_neg_of_add_eq_zero_right a]
  exact (realBridge h).neg (real_rate h (wThird_real h r))

end QSR.Integration.Ord.AxisField.Fast
