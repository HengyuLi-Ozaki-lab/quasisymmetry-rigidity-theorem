import Assembly49

/-! The contracted Y equation on the genuine analytic field. The real
identity is differentiated only after the identity R = 0 has been used
on the entire interval. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2200000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem base_eq_G (rows : FieldRows h r) :
    (fun s : m.interval => Lead.baseG (Lead.par m r) (low m s.val)) = Lead.G m r := by
  funext s
  rw [← Lead.contraction r h s,(corrected_zero m ((rows_iff_field h r).mpr rows)).1]
  simp

include h in
theorem lower_eq_W :
    Lead.wThird m r = fun s => m.D (Lead.G m r) s + Lead.gLower m r s := by
  funext s
  rw [show s = Lead.center h s.val from rfl,Lead.center_rate]
  exact Lead.w_split h r (Lead.regular h r) s.val

theorem lower_eq_Y (rows : FieldRows h r) (s : m.interval) :
    m.D (Lead.wThird m r) s + Lead.yLower m r s = 0 := by
  have e : Y m r s.val = 0 := by
    rw [Y,dif_pos s.property]
    exact ((rows_iff_field h r).mpr rows).2.1 s
  rw [show s = Lead.center h s.val from rfl,Lead.center_rate]
  exact (Lead.y_split h r (Lead.regular h r) s.val).symm.trans e

theorem physical_y (rows : FieldRows h r) {x g y : K}
    (tx : (realBridge h).rel (fun s => Lead.baseG (Lead.par m r) (low m s.val)) x)
    (tg : (realBridge h).rel (Lead.gLower m r) g)
    (ty : (realBridge h).rel (Lead.yLower m r) y) :
    δ (δ x) + δ g + y = 0 := by
  rw [base_eq_G h r rows] at tx
  have wp := (realBridge h).add (real_rate h tx) tg
  rw [← lower_eq_W h r] at wp
  rw [← Derivation.map_add]
  exact (realBridge h).vanish ((realBridge h).add (real_rate h wp) ty) (lower_eq_Y h r rows)

end QSR.Integration.Ord.AxisField.Fast
