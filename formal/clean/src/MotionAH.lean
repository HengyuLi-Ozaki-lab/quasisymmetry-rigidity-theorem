import ValueAH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShiftedAH
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


theorem lrate (dt : Pair74 h O η 1 t (4*t)) (nt : t≠0) (s : ℂ) (co : ConstantsIn O) :
    Pair74 h O η 1 (putConstant co s/t^2) (-8*(putConstant co s/t^2)) := by
  have sq : Pair74 h O η 1 (t^2) (8*t^2) := by convert dt.times dt using 1 <;> ring
  convert divPair79 (Pair74.cst co s) sq (pow_ne_zero _ nt) using 1
  field_simp
  <;> ring

theorem motion {L₀ : ResidueField O}
    (ne : η ≠ 0) (de : δ η= -(First2z.P h)) (mi : η ∈ intrinsic h)
    (rp : Reduces O (First2z.P h) (-2))
    (dn : Pair74 h O η 1 n ((2-n)*n))
    (dw : Pair74 h O η 1 w 0) (dt : Pair74 h O η 1 t (4*t))
    (dl : Pair74 h O η 1 L₀ (-8*L₀)) :
    Pair74 h O η (η⁻¹) (mu n t w L₀) (dm n t w L₀) := by
  have pe : Pair74 h O η (η⁻¹) 1 2 := by
    refine ⟨η,mi,by rw [inv_mul_cancel₀ ne];exact Reduces.one O,?_⟩
    rw [inv_mul_cancel₀ ne,one_mul,de]
    simpa only [neg_neg] using rp.neg
  have pn := CubicI.pn h O η
  unfold mu dm
  convert ((((negPair74 ((pn 128).times dl)).times dn).add
      (negPair74 (dt.times (dn.add (pn 6))))).add
      (dw.times (((pn 10).times dn).add (negPair74 (pn 20))))).times pe using 1 <;>
    push_cast <;> ring

theorem dmu {x : K} {l d : ResidueField O}
    (g : Tangent69 h O η) (mx : x∈intrinsic h)
    (dp : Pair74 h O η (η⁻¹) l d) (hx : Reduces O (x/η) l) :
    Reduces O ((η*δ x)/η) d := by
  rw [div_eq_inv_mul] at hx
  rw [div_eq_inv_mul,←mul_assoc]
  exact replace2g g dp mx hx

theorem unscale {x y : K} {a b : ResidueField O}
    (rx : Reduces O x a) (na : a≠0) (rp : Reduces O (x*y/η) (a*b)) :
    Reduces O (y/η) b := by
  have e := rp.div rx na
  rwa [mul_div_cancel_left₀ _ na,div_right_comm,mul_div_cancel_left₀ _ (rx.nonzero na)] at e

end QSR.Integration.Ord.AxisField.Lower.ShiftedAH
