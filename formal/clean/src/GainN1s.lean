import JointCases155
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {e : K}

theorem gainN1s (g : MovingW0j h O e 1) {b : K}
    (mb : b∈intrinsic h) (small : Reduces O (b/e) 0)
    (err : (e*δ b+b)/e^2∈O) : b/e^2∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have ne := g.ne
  apply Classical.byContradiction
  intro bad
  have nb : b≠0 := by intro a;rw [a,zero_div] at bad;exact bad O.zero_mem
  obtain ⟨c,t,_,s⟩ := pole_inverse bad
  have se : Reduces O (e^2/b) 0 := by rw [←inv_div];exact ⟨c,eq_inv_of_mul_eq_one_left t,s⟩
  have lv : Reduces O (e*δ b/b) (-1) := by
    have dv := (smulW1f se err).sub (Reduces.one O)
    rw [zero_sub] at dv
    convert dv using 1
    field_simp
    ring
  have dv := lv.sub (ratesN1q g).1
  rw [sub_self,show e*δ b/b-e*δ e/e=e*δ (b/e)/(b/e) by
    simp only [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul]
    field_simp
    ring] at dv
  exact nonzeroIW1i (g.strict _ (div_mem mb g.me) (div_ne_zero nb ne) small _ dv) (neg_zero)

end QSR.Integration.Ord.AxisField.Lower
