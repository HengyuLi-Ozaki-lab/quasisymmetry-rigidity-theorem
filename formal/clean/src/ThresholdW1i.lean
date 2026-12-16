import BranchesW1i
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

variable {R : ResidueField O}

theorem thresholdW1i (r : Remaining) (rows : FieldRows h r) (g : MovingW1i h O η R)
    (pu : U h∉O) : X h/(k h)^2 ∉ O ∧ Reduces O (η*(k h)^2) 0 ∧ PosIW1i (R-2) := by
  have co : ConstantsIn O := fun z => g.base _ ((FW1g h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  have mw : W h∈FW1g h := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1))
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have bad : X h/(k h)^2 ∉ O := by
    intro inx
    rw [div_eq_inv_mul] at inx
    have ok : ((k h)^2)⁻¹*k h∈O := by
      rw [show ((k h)^2)⁻¹*k h=(k h)⁻¹ by field_simp <;> ring]
      exact as_member g.st
    have iv := boundW1i r rows g (inv_ne_zero (pow_ne_zero 2 nk)) ok inx
    rw [V76,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 nk),one_mul,S74] at iv
    have mq : q68 h∈O := O.toSubring.mul_mem (co _) (co _)
    have dw := O.toSubring.sub_mem iv (O.toSubring.add_mem mq (O.pow_mem (g.base _ mw) 2))
    rw [add_sub_cancel_left] at dw
    have t := O.toSubring.sub_mem (shearIW1i h g.base g.st) dw
    rw [add_sub_cancel_left] at t
    exact pu (divideW1f g.base (show (2:K)∈FW1g h from natCast_mem _ 2) two_ne_zero t)
  obtain ⟨c,one,_,s⟩:=pole_inverse bad
  have sm : Reduces O (η*k h^2) 0 := by
    refine ⟨c,?_,s⟩
    rw [eq_inv_of_mul_eq_one_left g.one,←div_eq_inv_mul,←inv_div]
    exact eq_inv_of_mul_eq_one_left one
  refine ⟨bad,sm,?_⟩
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have ok : η*δ (η*k h^2)/(η*k h^2)=δ η+2*(η*X h) := by
    have ne := g.ne
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_pow,smul_eq_mul,X]
    norm_num
    field_simp
    ring
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have q : Reduces O (η*δ (η*k h^2)/(η*k h^2)) (-R+2) := by
    rw [ok,g.one,mul_one];exact g.de.add two
  have e := g.strict _ (mul_mem g.me (pow_mem mk 2)) (mul_ne_zero g.ne (pow_ne_zero 2 nk)) sm _ q
  rwa [show -(-R+2)=R-2 by ring] at e

end QSR.Integration.Ord.AxisField.Lower
