import ElimCenter68
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

theorem ind74 {F : Type} [Field F] [Algebra ℂ F] (c : ℂ)
    {w v : F} (ind : AlgebraicIndependent ℂ ![w,v]) :
    160*(4*algebraMap ℂ F c+7*w^2)-8640*(-2*v) ≠ 0 := by
  obtain ⟨nw,O,co,hc,hv⟩ := elim_center68 c ind
  letI : CharZero (ResidueField O) := co.characteristic
  have num (n : ℕ) : Reduces O (n:F) (n:ResidueField O) :=
    ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have p := ((num 160).mul (((num 4).mul hc).add (num 7))).sub ((num 8640).mul ((num 2).neg.mul hv))
  simp only [Nat.cast_ofNat] at p
  intro e
  have z : 160 * (4 * (algebraMap ℂ F c * w⁻¹ ^ 2) + 7) -
      8640 * (-2 * (v * w⁻¹ ^ 2)) = 0 := by
    rw [inv_pow,← div_eq_mul_inv,← div_eq_mul_inv]
    field_simp
    linear_combination e
  rw [z] at p
  have bad := p.unique (Reduces.zero O)
  norm_num at bad

end QSR.Integration.Ord.AxisField.Lower
