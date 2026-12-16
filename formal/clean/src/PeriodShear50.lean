import PeriodOrder50

/-! The actual Riccati equation at a time pole of k². The only input
rationality in the shear estimates is that of the shear itself. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Time.ClockPlace
open QSR.Target QSR.LocalJet IsLocalRing Third
open QSR.Integration.Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 230000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {O : ValuationSubring K} {z : K} {c : ℂ} {h : Ready u m}

private theorem inv_small {y : K} (hy : y ∉ O) : Reduces O y⁻¹ 0 := by
  obtain ⟨e,eq,_,zero⟩ := pole_inverse hy
  exact ⟨e,eq_inv_of_mul_eq_one_left eq,zero⟩

private theorem W_mem (h : Ready u m) (hj : j h ∈ IntermediateField.adjoin ℂ {z}) :
    AxisField.Lower.W h ∈ IntermediateField.adjoin ℂ {z} := by
  rw [QSR.Integration.Ord.AxisField.Lower.shear]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) hj

variable (g : ClockPlace O z c)
include g

private theorem small_law (out : k h ^ 2 ∉ O) :
    Reduces O (δ (AxisField.Lower.W h) + algebraMap ℂ K (m.a:ℂ)*algebraMap ℂ K (m.b:ℂ) +
        AxisField.Lower.W h^2 + 2*AxisField.Lower.U h) 0 := by
  have sk := inv_small out
  have sl := (g.base.specialize (m.a:ℂ)).mul (g.base.specialize (m.lam:ℂ))
  have sa := (g.base.specialize (m.a:ℂ)).pow 2
  have term := (sl.mul sk).sub (sa.mul (sk.pow 2))
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,inv_pow,
    ← pow_mul,show 2*2=4 by decide,← div_eq_mul_inv,← div_eq_mul_inv] at term
  rw [AxisField.Lower.shear_law h,sub_add_cancel]
  exact term

theorem shear_pole (hj : j h ∈ IntermediateField.adjoin ℂ {z})
    (out : k h ^ 2 ∉ O) (bad : AxisField.Lower.W h ∉ O) :
    Reduces O (2*AxisField.Lower.U h/(AxisField.Lower.W h)^2) (-1) ∧ AxisField.Lower.U h ∉ O := by
  have sw := inv_small bad
  have nw : AxisField.Lower.W h ≠ 0 := by intro e; exact bad (e.symm ▸ O.zero_mem)
  have mw : (AxisField.Lower.W h)⁻¹ ∈ O := (O.mem_or_inv_mem _).resolve_left bad
  have dw := (g.regular_rate (inv_mem (W_mem h hj)) mw).2
  have ab := (g.base.specialize (m.a:ℂ)).mul (g.base.specialize (m.b:ℂ))
  have pole : Reduces O (2*AxisField.Lower.U h/(AxisField.Lower.W h)^2) (-1) := by
    have e := (((g.small_law out).sub ab).mul (sw.pow 2)).add dw
    have t := e.sub (Reduces.one O)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,zero_sub] at t
    convert t using 1
    rw [Derivation.leibniz_inv,smul_eq_mul]
    field_simp [nw]
    ring
  refine ⟨pole,?_⟩
  intro hu
  have tw := g.base.specialize 2
  rw [map_ofNat,map_ofNat] at tw
  have er := (tw.mul (Reduces.self (O:=O) ⟨_,hu⟩)).mul (sw.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,inv_pow,← div_eq_mul_inv] at er
  exact neg_ne_zero.mpr one_ne_zero (pole.unique er)

theorem shear_limit (hj : j h ∈ IntermediateField.adjoin ℂ {z})
    (out : k h ^ 2 ∉ O) (tiny : Reduces O (AxisField.Lower.U h) 0) :
    ∃ b : ℂ, Reduces O (AxisField.Lower.W h) (putConstant g.base b) ∧ Reduces O (δ (AxisField.Lower.W h)) 0 ∧
      b^2 = -(m.a:ℂ)*m.b := by
  have inside : AxisField.Lower.W h ∈ O := by
    by_contra bad
    obtain ⟨a,e,_⟩ := tiny
    exact (g.shear_pole hj out bad).2 (e ▸ a.property)
  obtain ⟨⟨b,hb⟩,dw⟩ := g.regular_rate (W_mem h hj) inside
  have ab := (g.base.specialize (m.a:ℂ)).mul (g.base.specialize (m.b:ℂ))
  have tw := g.base.specialize 2
  rw [map_ofNat,map_ofNat] at tw
  have eq := (((dw.add ab).add (hb.pow 2)).add (tw.mul tiny)).unique (g.small_law out)
  rw [zero_add,mul_zero,add_zero,← map_mul,← map_pow,← map_add] at eq
  have rel := (map_eq_zero_iff _ (putConstant g.base).injective).mp eq
  refine ⟨b,hb,dw,?_⟩
  linear_combination rel

end QSR.Integration.Ord.AxisField.Time.ClockPlace
