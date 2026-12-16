import InitialAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LastAF
open FaceZ





open SmallAB Equal0v EqualAD ConstAE
variable {co : ConstantsIn O} {r : Remaining} {w x d t : ResidueField O}

theorem physics (r : Remaining) (rows : FieldRows h r) (g : TangentT1 h O)
    (sk : Reduces O (k h)⁻¹ 0)
    (h0 : ConstantEnd h r co w x d t (-1)) (p : Outcome m r co w x d (-1) (2/3)) :
    Reduces O (k h * (4 * realInclusion m.a * topR (q68 h) (W h) (X h) (speed h) ((torque h/k h)^2) (δ (X h)) (δ (speed h))) + readW0q h r tailR) 0 ∧
    Reduces O (torque h * topH (q68 h) (W h) (X h) (speed h) ((torque h/k h)^2) (δ (X h)) (δ (speed h)) + readW0q h r tailH) 0 ∧
    Reduces O (k h * (16 * (realInclusion m.a)^2 * topJ (q68 h) (W h) (X h) (speed h) ((torque h/k h)^2) (δ (X h)) (δ (speed h))) + readW0q h r tailJ) 0 := by
  obtain ⟨hr,hh,hj⟩ := initial r rows g co (as_member h0.rw) sk (as_member h0.rt)
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nz := (div_ne_zero_iff.mp (h0.rt.nonzero h0.nt)).1
  have f : δ (torque h)/k h=(torque h/k h)*speed h := by
    unfold speed
    field_simp <;> ring
  have j : δ (δ (torque h))/k h=(torque h/k h)*(δ (speed h)+speed h^2) := by
    rw [speedRate,sub_add_cancel]
    field_simp <;> ring
  have l := labels p
  have ap := congrArg (algebraMap ℂ K) l.hp
  have aq := congrArg (algebraMap ℂ K) l.hq
  have ar := congrArg (algebraMap ℂ K) l.hr
  simp only [map_mul,map_sub,map_zero,map_ofNat] at ap aq ar
  have gone := vanish h0 p
  rw [readR, f, j] at hr
  rw [readH, f, j, downHead, ←mul_assoc, mul_div_cancel₀ _ nk] at hh
  rw [readJ, f, j] at hj
  have ofr (z:ℝ) : realInclusion z=algebraMap ℂ K (z:ℂ) := rfl
  simp only [label,ofr] at hr
  simp only [expr,ofr] at hj
  rw [radialHead ap aq ar] at hr
  rw [exact0,exact1,exact2,exact3,exact4,exact5,exact6] at hj
  simp only [co0,co1,co2,pol0,pol1,pol2,map_mul,map_ofNat,map_neg,map_pow,map_sub,map_add] at hj
  have v := higherHead ap aq ar (algebraMap ℂ K (co3 m r)) (algebraMap ℂ K (co4 m r))
    (algebraMap ℂ K (co5 m r)) (algebraMap ℂ K (co6 m r)) (W h) (X h) (speed h)
    (torque h/k h) (δ (X h)) (δ (speed h))
  unfold pol0 pol1 pol2 at v
  erw [gone,add_zero] at v
  rw [v] at hj
  exact ⟨hr,hh,hj⟩

end LastAF
end QSR.Integration.Ord.AxisField.Lower
