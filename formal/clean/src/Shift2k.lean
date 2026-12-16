import JointCases150
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
    {h : Ready u m} {O : ValuationSubring K} {η L : K}
    {p t w A J X Y B E : ResidueField O}

theorem shiftB2k (co : ConstantsIn O) (g : Tangent69 h O η) (hx : η*QSR.Integration.Ord.AxisField.Lower.X h=1)
    {s : ℂ} {z P0 : K} (nz : z≠0) (mZ : z∈intrinsic h)
    (hp : P0=η^2*δ (QSR.Integration.Ord.AxisField.Lower.X h)) (mp : P0∈intrinsic h) (rp : Reduces O P0 p)
    (rx : Reduces O (L*(η*δ P0-(-P0*(P0+2)))) X)
    (ry : Reduces O (L*(P0+z⁻¹*η*δ z-(P0+2))) Y)
    (rb : Reduces O (L*(algebraMap ℂ K s*(η*k h^2)*z⁻¹-4*(P0+2))) B)
    (sy : Reduces O (P0+z⁻¹*η*δ z-(P0+2)) 0) :
    Pair74 h O η L B (-4*X-4*(p+2)*Y-p*B) := by
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have mk2 : η*δ (k h) = k h := by
    unfold QSR.Integration.Ord.AxisField.Lower.X at hx
    rw [←mul_div_assoc] at hx
    exact (div_eq_one_iff_eq nk).mp hx
  have me : δ η = -P0 := by
    have a := congrArg δ hx
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,show δ (1:K)=0 by simpa only [Nat.cast_one] using δ.map_natCast 1] at a
    rw [hp]
    linear_combination η*a-δ η*hx
  have t2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have t4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have b := ((((t4.neg.mul rx).sub ((t4.mul (rp.add t2)).mul ry)).sub
    (rp.mul rb)).sub (rb.mul sy))
  rw [mul_zero,sub_zero] at b
  refine ⟨_,sub_mem (mul_mem (mul_mem ((intrinsic h).algebraMap_mem s)
    (mul_mem g.inside (pow_mem mk 2))) (inv_mem mZ)) (mul_mem (natCast_mem _ 4)
    (add_mem mp (natCast_mem _ 2))),rb,?_⟩
  convert b using 1
  simp only [sq, map_sub, map_add,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,
    me,Derivation.map_algebraMap,δ.map_natCast,zero_mul,mul_zero,zero_add,add_zero]
  linear_combination 2*L*(algebraMap ℂ K s)*η*k h*z⁻¹*mk2

end QSR.Integration.Ord.AxisField.Lower
