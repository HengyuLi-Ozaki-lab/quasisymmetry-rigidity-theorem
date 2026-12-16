import RatesW1m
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

variable {x y z D : ResidueField O} {γ v : K}

noncomputable def zkW1m (h : Ready u m) := (U h)⁻¹*k h^4/(2*(realInclusion m.a)^2)
noncomputable def xkW1m (h : Ready u m) := (U h)⁻¹*X h
noncomputable def ykW1m (h : Ready u m) := (U h)⁻¹*δ (inc (torsion h))/inc (torsion h)

theorem etaRateW1m (nu : U h ≠ 0) : δ ((U h)⁻¹)=2*xkW1m h-ykW1m h := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have na : algebraMap ℂ K (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nt : inc (torsion h)≠0 := by
    intro e
    apply nu
    rw [U,e,mul_zero,zero_div]
  have eta : (U h)⁻¹=(k h)^2/(algebraMap ℂ K (m.a:ℂ)*inc (torsion h)) := by rw [U,inv_div]
  unfold xkW1m ykW1m X
  rw [eta,div_eq_mul_inv (k h^2)]
  simp only [Derivation.leibniz,Derivation.leibniz_inv,Derivation.leibniz_pow,Derivation.map_algebraMap,
    smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,mul_zero,add_zero,mul_inv_rev]
  norm_num
  field_simp
  ring

theorem zRateW1m (nu : U h ≠ 0) : timeW1m (U h)⁻¹ (zkW1m h) =
    (6*xkW1m h-ykW1m h)*zkW1m h := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have mc : δ (realInclusion m.a)=0 := Derivation.map_algebraMap δ (m.a:ℂ)
  unfold zkW1m timeW1m
  simp only [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,Derivation.leibniz_pow,
    smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,mul_zero,add_zero,zero_add,etaRateW1m nu,
    derivative_numeral δ 2,mc]
  unfold xkW1m X
  norm_num
  have kx : k h*(k h)⁻¹=1 := mul_inv_cancel₀ nk
  simp only [div_eq_mul_inv]
  linear_combination -4*(U h)⁻¹^2*k h^3*δ (k h)*(2*(realInclusion m.a)^2)⁻¹*kx

theorem memW1m (h : Ready u m) :
    (U h)⁻¹∈intrinsic h ∧ xkW1m h∈intrinsic h ∧ ykW1m h∈intrinsic h ∧ W h∈intrinsic h := by
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  obtain ⟨mk,mw,mu,mx⟩ := first_coords h
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have na : algebraMap ℂ K (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have mt : inc (torsion h)∈intrinsic h := by
    have d := div_mem (mul_mem (low mu) (pow_mem (low mk) 2)) ((intrinsic h).algebraMap_mem (m.a:ℂ))
    rw [U,div_mul_cancel₀ _ (pow_ne_zero _ nk),mul_div_cancel_left₀ _ na] at d
    exact d
  have me := inv_mem (low mu)
  exact ⟨me,mul_mem me (low mx),div_mem (mul_mem me (intrinsic_stable h _ mt)) mt,low mw⟩

end QSR.Integration.Ord.AxisField.Lower
