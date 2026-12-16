import Terms30

noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2300000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem coeff : Coeff h r := by
  have hk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have ⟨km,jm⟩ : k h ∈ L h 1 ∧ j h ∈ L h 1 := pair_mem δ (k h) (j h) (show 0 ≤ 1 by decide)
  have ⟨dk,dj⟩ : δ (k h) ∈ L h 1 ∧ δ (j h) ∈ L h 1 := pair_mem δ (k h) (j h) (le_refl 1)
  have a : (fr h r).a ∈ L h 1 := (L h 1).algebraMap_mem (m.a:ℂ)
  have b : (fr h r).b ∈ L h 1 := (L h 1).algebraMap_mem (m.b:ℂ)
  have l : (domainParams h r).lam ∈ L h 1 := (L h 1).algebraMap_mem (m.lam:ℂ)
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have tau : (fr h r).τ () ∈ L h 1 :=
    sub_mem (div_mem (add_mem (sub_mem (div_mem a (pow_mem km 2))
      (mul_mem (pow_mem km 2) (add_mem (add_mem b (mul_mem a (pow_mem jm 2))) dj))) l)
      two) (div_mem a (pow_mem km 2))
  have dinv : δ (1/k h) ∈ L h 1 := by
    rw [deriv_div δ _ _ hk,Derivation.map_one_eq_zero,zero_mul,one_mul,zero_sub]
    exact div_mem (neg_mem dk) (pow_mem km 2)
  have dkj : δ (k h*j h) ∈ L h 1 := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem km dj) (mul_mem jm dk)
  obtain ⟨x,y⟩ := magnetic_columns (domainParams h r) () hk (δ.map_zero)
  refine ⟨hk,km,jm,dk,dj,tau,a,b,?_,?_⟩
  · rw [fr,x]
    exact ⟨one_mem _,sub_mem dinv (mul_mem tau (mul_mem km jm)),
      add_mem (add_mem dkj (div_mem tau km)) (mul_mem b km)⟩
  · rw [fr,y]
    exact ⟨zero_mem _,sub_mem (mul_mem (neg_mem tau) km) (div_mem a km),
      sub_mem dk (mul_mem a (mul_mem km jm))⟩

end QSR.Integration.Ord.AxisField.Third
