import ChartW4j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 14000000
set_option maxRecDepth 74000
set_option Elab.async false
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}
open Drift4d
variable {σ : ℕ → K}
theorem trueSpeeds {t x z p U V T H g d : K} {R : Subring K}
    (field : Drift4d.Field r t x z p U V T H)
    (eq : Drift4d.D r (A*d) = -(A*d)) (na : A≠0) (nd : d≠0)
    (md : d∈R)
    (ig : g⁻¹∈R) (ng : g≠0) (et : E=t*g^2)
    (mx : x/(A*d)∈R) (mz : z/(A*d)∈R) (mp : p/(A*d)∈R)
    (sp : U/(A*d)∈R ∧ V/(A*d)∈R ∧ T/(A*d)∈R) :
    Next R A E (Drift4d.D r (x/(A*d))) ∧
    Next R A E (Drift4d.D r (z/(A*d))+x/(A*d)) ∧ Next R A E (Drift4d.D r (p/(A*d))) := by
  have l : E * (g⁻¹)^2 = t := by rw [et];field_simp
  have m := R.pow_mem ig 2
  have dx : Next R A E (Drift4d.D r (x/(A*d))) := by
    refine ⟨_, R.mul_mem (R.neg_mem (R.mul_mem md (R.add_mem (R.add_mem mp mp) mz))) mx,
      _,R.mul_mem m sp.1,?_⟩
    rw [←mul_assoc E,l,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,field.dx,eq]
    simp only [smul_eq_mul,←inv_pow]
    field_simp;ring
  have dz : Next R A E (Drift4d.D r (z/(A*d))+x/(A*d)) := by
    refine ⟨_, R.mul_mem (R.neg_mem (R.mul_mem md (R.add_mem mp mz))) mz,
      _,R.mul_mem m sp.2.1,?_⟩
    rw [←mul_assoc E,l,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,field.dz,eq]
    simp only [smul_eq_mul,←inv_pow]
    field_simp;ring
  have dp : Next R A E (Drift4d.D r (p/(A*d))) := by
    refine ⟨_, R.mul_mem (R.neg_mem (R.mul_mem md (R.add_mem (R.add_mem mp mz) mx))) mp,
      _,R.mul_mem m sp.2.2,?_⟩
    rw [←mul_assoc E,l,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,field.dp,eq]
    simp only [smul_eq_mul,←inv_pow]
    field_simp;ring
  exact ⟨dx,dz,dp⟩

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

