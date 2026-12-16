import ActualAC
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
namespace SmallAC
open FaceZ




theorem tie (fin : CurvatureTwo h) (base : ∀ z ∈ FW1g h, z∈O)
    (st : Reduces O (k h)⁻¹ 0) (mt : torque h∉O) :
    ∃ (n j : ℕ) (q : ResidueField O), n≠0 ∧ q≠0 ∧ Reduces O (ratio h n j) q := by
  have nt : torque h≠0 := by intro eq;rw [eq] at mt;exact mt O.zero_mem
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have tm : Reduces O (torque h)⁻¹ 0 := by
    obtain ⟨e,eq,_,v⟩ := pole_inverse mt
    exact ⟨e,eq_inv_of_mul_eq_one_left eq,v⟩
  obtain ⟨n,hn,a,ha,na,unit,iu⟩ := algebraic_tie67 O nt (fin.2.2.2.1 _ (torsion_mem h))
  have ai : a∈O := by
    have r := O.toSubring.mul_mem unit (O.pow_mem (as_member tm) n)
    rwa [inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ nt),mul_one] at r
  obtain ⟨j,p,_,s,ns,hp,_,fac⟩ :=
    factor_rat75 (D:=δ) (μ:=0) fin.2.2.1 base (inv_ne_zero nk) st (baseW1g h)
      (fun _ _ => by rw [zero_mul];exact Reduces.zero O)
      (fun _ _ => by rw [zero_mul,zero_div];exact O.zero_mem) ha na ai
  have datum (z : K) (mz : z∈O) : ∃ v, Reduces O z v := ⟨_,Reduces.self (⟨_,mz⟩:O)⟩
  obtain ⟨z,rz⟩ := datum _ unit
  obtain ⟨v,rv⟩ := datum _ iu
  have one := rz.mul rv
  rw [mul_inv_cancel₀ (mul_ne_zero na (pow_ne_zero _ nt))] at one
  have nz : z≠0 := left_ne_zero_of_mul ((one.unique (Reduces.one O)).symm ▸ (one_ne_zero : (1:ResidueField O)≠0))
  refine ⟨n,j,z/s,hn,div_ne_zero nz ns,?_⟩
  have u := rz.div hp ns
  have e : a*torque h^n / p=ratio h n j := by
    rw [fac,ratio,inv_pow]
    have np := hp.nonzero ns
    field_simp
    <;> ring
  rwa [e] at u

end SmallAC
end QSR.Integration.Ord.AxisField.Lower
