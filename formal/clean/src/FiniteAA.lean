import ScreenZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LiftAA
open FaceZ


noncomputable def uA (h : Ready u m) := torque h / k h^2
noncomputable def vA (h : Ready u m) := (k h/torque h)^2

theorem ratio_eq (h : Ready u m) (n : ℕ) :
    ratio h (2*n+1) (2*n+1+1) = uA h / vA h^n := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  unfold ratio uA vA
  rw [pow_succ,pow_succ,pow_succ,←pow_mul,div_pow]
  field_simp
  ring

theorem finite (fin : CurvatureTwo h) (base : ∀ z ∈ FW1g h, z∈O)
    (st : Reduces O (k h)⁻¹ 0) (nt : torque h≠0) (su : Reduces O (uA h) 0) (sv : Reduces O (vA h) 0) :
    ∃ n : ℕ, n ≠ 0 ∧ Reduces O (vA h^n/uA h) 0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nv : vA h≠0 := pow_ne_zero _ (div_ne_zero nk nt)
  have nu : uA h≠0 := div_ne_zero nt (pow_ne_zero _ nk)
  have mv : vA h∈intrinsic h :=
    pow_mem (div_mem (intrinsic_jets h 0).1 (torsion_mem h)) 2
  obtain ⟨n,hn,a,ha,na,unit,iu⟩ := algebraic_tie67 O nv (fin.2.2.2.1 _ mv)
  have ai : a⁻¹ ∈ O := by
    have r := O.toSubring.mul_mem iu (O.pow_mem (as_member sv) n)
    rwa [mul_inv,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ nv),mul_one] at r
  obtain ⟨j,p,_,s,ns,hp,_,fac⟩ :=
    factor_rat75 (D:=δ) (μ:=0) fin.2.2.1 base (inv_ne_zero nk) st (baseW1g h)
      (fun _ _ => by rw [zero_mul];exact Reduces.zero O)
      (fun _ _ => by rw [zero_mul,zero_div];exact O.zero_mem)
      (inv_mem ha) (inv_ne_zero na) ai
  have nj : j ≠ 0 := by
    rintro rfl
    rw [pow_zero,one_mul] at fac
    have vs := (Reduces.self (⟨_,iu⟩:O)).mul (sv.pow n)
    rw [zero_pow hn,mul_zero] at vs
    change Reduces O ((a*vA h^n)⁻¹*vA h^n) 0 at vs
    rw [mul_inv,mul_assoc,inv_mul_cancel₀ (pow_ne_zero n nv),mul_one,fac] at vs
    exact ns (hp.unique vs)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nj
  have um : (k h)⁻¹^i*p*(a*vA h^n)∈O :=
    O.toSubring.mul_mem (O.toSubring.mul_mem (O.pow_mem (as_member st) i) (as_member hp)) unit
  have e : vA h^n=(k h)⁻¹*((k h)⁻¹^i*p*(a*vA h^n)) := by
    rw [←mul_assoc,←mul_assoc ((k h)⁻¹) ((k h)⁻¹^i) p,←pow_succ',fac.symm,inv_mul_cancel_left₀ na]
  have ku : ((k h)⁻¹)^2 = uA h^2*vA h := by
    unfold uA vA
    field_simp
    ring
  refine ⟨n*2,Nat.mul_ne_zero hn (by decide),?_⟩
  rw [pow_mul,e,mul_pow,ku]
  have z := smulW1f (smulW1f su (as_member sv)) (O.pow_mem um 2)
  convert z using 1
  field_simp
  <;> ring


end LiftAA
end QSR.Integration.Ord.AxisField.Lower
