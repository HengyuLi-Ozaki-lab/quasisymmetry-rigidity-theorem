import CalcW1f
import FormsW1f
import TailW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {ε : K} 

private theorem bandW1f (co : ConstantsIn O)
    {κ : ResidueField O} (rk : Reduces O (k h) κ) (nk : κ ≠ 0)
    (se : Reduces O ε 0) {l n b : ℕ}
    (base : Basis59 O ε 1 (symbol55 h r) l 0)
    (lim : n < 99) (P p : Term55) 
    (ok : check59 l n b (runCode (.sub P p)) = true) :
    Reduces O (ε^(n+1)*(read55 h r p-read55 h r P)) 0 := by
  have u : Reduces O (Pack.basis (symbol55 h r)) (κ*putConstant co (m.a:ℂ)) :=
    rk.mul (co.specialize (m.a:ℂ))
  have nz : κ*putConstant co (m.a:ℂ) ≠ 0 :=
    mul_ne_zero nk ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  have t := (data_band co (as_member se) base u nz (runCode_spec h r _) ok lim).neg
  change Band O ε 1 0 n b (-(read55 h r P-read55 h r p)) at t
  rw [neg_sub] at t
  have m := t.mem
  change ε^n*(1:K)^b*(read55 h r p-read55 h r P) ∈ O at m
  rw [one_pow,mul_one] at m
  have q := se.mul (Reduces.self (⟨_,m⟩:O))
  rw [zero_mul] at q
  rw [pow_succ',mul_assoc]
  exact q

theorem physicalW1f (rows : FieldRows h r) (curve : CurveFastW1b h) (clock : ClockW1c h)
    (inc : ∀ z ∈ Positions h, z ∈ O) (out : X h ∉ O) (co : ConstantsIn O) :
    let a := realInclusion m.a
    let b := realInclusion m.b
    let ε := (δ (k h))⁻¹
    let U := ε*(k h^3*δ (j h))
    let V := ε^2*(k h^4*δ^[2] (j h))
    let W := ε^3*(k h^5*δ^[3] (j h))
    let R := ε^4*(k h^6*δ^[4] (j h))
    let y := ε^2*(k h*δ^[2] (k h))
    let z := ε^3*(k h^2*δ^[3] (k h))
    let t := ε^4*(k h^3*δ^[4] (k h))
    Reduces O (2*k h*δ (k h)*Pf1 U V W y z+Lf1 a b (k h) (j h) U V W y z) 0 ∧
    Reduces O (12*a*k h*δ (k h)*Hf1 U V W R y z t+Gf1 a b (k h) (j h) U V W R y z t) 0 := by
  intro a b ε U V W R y z t
  obtain ⟨_,jets⟩ := clock O inc out
  obtain ⟨closed,cent⟩ := curve
  obtain ⟨bad,_,κ,c,rk,rc,nk,nc,non⟩ := cent O inc out
  obtain ⟨mk,mw⟩ := positions_mem h
  have mj := (shear_first h mk mw).1
  obtain ⟨e,one,_,s⟩ := pole_inverse bad
  have se : Reduces O ε 0 := ⟨e,eq_inv_of_mul_eq_one_left one,s⟩
  have dk : δ (k h) ≠ 0 := right_ne_zero_of_mul (one.trans_ne one_ne_zero)
  have unit : ε*δ (k h)=1 := inv_mul_cancel₀ dk
  have base (l : ℕ) (ll : 1 ≤ l) : Basis59 O ε 1 (symbol55 h r) l 0 := by
    apply basisW1c h r co (as_member rk) (inc _ mj) ll
    intro n _ _
    change ε^n*(1:K)^(n-1)*δ^[n] (k h) ∈ O ∧ ε^n*(1:K)^(n-1)*δ^[n] (j h) ∈ O
    simp only [one_pow,mul_one]
    exact jets n
  have p0 : read55 h r originalP59 = 0 := rowP_zero h r rows
  have h0 : read55 h r originalH59 = 0 := hstar_read h r rows
  have zp : read55 h r F_PW1c = 0 := by
    change realInclusion m.a*k h^4*read55 h r originalP59 = 0
    rw [p0,mul_zero]
  have zh : read55 h r F_HW1c = 0 := by
    change k h^5*read55 h r originalH59+read55 h r F_uW1c*read55 h r F_PW1c = 0
    rw [h0,zp,mul_zero,mul_zero,zero_add]
  have el : read55 h r leftW1f= -(2*k h*read55 h r F_pW1c) := by
    change 2*k h*(read55 h r F_PW1c-read55 h r F_pW1c)=_
    rw [zp,zero_sub,mul_neg]
  have eh : read55 h r Q_HW1d= -(12*a*k h*read55 h r F_hW1c) := by
    change 12*realInclusion m.a*k h*(read55 h r F_HW1c-read55 h r F_hW1c)-
      _*read55 h r F_PW1c=_
    rw [zh,zp,zero_sub,mul_zero,sub_zero,mul_neg]
  have p := bandW1f h r co rk nk se (base 3 (by decide)) (n:=2) (b:=2)
    (by decide) leftW1f tailW1f checkTailW1f
  have q := bandW1f h r co rk nk se (base 4 (by decide)) (n:=3) (b:=3)
    (by decide) Q_HW1d Q_gW1d checkHW1d
  rw [el,sub_neg_eq_add,add_comm (read55 h r tailW1f)] at p
  rw [eh,sub_neg_eq_add,add_comm (read55 h r Q_gW1d)] at q
  obtain ⟨e1,e2⟩ := normW1f (a:=a) (b:=b) (k:=k h) (j:=j h) (y:=k h*δ^[2] (k h))
    (z:=k h^2*δ^[3] (k h)) (t:=k h^3*δ^[4] (k h)) (u:=k h^3*δ (j h))
    (V:=k h^4*δ^[2] (j h)) (W:=k h^5*δ^[3] (j h)) (R:=k h^6*δ^[4] (j h)) unit
  unfold U V W R y z t
  rw [←e1,←e2]
  exact ⟨p,q⟩

end QSR.Integration.Ord.AxisField.Lower
