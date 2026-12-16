import JetW1d
import DataW1d
import ReductionW1d
import SubW1d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {ε : K} 

private theorem bandW1d (co : ConstantsIn O)
    {κ : ResidueField O} (rk : Reduces O (k h) κ) (nk : κ ≠ 0)
    (se : Reduces O ε 0) {l n b : ℕ}
    (base : Basis59 O ε 1 (symbol55 h r) l 0)
    (lim : n < 99) (P p : Term55) (zero : read55 h r P=0)
    (ok : check59 l n b (runCode (.sub P p)) = true) :
    Reduces O (ε^(n+1)*read55 h r p) 0 := by
  have u : Reduces O (Pack.basis (symbol55 h r)) (κ*putConstant co (m.a:ℂ)) :=
    rk.mul (co.specialize (m.a:ℂ))
  have nz : κ*putConstant co (m.a:ℂ) ≠ 0 :=
    mul_ne_zero nk ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  have t := (data_band co (as_member se) base u nz (runCode_spec h r _) ok lim).neg
  change Band O ε 1 0 n b (-(read55 h r P-read55 h r p)) at t
  rw [zero,zero_sub,neg_neg] at t
  have m := t.mem
  change ε^n*(1:K)^b*read55 h r p ∈ O at m
  rw [one_pow,mul_one] at m
  have q := se.mul (Reduces.self (⟨_,m⟩:O))
  rw [zero_mul] at q
  rw [pow_succ',mul_assoc]
  exact q

theorem lawW1d (rows : FieldRows h r) (curve : CurveFastW1b h) (clock : ClockW1c h)
    (inc : ∀ z ∈ Positions h, z ∈ O) (out : X h ∉ O)
    (du : δ (k h^3*(δ (j h)/δ (k h)))=0) (co : ConstantsIn O) :
    let a := putConstant co (m.a:ℂ)
    let b := putConstant co (m.b:ℂ)
    let ε := (δ (k h))⁻¹
    let U := k h^3*(δ (j h)/δ (k h))
    ∃ y z u k₁ j₁ : ResidueField O, Reduces O (ε^2*(k h*δ^[2] (k h))) y ∧
      Reduces O (ε^3*(k h^2*δ^[3] (k h))) z ∧ Reduces O U u ∧
      Reduces O (k h) k₁ ∧ Reduces O (j h) j₁ ∧ z= -y^2+7*y-5 ∧
      QW1d a u (2*k₁^2*j₁+u) (a^2*(2*k₁^2*j₁+u)^2+4*a*b*k₁^4) (y-1) (3*y-5) := by
  intro a b ε U
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨_,jets⟩ := clock O inc out
  obtain ⟨closed,cent⟩ := curve
  obtain ⟨bad,_,κ,c,rk,rc,nk,nc,non⟩ := cent O inc out
  obtain ⟨mk,mw⟩ := positions_mem h
  have mj := (shear_first h mk mw).1
  let D := fun a : K => δ a/δ (k h)
  let q := D (j h)
  have rq : Reduces O (k h^3*q) (κ^3*c) := (rk.pow 3).mul rc
  obtain ⟨e,one,_,s⟩ := pole_inverse bad
  have se : Reduces O ε 0 := ⟨e,eq_inv_of_mul_eq_one_left one,s⟩
  have dk : δ (k h) ≠ 0 := right_ne_zero_of_mul (one.trans_ne one_ne_zero)
  have unit : ε*δ (k h)=1 := inv_mul_cancel₀ dk
  have defn (a : K) : δ a=D a*δ (k h) := (div_mul_cancel₀ _ dk).symm
  have jet (n : ℕ) : ε^(n+1)*(k h^n*δ^[n+1] (k h)) ∈ O := by
    rw [mul_left_comm]
    exact O.toSubring.mul_mem (O.pow_mem (as_member rk) n) (jets _).1
  have j2 : ε^2*(k h*δ^[2] (k h)) ∈ O := by simpa only [pow_one] using jet 1
  have ry := Reduces.self (⟨_,j2⟩:O)
  have rz := Reduces.self (⟨_,jet 2⟩:O)
  have rt := Reduces.self (⟨_,jet 3⟩:O)
  have ux : k h^3*δ (j h) = U*δ (k h) := by
    unfold U
    rw [mul_assoc,div_mul_cancel₀ _ dk]
  obtain ⟨vy,vz,vt⟩ := jetsW1d du ux
  have vanish : read55 h r F_hW1c = 0 :=
    cancelW1d (x:=δ (k h)) (y:=k h*δ^[2] (k h)) (z:=k h^2*δ^[3] (k h))
      (t:=k h^3*δ^[4] (k h)) ux vy vz vt
  have ru : Reduces O (ε*(k h^3*δ (j h))) (κ^3*c) := by
    rw [ux,mul_left_comm,unit,mul_one]
    exact rq
  obtain ⟨rV,rW,rR⟩ := scaledW1d co rq unit ry rz rt vy vz vt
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
  have p := bandW1d h r co rk nk se (base 3 (by decide)) (n:=3) (b:=2)
    (by decide) F_PW1c F_pW1c zp checkFPW1c

  have zp' : read55 h r Q_DW1d = 0 := by
    change realInclusion m.a*k h^5*δ (read55 h r originalP59) = 0
    rw [p0,map_zero,mul_zero]
  have zh' : read55 h r Q_HW1d = 0 := by
    change 12*realInclusion m.a*k h*(read55 h r F_HW1c-read55 h r F_hW1c)-
      _*read55 h r F_PW1c=0
    rw [zh,vanish,zp,sub_zero,mul_zero,mul_zero,sub_zero]
  have p' := bandW1d h r co rk nk se (base 4 (by decide)) (n:=4) (b:=3)
    (by decide) Q_DW1d Q_rW1d zp' checkDW1d
  have h' := bandW1d h r co rk nk se (base 4 (by decide)) (n:=3) (b:=3)
    (by decide) Q_HW1d Q_gW1d zh' checkHW1d
  have h₁ : Reduces O (ε^5*read55 h r F_hW1c) 0 := by
    rw [vanish,mul_zero]
    exact Reduces.zero O
  have rx : Reduces O (ε*δ (k h)) 1 := by rw [unit];exact Reduces.one _
  obtain ⟨pa,ha⟩ := finiteRedW1c (k:=k h) (y:=δ^[2] (k h)) (z:=δ^[3] (k h)) (t:=δ^[4] (k h))
    (X:=δ (j h)) (Y:=δ^[2] (j h)) (Z:=δ^[3] (j h)) (T:=δ^[4] (j h)) co rx ry rz rt ru rV rW rR p h₁
  have rj := Reduces.self (⟨_,inc _ mj⟩:O)
  have ra : Reduces O (realInclusion m.a) a := co.specialize _
  have rb : Reduces O (realInclusion m.b) b := co.specialize _
  have both := redW1d co rx ry rz rt ru rV rW rR ra rb rk rj p' h'
  exact ⟨_,_,_,_,_,ry,rz,rq,rk,rj,subW1d non pa both⟩

end QSR.Integration.Ord.AxisField.Lower
