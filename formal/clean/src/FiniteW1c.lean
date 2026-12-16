import AssemblyW1c
import FaceDataW1c
import ReductionW1c
import ChainW1c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 52000000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {ε : K} 

private theorem finite_lowW1c (co : ConstantsIn O)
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

def curvedFaceW1c (O : ValuationSubring K) : Prop :=
  let D := fun a : K => δ a/δ (k h)
  let q := D (j h)
  let ε := (δ (k h))⁻¹
  ∃ u d f m y z : ResidueField O,
    Reduces O (k h^3*q) u ∧ Reduces O (k h^4*D q) d ∧
    Reduces O (k h^5*D (D q)) f ∧ Reduces O (k h^6*D (D (D q))) m ∧
    Reduces O (ε^2*(k h*δ^[2] (k h))) y ∧
    Reduces O (ε^3*(k h^2*δ^[3] (k h))) z ∧
    u ≠ 0 ∧ 4+u^2 ≠ 0 ∧ FaceW1c u d f m y z

theorem finiteW1c (rows : FieldRows h r) (curve : CurveFastW1b h) (clock : ClockW1c h)
    (inc : ∀ z ∈ Positions h, z ∈ O) (out : X h ∉ O) : curvedFaceW1c h O := by
  obtain ⟨_,jets⟩ := clock O inc out
  obtain ⟨closed,cent⟩ := curve
  obtain ⟨bad,_,κ,c,rk,rc,nk,nc,non⟩ := cent O inc out
  have co : ConstantsIn O := fun z => inc _ ((Positions h).algebraMap_mem z)
  obtain ⟨mk,mw⟩ := positions_mem h
  have mj := (shear_first h mk mw).1
  let ε := (δ (k h))⁻¹
  let D := fun a : K => δ a/δ (k h)
  let q := D (j h)
  have mq : q ∈ Positions h := closed _ mj
  have md : D q ∈ Positions h := closed _ mq
  have mf : D (D q) ∈ Positions h := closed _ md
  have mm : D (D (D q)) ∈ Positions h := closed _ mf
  have rq : Reduces O (k h^3*q) (κ^3*c) := (rk.pow 3).mul rc
  have rd := (rk.pow 4).mul (Reduces.self (⟨_,inc _ md⟩:O))
  have rf := (rk.pow 5).mul (Reduces.self (⟨_,inc _ mf⟩:O))
  have rm := (rk.pow 6).mul (Reduces.self (⟨_,inc _ mm⟩:O))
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
  obtain ⟨ru,rV,rW,rR⟩ := finite_chainW1c (k:=k h) (j:=j h) (ε:=ε) co unit
    (defn _) (defn q) (defn (D q)) (defn (D (D q))) rq rd rf rm ry rz rt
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
  have p := finite_lowW1c h r co rk nk se (base 3 (by decide)) (n:=3) (b:=2)
    (by decide) F_PW1c F_pW1c zp checkFPW1c
  have h₁ := finite_lowW1c h r co rk nk se (base 4 (by decide)) (n:=4) (b:=3)
    (by decide) F_HW1c F_hW1c zh checkFHW1c
  have rx : Reduces O (ε*δ (k h)) 1 := by rw [unit];exact Reduces.one _
  obtain ⟨pa,ha⟩ := finiteRedW1c (k:=k h) (y:=δ^[2] (k h)) (z:=δ^[3] (k h)) (t:=δ^[4] (k h))
    (X:=δ (j h)) (Y:=δ^[2] (j h)) (Z:=δ^[3] (j h)) (T:=δ^[4] (j h)) co rx ry rz rt ru rV rW rR p h₁
  exact ⟨_,_,_,_,_,_,rq,rd,rf,rm,ry,rz,mul_ne_zero (pow_ne_zero 3 nk) nc,
    non,finishW1c pa ha⟩

end QSR.Integration.Ord.AxisField.Lower
