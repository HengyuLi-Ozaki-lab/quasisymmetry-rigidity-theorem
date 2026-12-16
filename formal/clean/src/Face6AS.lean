import ConeAS
import SixRowsAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 4200000000
set_option maxRecDepth 195000

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {R : K} {s : ℂ}
variable {U V W d z : ResidueField O}

noncomputable def face6 {F : Type} [_root_.Field F] (X Y Z H A : F) : F :=
  let Y := Y/8
  let Z := Z/64
  let H := H/4
  (((((-4896*Y*Z^2)+
    ((-14688*Y*Z*A)+
    (2112*X*Y*Z)))+
    (((13104*Y*Z*H)+
    (-7200*Y*A^2))+
    ((23568*X*Y*A)+
    (-50688*Y*H*A))))+
    (((444*X^2*Y)+
    ((-14040*X*Y*H)+
    (31320*Y*H^2)))+
    (((19584*Z^2*A)+
    (5472*X*Z^2))+
    ((-14688*Z^2*H)+
    (-8640*Z*A^2)))))+
    ((((-25872*X*Z*A)+
    ((288*Z*H*A)+
    (-3276*X^2*Z)))+
    (((18504*X*Z*H)+
    (4752*Z*H^2))+
    ((44928*A^3)+
    (6480*X*A^2))))+
    ((((-104544*H*A^2)+
    (-4704*X^2*A))+
    ((20592*X*H*A)+
    (21600*H^2*A)))+
    (((144*X^3)+
    (1632*X^2*H))+
    ((-11484*X*H^2)+
    (10584*H^3))))))

theorem read6 (σ : ℕ → K) (sq : σ 0^2= -1) :
    let x := σ 10
    let E := 8*σ 2*σ 0*σ 14*σ 13
    sixC.eval σ =
      face6 (x^2) (x*E) (E^2) (4*σ 12) (σ 9*σ 14) := by
  intro x E
  simp only [sixC,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,
    Int.cast_one,Int.cast_ofNat,Int.cast_neg,face6,x,E]
  ring_nf
  have c3 : σ 0^3= -σ 0 := by rw [pow_succ,sq];ring
  have c4 : σ 0^4=1 := by rw [pow_succ,c3];linear_combination -sq
  have c5 : σ 0^5=σ 0 := by rw [pow_succ,c4,one_mul]
  simp only [c5,c4,c3,sq]
  ring

noncomputable def Sixth (h : Ready u m) (O : ValuationSubring K) (s : ℂ) : Prop :=
  let x := originX h
  let H := shift h s
  let E := originE h s
  let A := originA h s
  ∀ R : K, R≠0 → Reduces O R 0 → x^2/R∈O → x*E/R∈O → E^2/R∈O → H/R∈O → A/R∈O →
    Tiny134 O (R^3) (face6 (x^2) (x*E) (E^2) H (A/algebraMap ℂ K s))

theorem Sixth.reduce (q : Sixth h O s) (co : ConstantsIn O)
    (ns : putConstant co s≠0) (nr : R≠0) (sr : Reduces O R 0)
    (rx : Reduces O ((originX h)^2/R) U)
    (rm : Reduces O (originX h*originE h s/R) V)
    (re : Reduces O ((originE h s)^2/R) W)
    (rh : Reduces O (shift h s/R) d)
    (ra : Reduces O (originA h s/R) z) :
    face6 U V W d (z/putConstant co s)=0 := by
  have r := q R nr sr (as_member rx) (as_member rm) (as_member re)
    (as_member rh) (as_member ra)
  let x := originX h
  let H := shift h s
  let E := originE h s
  let A := originA h s
  let S := algebraMap ℂ K s
  have eq : face6 (x^2) (x*E) (E^2) H (A/S) / R^3 =
      face6 (x^2/R) (x*E/R) (E^2/R) (H/R) ((A/R)/S) := by
    unfold face6
    simp only [div_eq_mul_inv,←inv_pow]
    ring
  letI : CharZero (ResidueField O) := co.characteristic
  have rm0 := rm.div (CubicI.num O 8) (by norm_num)
  have re0 := re.div (CubicI.num O 64) (by norm_num)
  have rh0 := rh.div (CubicI.num O 4) (by norm_num)
  have ri := ra.div (co.specialize s) ns
  have val := ((((((((CubicI.num O 4896).neg).mul rm0).mul (re0.pow 2)).add ((((((CubicI.num O 14688).neg).mul rm0).mul re0).mul ri).add ((((CubicI.num O 2112).mul rx).mul rm0).mul re0))).add ((((((CubicI.num O 13104).mul rm0).mul re0).mul rh0).add ((((CubicI.num O 7200).neg).mul rm0).mul (ri.pow 2))).add (((((CubicI.num O 23568).mul rx).mul rm0).mul ri).add (((((CubicI.num O 50688).neg).mul rm0).mul rh0).mul ri)))).add (((((CubicI.num O 444).mul (rx.pow 2)).mul rm0).add ((((((CubicI.num O 14040).neg).mul rx).mul rm0).mul rh0).add (((CubicI.num O 31320).mul rm0).mul (rh0.pow 2)))).add (((((CubicI.num O 19584).mul (re0.pow 2)).mul ri).add (((CubicI.num O 5472).mul rx).mul (re0.pow 2))).add (((((CubicI.num O 14688).neg).mul (re0.pow 2)).mul rh0).add ((((CubicI.num O 8640).neg).mul re0).mul (ri.pow 2)))))).add ((((((((CubicI.num O 25872).neg).mul rx).mul re0).mul ri).add (((((CubicI.num O 288).mul re0).mul rh0).mul ri).add ((((CubicI.num O 3276).neg).mul (rx.pow 2)).mul re0))).add ((((((CubicI.num O 18504).mul rx).mul re0).mul rh0).add (((CubicI.num O 4752).mul re0).mul (rh0.pow 2))).add (((CubicI.num O 44928).mul (ri.pow 3)).add (((CubicI.num O 6480).mul rx).mul (ri.pow 2))))).add (((((((CubicI.num O 104544).neg).mul rh0).mul (ri.pow 2)).add ((((CubicI.num O 4704).neg).mul (rx.pow 2)).mul ri)).add (((((CubicI.num O 20592).mul rx).mul rh0).mul ri).add (((CubicI.num O 21600).mul (rh0.pow 2)).mul ri))).add ((((CubicI.num O 144).mul (rx.pow 3)).add (((CubicI.num O 1632).mul (rx.pow 2)).mul rh0)).add (((((CubicI.num O 11484).neg).mul rx).mul (rh0.pow 2)).add ((CubicI.num O 10584).mul (rh0.pow 3)))))))
  unfold Tiny134 at r
  rw [eq] at r
  exact val.unique r

end QSR.Integration.Ord.AxisField.Lower.OriginAS
