import Base2h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m₀ : Mark Ω B Ψ}
variable {h : Ready u m₀} {O : ValuationSubring K} {η : K}
variable {p m t e q : ResidueField O}

theorem special2h (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : Pair74 h O η 1 p (t-p^2-2*p))
    (ht : Pair74 h O η 1 t (dt2h p t m e))
    (obs : obs2h p t m e=0) (nq : t-p^2-2*p≠0) (ne : 2*e≠m) :
    t≠0 ∧ t+(p+2)^2≠0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have num := num2g (h:=h) (η:=η) co
  have h2 := num 2
  have h4 := num 4
  simp only [Nat.cast_ofNat] at h2 h4
  have p2 := hp.add h2
  have p4 := hp.add h4
  rw [add_zero] at p2 p4
  have np2 : p+2≠0 := fun e => nq (p2.zero g e)
  have np4 : p+4≠0 := fun e => nq (p4.zero g e)
  constructor
  · intro z
    have d := ht.zero g z
    subst t
    unfold dt2h at d
    have h : (p+2)*(2*e-m)=0 := by linear_combination -d/2
    exact mul_ne_zero np2 (sub_ne_zero.mpr ne) h
  intro z
  have d := (ht.add (p2.times p2)).zero g (by linear_combination z)
  unfold dt2h at d
  unfold obs2h at obs
  rw [eq_neg_of_add_eq_zero_left z] at d obs
  have h : (p+2)*(e*p+4*e-m*p-3*m+p^2+4*p+4)=0 := by linear_combination -d/2
  have l := (mul_eq_zero.mp h).resolve_left np2
  have poly : 5*p^2+18*p+64≠0 := by
    intro bad
    have x := (((hp.times hp).num 5).add (hp.num 18)).add (num 64)
    simp only [Nat.cast_ofNat] at x
    have r := x.zero g (by linear_combination bad)
    have d0 : 10*p+18=0 := (mul_eq_zero.mp
      (show (10*p+18)*(t-p^2-2*p)=0 by linear_combination r)).resolve_right nq
    have u := (hp.num 10).add (num 18)
    simp only [Nat.cast_ofNat] at u
    have w := u.zero g d0
    rw [add_zero] at w
    exact mul_ne_zero (by norm_num) nq w
  have gate : (p+2)*(-m+2*p+4)*(5*p^2+18*p+64)=0 := by
    linear_combination (p+4)*obs -
      (2*m*p-m*(-(p+2)^2)+4*m-2*p^2-p*(-(p+2)^2)+16*p-32)*l
  have u := (mul_eq_zero.mp ((mul_eq_zero.mp gate).resolve_right poly)).resolve_left np2
  have h : (p+4)*(2*e-m)=0 := by linear_combination 2*l-(p+2)*u
  exact mul_ne_zero np4 (sub_ne_zero.mpr ne) h

end QSR.Integration.Ord.AxisField.Lower
