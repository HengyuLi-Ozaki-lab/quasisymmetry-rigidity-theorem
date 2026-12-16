import Common2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

noncomputable def factorR2n {F : Type} [Field F] (C d j w L v : F) : F :=
  let D := 4*(d+C)
  48*j*(D-16*w)+32*(L+v)-5*D^2+18*D*C+212*D*w-288*C*w-1984*w^2

/-- The next observation is multiplied by 48 U². -/
noncomputable def factorQ2n {F : Type} [Field F] (p t C d j w L v : F) : F :=
  24*t*(4*(d+C)-20*w)+(p+2)^2*(factorR2n C d j w L v-2*(p^2-12)*factorG2n C d j w)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {p t C d j w L v : ResidueField O}

theorem ratesFG2n (hC : Pair74 h O η 1 C 0) (hd : Pair74 h O η 1 d 0)
    (hj : Pair74 h O η 1 j 0) (hw : Pair74 h O η 1 w 0)
    (hL : Pair74 h O η 1 L 0) :
    Pair74 h O η 1 (factorF2n C d j w L) 0 ∧ Pair74 h O η 1 (factorG2n C d j w) 0 := by
  have f := (((((hC.times hC).num 5).add (negPair74 ((hC.times hj).num 16))).add
    (((hC.times hd).num 13).add ((hC.times hw).num 5))).add
    ((negPair74 ((hj.times hd).num 16)).add ((hj.times hw).num 96))).add
    (((hL.num 16).add ((hd.times hd).num 8)).add
      ((negPair74 ((hd.times hw).num 40)).add ((hw.times hw).num 96)))
  have g := (subW1e (hC.add hd) (hw.num 4)).times
    (subW1e ((subW1e hC (hj.num 8)).add (hd.num 4)) (hw.num 20))
  simp only [Nat.cast_ofNat] at f g
  unfold factorF2n factorG2n
  constructor
  · convert f using 1 <;> ring
  · convert g using 1 <;> ring

theorem ratesR2n (hC : Pair74 h O η 1 C 0) (hd : Pair74 h O η 1 d 0)
    (hj : Pair74 h O η 1 j 0) (hw : Pair74 h O η 1 w 0)
    (hL : Pair74 h O η 1 L 0) (hv : Pair74 h O η 1 v 0) :
    Pair74 h O η 1 (factorR2n C d j w L v) 0 := by
  have k := (hd.add hC).num 4
  have r := (((((hj.num 48).times (subW1e k (hw.num 16))).add ((hL.add hv).num 32)).add
    (negPair74 ((k.times k).num 5))).add (((k.times hC).num 18).add ((k.times hw).num 212))).add
    (negPair74 (((hC.times hw).num 288).add ((hw.times hw).num 1984)))
  simp only [Nat.cast_ofNat] at r
  unfold factorR2n
  convert r using 1 <;> ring

theorem split2n (co : ConstantsIn O) (g : Tangent69 h O η)
    (np : p+2≠0) (dp : Pair74 h O η 1 p (-p*(p+2)))
    {f G : ResidueField O} (df : Pair74 h O η 1 f 0) (dg : Pair74 h O η 1 G 0)
    (z : 4*f-p^2*(p+12)*G = 0) :
    f=0 ∧ p*G=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have b : p+8≠0 := by
    intro q
    have r := dp.add (num2g (h:=h) (η:=η) co 8)
    simp only [Nat.cast_ofNat] at r
    have bad := r.zero g q
    rw [eq_neg_of_add_eq_zero_left q] at bad
    norm_num at bad
  have r := subW1e (df.num 4) (((dp.times dp).times (dp.add (num2g co 12))).times dg)
  simp only [Nat.cast_ofNat,←sq] at r
  have e := r.zero g z
  have zz : 3*(p+8)*(p+2)*(p^2*G)=0 := by linear_combination e
  have eq := (mul_eq_zero.mp zz).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) b) np)
  have pg : p*G = 0 := by
    rcases mul_eq_zero.mp eq with v|v
    · rw [sq_eq_zero_iff.mp v,zero_mul]
    · rw [v,mul_zero]
  exact ⟨by linear_combination z/4 + p*(p+12)*pg/4,pg⟩

end QSR.Integration.Ord.AxisField.Lower
