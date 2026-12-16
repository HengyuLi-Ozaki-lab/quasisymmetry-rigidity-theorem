import Tick2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 170000
attribute [local instance] czW1f

variable {Ω : Set V} {B₁ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₁ Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R p t w A J X Y B Dx Dy DDy W1 : K}
variable {p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ : ResidueField O}
variable (c : Dynamics2k h O η R p t w A J X Y B Dx Dy DDy W1 p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀)

include c in
theorem killH2k (np : p₀≠ -2) (ne : B₀-4*Y₀≠0)
    (van : 30*B₀^2*p₀^4 + 414*B₀^2*p₀^3 + 1056*B₀^2*p₀^2 - 432*B₀^2*p₀ - 960*B₀^2 + 72*B₀*X₀*p₀^4 + 804*B₀*X₀*p₀^3 - 456*B₀*X₀*p₀^2 - 6720*B₀*X₀*p₀ - 11520*B₀*X₀ - 252*B₀*Y₀*p₀^4 - 3696*B₀*Y₀*p₀^3 - 12048*B₀*Y₀*p₀^2 - 4128*B₀*Y₀*p₀ + 9216*B₀*Y₀ - 288*X₀^2*p₀^3 - 4560*X₀^2*p₀^2 - 15936*X₀^2*p₀ - 19968*X₀^2 - 384*X₀*Y₀*p₀^4 - 4752*X₀*Y₀*p₀^3 - 3360*X₀*Y₀*p₀^2 + 20928*X₀*Y₀*p₀ + 47616*X₀*Y₀ + 480*Y₀^2*p₀^4 + 6912*Y₀^2*p₀^3 + 26688*Y₀^2*p₀^2 + 21888*Y₀^2*p₀ - 15360*Y₀^2=0) : False := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have pb : p₀+2≠0 := fun z => np (eq_neg_of_add_eq_zero_left z)
  have n : p₀^3+12*p₀^2-8≠0 := by
    intro bad
    have n0 : p₀≠0 := by intro e;rw [e] at bad;norm_num at bad
    have n8 : p₀+8≠0 := by intro e;rw [eq_neg_of_add_eq_zero_left e] at bad;norm_num at bad
    have r := c.fp
    have q := (((r.times r).times r).add ((r.times r).num 12)).add (negPair74 (num2g (h:=h) (η:=η) c.co 8))
    simp only [Nat.cast_ofNat] at q
    have z := q.zero c.g (by linear_combination bad)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (3:ResidueField O)≠0) n0) n8)
      (mul_ne_zero (neg_ne_zero.mpr n0) pb) (by linear_combination z)
  have ux := c.good.x
  have uy := c.good.y
  generalize eq : B₀-4*Y₀=H at ux uy ne
  have hx : 4*(p₀+2)*X₀=(p₀+2)*H*(p₀-2) := by linear_combination (p₀+2)*ux
  have hy : 4*(p₀+2)*Y₀=2*H*(p₀+1) := by linear_combination uy/2
  have hb : 4*(p₀+2)*B₀=4*H*(3*p₀+4) := by linear_combination 4*(p₀+2)*eq + 2*uy
  have aux : 30*(4*(p₀+2)*B₀)^2*p₀^4 + 414*(4*(p₀+2)*B₀)^2*p₀^3 + 1056*(4*(p₀+2)*B₀)^2*p₀^2 - 432*(4*(p₀+2)*B₀)^2*p₀ - 960*(4*(p₀+2)*B₀)^2 + 72*(4*(p₀+2)*B₀)*(4*(p₀+2)*X₀)*p₀^4 + 804*(4*(p₀+2)*B₀)*(4*(p₀+2)*X₀)*p₀^3 - 456*(4*(p₀+2)*B₀)*(4*(p₀+2)*X₀)*p₀^2 - 6720*(4*(p₀+2)*B₀)*(4*(p₀+2)*X₀)*p₀ - 11520*(4*(p₀+2)*B₀)*(4*(p₀+2)*X₀) - 252*(4*(p₀+2)*B₀)*(4*(p₀+2)*Y₀)*p₀^4 - 3696*(4*(p₀+2)*B₀)*(4*(p₀+2)*Y₀)*p₀^3 - 12048*(4*(p₀+2)*B₀)*(4*(p₀+2)*Y₀)*p₀^2 - 4128*(4*(p₀+2)*B₀)*(4*(p₀+2)*Y₀)*p₀ + 9216*(4*(p₀+2)*B₀)*(4*(p₀+2)*Y₀) - 288*(4*(p₀+2)*X₀)^2*p₀^3 - 4560*(4*(p₀+2)*X₀)^2*p₀^2 - 15936*(4*(p₀+2)*X₀)^2*p₀ - 19968*(4*(p₀+2)*X₀)^2 - 384*(4*(p₀+2)*X₀)*(4*(p₀+2)*Y₀)*p₀^4 - 4752*(4*(p₀+2)*X₀)*(4*(p₀+2)*Y₀)*p₀^3 - 3360*(4*(p₀+2)*X₀)*(4*(p₀+2)*Y₀)*p₀^2 + 20928*(4*(p₀+2)*X₀)*(4*(p₀+2)*Y₀)*p₀ + 47616*(4*(p₀+2)*X₀)*(4*(p₀+2)*Y₀) + 480*(4*(p₀+2)*Y₀)^2*p₀^4 + 6912*(4*(p₀+2)*Y₀)^2*p₀^3 + 26688*(4*(p₀+2)*Y₀)^2*p₀^2 + 21888*(4*(p₀+2)*Y₀)^2*p₀ - 15360*(4*(p₀+2)*Y₀)^2=0 := by
    linear_combination (4*(p₀+2))^2*van
  rw [hx,hy,hb] at aux
  have go : -192*H^2*(p₀+2)^4*(p₀^3+12*p₀^2-8)=0 := by linear_combination aux
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ne))
      (pow_ne_zero _ pb)) n go

end QSR.Integration.Ord.AxisField.Lower
