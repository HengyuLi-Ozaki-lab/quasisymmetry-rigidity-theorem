import MoveG2l
import Clear2l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def residualG2l {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 p s z X Y B dx dy ddy w1 w2 w3 : F) : F :=
  -adjustG2l a b lam w t r5 r6 r7 r8 p s z 0 X Y B dx dy ddy w1 w2 w3 / (s*t^2*((-16*a^2*s*t)*z))

theorem descendG2l {O : ValuationSubring K} {a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy w1 w2 w3 A J : K} {a₀ b₀ lam₀ w₀ t₀ r5₀ r6₀ r7₀ r8₀ p₀ s₀ z₀ X₀ Y₀ B₀ dx₀ dy₀ ddy₀ w1₀ w2₀ w3₀ : ResidueField O}
    (co : ConstantsIn O) (nr : r≠0)
    (sq : s^2+4*a^2=0) (eq : s*t-(4*(p+2)+r*B)*z=0)
    (eA : A*t^2-s=0) (eJ : J*s-a*(3*lam-r5)=0)
    (ha : Reduces O a a₀)
    (hb : Reduces O b b₀)
    (hlam : Reduces O lam lam₀)
    (hw : Reduces O w w₀)
    (ht : Reduces O t t₀)
    (hr5 : Reduces O r5 r5₀)
    (hr6 : Reduces O r6 r6₀)
    (hr7 : Reduces O r7 r7₀)
    (hr8 : Reduces O r8 r8₀)
    (hp : Reduces O p p₀)
    (hs : Reduces O s s₀)
    (hz : Reduces O z z₀)
    (hr : Reduces O r 0)
    (hX : Reduces O X X₀)
    (hY : Reduces O Y Y₀)
    (hB : Reduces O B B₀)
    (hdx : Reduces O dx dx₀)
    (hdy : Reduces O dy dy₀)
    (hddy : Reduces O ddy ddy₀)
    (hw1 : Reduces O w1 w1₀)
    (hw2 : Reduces O w2 w2₀)
    (hw3 : Reduces O w3 w3₀)
    (ns : s₀≠0) (nt : t₀≠0) (na : a₀≠0) (nz : z₀≠0)
    (sm : Tiny134 O (r^2) (2*(firstG2j a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) + r*forceG2j a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)))+
      r^2*thirdG2l a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) w1 w2 w3)) :
    Reduces O (r⁻¹*rowG2k p t w A J X Y B 1 dx dy ddy) (residualG2l a₀ b₀ lam₀ w₀ t₀ r5₀ r6₀ r7₀ r8₀ p₀ s₀ z₀ X₀ Y₀ B₀ dx₀ dy₀ ddy₀ w1₀ w2₀ w3₀) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have num (i : ℕ) : Reduces O (i:K) i := by simpa only [map_natCast] using co.specialize (i:ℂ)
  have ra := hs.mul (ht.pow 2)
  have rm := ra.mul ((((((num 16).neg.mul (ha.pow 2)).mul hs).mul ht)).mul hz)
  try simp only [Nat.cast_ofNat] at rm
  have rq := moveG2l ha hb hlam hw ht hr5 hr6 hr7 hr8 hp hs hz hr hX hY hB hdx hdy hddy hw1 hw2 hw3
  have eqn := adjustG2l_eq a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy w1 w2 w3 A J sq eq eA eJ
  refine clear2l nr sm (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem _ 4) (as_member hs)) (as_member (ht.pow 2))) rm ?_ rq eqn
  repeat' apply mul_ne_zero
  all_goals first | assumption | exact pow_ne_zero _ nt | exact pow_ne_zero _ na | norm_num

end QSR.Integration.Ord.AxisField.Lower
