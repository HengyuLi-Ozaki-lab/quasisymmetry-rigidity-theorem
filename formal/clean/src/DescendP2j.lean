import Divide2j
import ProjectP2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem descendP2j {O : ValuationSubring K} {η a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy : K}
    {a₀ b₀ lam₀ w₀ t₀ r5₀ r6₀ r7₀ r8₀ p₀ s₀ z₀ X₀ Y₀ B₀ E₀ dx₀ dy₀ ddy₀ A J : ResidueField O} (co : ConstantsIn O)
    (ne : η≠0) (nr : r≠0) (he : η=r*E)
    (sq : s^2+4*a^2=0) (eq : s*t-(8*(p+2)+r*B)*z=0)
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
    (hE : Reduces O E E₀)
    (hdx : Reduces O dx dx₀)
    (hdy : Reduces O dy dy₀)
    (hddy : Reduces O ddy ddy₀)
    (ns : s₀≠0) (nt : t₀≠0) (na : a₀≠0) (nz : z₀≠0)
    (sq0 : s₀^2+4*a₀^2=0) (eq0 : s₀*t₀-8*(p₀+2)*z₀=0)
    (hA : A*t₀^2-s₀=0) (hJ : J*s₀-a₀*(7*lam₀-2*r5₀)=0)
    (tiny : Tiny134 O η (firstP2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) +
      r*E*forceP2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)))) :
    rowP2j p₀ t₀ w₀ A J X₀ Y₀ B₀ E₀ dx₀ dy₀ ddy₀=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have ex := expandP2j a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy sq eq
  have red := divide2j ne nr he (as_member hE) tiny ex
  have eqv := (moveP2j ha hb hlam hw ht hr5 hr6 hr7 hr8 hp hs hz hr hX hY hB hE hdx hdy hddy).unique red
  exact projectP2j a₀ b₀ lam₀ w₀ t₀ r5₀ r6₀ r7₀ r8₀ p₀ s₀ z₀ X₀ Y₀ B₀ E₀ dx₀ dy₀ ddy₀ A J ns nt na nz sq0 eq0 hA hJ eqv

end QSR.Integration.Ord.AxisField.Lower
