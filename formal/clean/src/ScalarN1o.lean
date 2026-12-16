import JointCases150
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {F : Type} [Field F] [CharZero F]

noncomputable def quinticN1o (c u : F) : F :=
  46336*c^5 + 1208320*c^4*u + 80960*c^4 + 13898752*c^3*u^2 - 3426048*c^3*u + 378000*c^3 + 126709760*c^2*u^3 - 81271040*c^2*u^2 + 3068544*c^2*u + 1191484*c^2 + 881049600*c*u^4 - 185507840*c*u^3 + 119883968*c*u^2 + 14175280*c*u + 1154342*c + 2588672000*u^5 + 3602534400*u^4 + 1489916160*u^3 + 115247888*u^2 - 2360232*u + 398223

noncomputable def driftN1o (c u : F) : F :=
  48189440*c^7 + 2181488640*c^6*u + 199879680*c^6 + 39214006272*c^5*u^2 + 3255388160*c^5*u + 505440000*c^5 + 414854381568*c^4*u^3 - 45300838400*c^4*u^2 + 3165843968*c^4*u + 1262183104*c^4 + 3383609917440*c^3*u^4 - 907656962048*c^3*u^3 - 92106259456*c^3*u^2 + 21637198464*c^3*u + 2015936832*c^3 + 20615259750400*c^2*u^5 + 516092067840*c^2*u^4 + 282752956416*c^2*u^3 + 280596873984*c^2*u^2 + 30856775936*c^2*u + 1527683976*c^2 + 67506536448000*c*u^6 + 60537677414400*c*u^5 + 17909619712000*c*u^4 + 3532780067328*c*u^3 + 209885200000*c*u^2 + 9139650128*c*u + 420180488*c + 70411878400000*u^7 + 120534728704000*u^6 + 70328804556800*u^5 + 14798688440320*u^4 + 424772190976*u^3 - 23819619712*u^2 + 165216240*u

theorem scalarN1o {c u x y dx dy ddy : F} (nu : u≠0)
    (a : A68 c 1 u x y dx dy ddy=0) (r : R68 c 1 u x y dx dy ddy=0)
    (da : DA68 c 1 u x y dx dy ddy=0) (dda : DDA68 c 1 u x y dx dy ddy=0)
    (dr : DR68 c 1 u x y dx dy ddy=0) (g : G68 c 1 u x y dx dy ddy=0) :
    13*y=c+10*u+5 ∧ 26*(4*c + 80*u + 7)*x=60*c^2 + 824*c*u + 171*c + 2240*u^2 + 1286*u + 252 ∧ quinticN1o c u=0 := by
  unfold A68 at a
  unfold R68 at r
  unfold DA68 at da
  unfold DR68 at dr
  unfold DDA68 at dda
  unfold G68 at g
  have hy : y=c/13 + 10*u/13 + 5/13 := by linear_combination -a/13
  have hq : dy=-c/4 + 3*u/2 + 2*x*y - x/2 - 2*y^2 - 5*y/2 + 1/2 := by linear_combination -r/4
  have hs : ddy=c*x/2 + 5*c*y/2 - c + 2*dx*y - dx/2 + 2*dy*x - 4*dy*y - 5*dy/2 - 2*u*x + 13*u*y/2 - 2*u + x/2 + 5*y/2 - 1 := by linear_combination -dr/4
  rw [hs,hq,hy] at dda g
  rw [hq,hy] at da
  have ex : 26*(4*c + 80*u + 7)*x=60*c^2 + 824*c*u + 171*c + 2240*u^2 + 1286*u + 252 := by linear_combination -52*da
  refine ⟨by linear_combination -a,ex,?_⟩
  have t : 1216*c^3 + 32128*c^2*u - 15808*c^2*x + 33216*c^2 + 277760*c*u^2 - 239616*c*u*x + 430688*c*u + 32448*c*x^2 - 122928*c*x + 123674*c + 780800*u^3 - 815360*u^2*x + 1964128*u^2 + 432640*u*x^2 - 1484704*u*x + 909488*u + 56784*x^2 - 166712*x + 130095 = 0 := by
    apply mul_left_cancel₀ (show 3*u^2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ nu))
    linear_combination (-169*(4*c + 80*u + 7)/2)*g - 8112*u^2*dda
  unfold quinticN1o
  linear_combination (4*c + 80*u + 7)^2*t - (302848*c^3 - 5105152*c^2*u + 3374592*c^2*x - 6705920*c^2 - 154019840*c*u^2 + 112486400*c*u*x - 291209984*c*u + 11811072*c*x - 21823984*c - 726835200*u^3 + 899891200*u^2*x - 2553008640*u^2 + 196851200*u*x - 434927584*u + 10334688*x - 16032016)*ex/676

end QSR.Integration.Ord.AxisField.Lower
