import Step558
import Step658
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

variable {F : Type} [Field F]
def ThreeRates (z u v t i3 i4 j4 i5 j5 i6 : F) : Prop :=
  24*i3^2 + 544*i3*u*z^2 - 88*i4*u*z + 8*i5 + 8*j4*u*v + 6*t^2 + 84*t*u*v*z + 104*u^2*v^2*z^2 + 800*u^2*z^4 = 0 ∧
  24*i3*u*v*z - 4*i4*u*v + 16*j4*u*z + 2*j5 + 12*t*u*z^2 - 2*u^2*v^3*z - 64*u^2*v*z^3 = 0 ∧
  -496*i3^2*z + 80*i3*i4 + 68*i3*u*v^2*z - 4288*i3*u*z^3 + 808*i4*u*z^2 - 104*i5*z + 8*i6 + 20*j4*t + 144*j4*u*v*z
    + 10*j5*v + 108*t^2*z + 564*t*u*v*z^2 + 312*u^2*v^2*z^3 - 4800*u^2*z^5 = 0

def EndRows (z u v t x y i3 i4 j4 i5 j5 i6 : F) : Prop :=
  
  768*i3^2*x + 288*i3^2*y + 1440*i3^2 + 48*i3*u*v^2*x - 768*i3*u*v^2 + 14016*i3*u*x*z^2 + 7392*i3*u*y*z^2 +
    29504*i3*u*z^2 - 2112*i4*u*x*z - 1152*i4*u*y*z - 4160*i4*u*z + 192*i5*x + 96*i5*y + 352*i5 + 192*j4*u*v*x +
    96*j4*u*v*y + 808*j4*u*v + 144*t^2*x + 72*t^2*y + 240*t^2 + 2016*t*u*v*x*z + 936*t*u*v*y*z + 6240*t*u*v*z -
    96*u^2*v^4 + 2496*u^2*v^2*x*z^2 + 1008*u^2*v^2*y*z^2 + 3616*u^2*v^2*z^2 + 19200*u^2*x*z^4 + 11520*u^2*y*z^4
    + 64000*u^2*z^4 = 0 ∧
  -28032*i3^2*x*z - 12576*i3^2*y*z - 37856*i3^2*z + 3840*i3*i4*x + 1632*i3*i4*y + 5600*i3*i4 + 1296*i3*t*v*x +
    504*i3*t*v*y + 24*i3*t*v + 2784*i3*u*v^2*x*z + 1200*i3*u*v^2*y*z + 10832*i3*u*v^2*z - 130176*i3*u*x*z^3 -
    79680*i3*u*y*z^3 - 377536*i3*u*z^3 + 336*i4*u*v^2*x + 144*i4*u*v^2*y - 312*i4*u*v^2 + 18240*i4*u*x*z^2 +
    12000*i4*u*y*z^2 + 54464*i4*u*z^2 - 2304*i5*x*z - 1440*i5*y*z - 5920*i5*z + 192*i6*x + 96*i6*y + 352*i6 +
    480*j4*t*x + 240*j4*t*y + 1288*j4*t + 3648*j4*u*v*x*z + 1536*j4*u*v*y*z + 9168*j4*u*v*z + 240*j5*v*x +
    120*j5*v*y + 1064*j5*v + 2736*t^2*x*z + 1152*t^2*y*z + 6480*t^2*z + 216*t*u*v^3*x + 108*t*u*v^3*y +
    492*t*u*v^3 + 15552*t*u*v*x*z^2 + 4896*t*u*v*y*z^2 + 12096*t*u*v*z^2 + 648*u^2*v^4*x*z + 360*u^2*v^4*y*z +
    2424*u^2*v^4*z + 2784*u^2*v^2*x*z^3 - 1152*u^2*v^2*y*z^3 - 15648*u^2*v^2*z^3 - 96000*u^2*x*z^5 -
    80640*u^2*y*z^5 - 576000*u^2*z^5 = 0

theorem last_rows {z u v t x y i3 i4 j4 i5 j5 i6 : F}
    (a : ThreeRates z u v t i3 i4 j4 i5 j5 i6)
    (g : rowG57 z u v t x y i3 i4 j4 = 0)
    (b : EndRows z u v t x y i3 i4 j4 i5 j5 i6) :
    Six z u v t x y i3 i4 j4 i5 j5 i6 :=
  ⟨a.1,a.2.1,a.2.2,g,b⟩

theorem three_rates {z v t i a b X Y Z : F}
    (xx : 8*X+normP5 1 1 0 i a v t b z=0)
    (yy : 2*Y+normH5 1 1 0 i a v t b z=0)
    (zz : 8*Z+normP6 1 1 0 i a X v t b Y z=0) :
    ThreeRates z 1 v t i a b X Y Z := by
  unfold normP5 at xx
  unfold normH5 at yy
  unfold normP6 at zz
  refine ⟨?_,?_,?_⟩
  · linear_combination xx
  · linear_combination yy
  · linear_combination zz

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} (p : FirstCenter h O)
  (c : FastChart O (fastU h) (fastV h))
include p in
theorem measured_rates (rows : FieldRows h r)
    {v t i a b : ResidueField O} (g : FourData h r c v t i a b) :
    ∃ X Y Z W : ResidueField O,
      Reduces O (seed58 h c 5 (k h)) X ∧ Reduces O (seed58 h c 5 (j h)) Y ∧
      Reduces O (seed58 h c 6 (k h)) Z ∧ Reduces O (seed58 h c 6 (j h)) W ∧
      ThreeRates (residue O c.e) 1 v t i a b X Y Z ∧
      2*W+normH6 1 1 0 i a X v t b Y (residue O c.e)=0 := by
  obtain ⟨X,Y,hx,hy,xx,yy⟩ := step5 h r p c rows g
  obtain ⟨Z,W,hz,hw,zz,ww⟩ := step6 h r p c rows g hx hy
  exact ⟨X,Y,Z,W,hx,hy,hz,hw,three_rates xx yy zz,ww⟩

end QSR.Integration.Ord.AxisField.Fast
