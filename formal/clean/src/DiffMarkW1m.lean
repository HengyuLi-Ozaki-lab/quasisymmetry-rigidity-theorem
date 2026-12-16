import TimeW1m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z w r s b u v j η : K}
noncomputable def onceW1m (x y z w r s b : K) :=
  13*b*y*z + 1920*r*x^3 - 5040*r*x^2*y + 7096*r*x*y^2 - 3529*r*y^3 + 13*s*w*z - 1680*s*x^3 + 7096*s*x^2*y - 10587*s*x*y^2 + 6752*s*y^3 + 130*w*x*y*z - 52*w*y^2*z + 11520*x^5 - 50400*x^4*y + 126640*x^3*y^2 - 174802*x^2*y^3 + 140240*x*y^4 - 60*x*z - 48488*y^5 - 16*y*z

noncomputable def twiceW1m (x y z w r s b u v j : K) :=
  26*b*s*z + 260*b*x*y*z - 104*b*y^2*z + 13*j*y*z + 5760*r^2*x^2 - 10080*r^2*x*y + 7096*r^2*y^2 - 10080*r*s*x^2 + 28384*r*s*x*y - 21174*r*s*y^2 + 130*r*w*y*z + 92160*r*x^4 - 322560*r*x^3*y + 611024*r*x^2*y^2 - 564840*r*x*y^3 + 228769*r*y^4 - 60*r*z + 7096*s^2*x^2 - 21174*s^2*x*y + 20256*s^2*y^2 + 208*s*w*x*z - 117*s*w*y*z - 80640*s*x^4 + 402096*s*x^3*y - 833576*s*x^2*y^2 + 893151*s*x*y^3 - 387904*s*y^4 - 42*s*z + 1920*u*x^3 - 5040*u*x^2*y + 7096*u*x*y^2 - 3529*u*y^3 + 13*v*w*z - 1680*v*x^3 + 7096*v*x^2*y - 10587*v*x*y^2 + 6752*v*y^3 + 2080*w*x^2*y*z - 2158*w*x*y^2*z + 1404*w*y^3*z + 345600*x^6 - 1814400*x^5*y + 5315840*x^4*y^2 - 9227328*x^3*y^3 + 10145086*x^2*y^4 - 720*x^2*z - 6431152*x*y^5 + 60*x*y*z + 1849240*y^6 - 312*y^2*z

theorem diffMark0W1m (hx : timeW1m η x=speedXW1m x y+r)
    (hy : timeW1m η y=speedYW1m x y+s) (hz : timeW1m η z=(6*x-y)*z)
    (hw : timeW1m η w=b-2) :
    timeW1m η (markW1m x y z w)=onceW1m x y z w r s b := by
  simp only [markW1m,face0W1l,timeAddW1m,timeSubW1m,timeNegW1m,timePowW1m,timeMulW1m,
    litW1m η 10,litW1m η 13,litW1m η 480,litW1m η 1680,litW1m η 1688,litW1m η 3529,litW1m η 3548,hx,hy,hz,hw]
  unfold onceW1m speedXW1m speedYW1m
  norm_num
  ring

theorem diffMark1W1m (hx : timeW1m η x=speedXW1m x y+r)
    (hy : timeW1m η y=speedYW1m x y+s) (hz : timeW1m η z=(6*x-y)*z)
    (hw : timeW1m η w=b-2)
    (hr : timeW1m η r=u) (hs : timeW1m η s=v) (hb : timeW1m η b=j) :
    timeW1m η (onceW1m x y z w r s b)=twiceW1m x y z w r s b u v j := by
  simp only [onceW1m,timeAddW1m,timeSubW1m,timeNegW1m,timePowW1m,timeMulW1m,
    litW1m η 13,litW1m η 16,litW1m η 52,litW1m η 60,litW1m η 130,litW1m η 1680,litW1m η 1920,litW1m η 3529,litW1m η 5040,litW1m η 6752,litW1m η 7096,litW1m η 10587,litW1m η 11520,litW1m η 48488,litW1m η 50400,litW1m η 126640,litW1m η 140240,litW1m η 174802,hx,hy,hz,hw,hr,hs,hb]
  unfold twiceW1m speedXW1m speedYW1m
  norm_num
  ring


end QSR.Integration.Ord.AxisField.Lower
