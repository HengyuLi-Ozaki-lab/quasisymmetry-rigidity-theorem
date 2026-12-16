import Rate2m
import DDY2l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

noncomputable def profile2m {F : Type} [Field F] (a b l w p6 p7 p8 s : F) : F :=
  a*b*(b*l+2*p6-9)-4*b^2*p8+(b*l-4*p6-8*a*b*p8/s^2)*w^2-6*b*p7*w

noncomputable def profileB2m {F : Type} [Field F] (a b l w p6 p7 p8 s : F) : F :=
  s*b*l-4*s*p6-l^2*w-8*a*b*p8/s-12*a*p7*w/s

noncomputable def fixedP2m {F : Type} [Field F] (A t w d j v L R : F) : F :=
  -3072*A^2 - 448*A*d - 32*A*t + 2240*A*w + 16*L + 32*R - 8*d^2 - 8*d*t + 168*d*w - 3*t^2/2 + 60*t*w - 544*w^2

noncomputable def fixedH2m {F : Type} [Field F] (A t w d j v L R : F) : F :=
  8192*A^2 - 384*A*d - 192*A*t + 1920*A*w + 32*L - 32*d^2 - 8*d*t + 512*d*w + t^2 + 40*t*w + 128*v - 1440*w^2

noncomputable def fixedG2m {F : Type} [Field F] (A t w d j v L R : F) : F :=
  -132864*A^2 - 10416*A*d - 3848*A*t + 52080*A*w - 124*L - 408*R - 18*d^2 + 96*d*j - 10*d*t - 750*d*w + 96*j*t - 384*j*w + 177*t^2/8 - 205*t*w + 3456*w^2

noncomputable def fixedX2m {F : Type} [Field F] (A t w d j v L R : F) : F :=
  -2048*A^2 - 256*A*d + 320*A*t + 1280*A*w + 64*L + 128*R - 40*d*t + 256*d*w - 16*t^2 + 280*t*w - 128*v - 1024*w^2

noncomputable def fixedO2m {F : Type} [Field F] (A t w d j v L R : F) : F :=
  -1536*A^2 - 1344*A*d - 2832*A*t + 6720*A*w - 96*L - 768*R + 96*d*j - 6*d*t - 1080*d*w + 96*j*t - 384*j*w + 3*t^2 - 450*t*w + 288*v + 5112*w^2

noncomputable def fixedS2m {F : Type} [Field F] (A t w d j v L R : F) : F :=
  -3072*A^2 + 1920*A*d + 7776*A*t - 9600*A*w + 384*L + 2304*R + 96*d^2 - 384*d*j + 12*d*t + 2352*d*w - 192*j*t + 1920*j*w - 6*t^2 + 1380*t*w - 960*v - 12816*w^2

noncomputable def fixedT2m {F : Type} [Field F] (A t w d j v L R : F) : F :=
  18432*A^2 - 2304*A*d - 19776*A*t + 11520*A*w - 768*L - 6144*R - 192*d^2 + 768*d*j - 24*d*t - 6048*d*w + 384*j*t - 3840*j*w + 12*t^2 - 3720*t*w + 2688*v + 33120*w^2

noncomputable def fixedF2m {F : Type} [Field F] (A t w d j v L R : F) : F :=
  3072*L + 1536*d^2 - 3072*d*j - 7680*d*w + 18432*j*w + 18432*w^2

noncomputable def rateP2m {F : Type} [Field F] (A t w d j v L R : F) : F :=
  24576*A^2 + 1792*A*d + 64*A*t - 8960*A*w - 64*R - 16*d*t - 6*t^2 + 120*t*w

noncomputable def rateO2m {F : Type} [Field F] (A t w d j v L R : F) : F :=
  12288*A^2 + 5376*A*d + 5664*A*t - 26880*A*w + 1536*R - 12*d*t + 192*j*t + 12*t^2 - 900*t*w

noncomputable def rateS2m {F : Type} [Field F] (A t w d j v L R : F) : F :=
  24576*A^2 - 7680*A*d - 15552*A*t + 38400*A*w - 4608*R + 24*d*t - 384*j*t - 24*t^2 + 2760*t*w

#check profile2m.eq_1
#check profileB2m.eq_1
#check ddy2l.eq_1

end QSR.Integration.Ord.AxisField.Lower
