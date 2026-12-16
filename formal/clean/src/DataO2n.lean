import Common2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

noncomputable def numO2n {F : Type} [Field F] (p A t w d j v L R Z : F) : F :=
    (((6144*A^2 + 192*A*d - 384*A*j - 960*A*w - 24*d^2 + 48*d*j + 216*d*w - 192*j*w - 480*w^2)*p^5 +
    ((19968*A^2 + 6336*A*d - 6912*A*j - 1008*A*t - 18240*A*w - 192*R - 240*d^2 + 192*d*j - 30*d*t + 2016*d*w + 384*j^2 + 48*j*t - 1152*j*w + 144*t*w - 5280*w^2)*p^4 +
    (-30720*A^2 + 6528*A*d + 9216*A*j - 768*A*t - 21120*A*w - 480*L - 960*R + 96*Z - 576*d^2 + 960*d*j - 444*d*t + 3648*d*w - 768*j^2 + 672*j*t - 6144*j*w - 6*t^2 + 1968*t*w - 1344*v - 10032*w^2)*p^3)) +
    ((-172032*A^2 - 35328*A*d + 52224*A*j - 21312*A*t + 130560*A*w - 2304*L - 4608*R - 192*Z - 192*d^2 + 2304*d*j - 456*d*t - 10752*d*w - 3072*j^2 - 192*j*t - 3456*j*w - 78*t^2 - 984*t*w - 4800*v + 36672*w^2)*p^2 +
    ((-172032*A^2 - 59904*A*d + 18432*A*j - 70272*A*t + 268800*A*w - 3456*L - 13056*R - 768*Z + 384*d^2 + 2304*d*j + 288*d*t - 32064*d*w - 768*j*t + 8448*j*w - 132*t^2 - 8400*t*w - 1920*v + 119808*w^2)*p^1 +
    (-24576*A^2 - 21504*A*d - 45312*A*t + 107520*A*w - 1536*L - 12288*R + 1536*d*j - 96*d*t - 17280*d*w + 1536*j*t - 6144*j*w + 48*t^2 - 7200*t*w + 4608*v + 81792*w^2))))

noncomputable def rateO2n {F : Type} [Field F] (p A t w d j v L R Z : F) : F :=
    (((-6144*A^2 - 576*A*d + 1152*A*j + 2880*A*w + 120*d^2 - 240*d*j - 1080*d*w + 960*j*w + 2400*w^2)*p^6 +
    ((-110592*A^2 - 15360*A*d + 19200*A*j + 3024*A*t + 49920*A*w + 576*R + 1200*d^2 - 1248*d*j + 150*d*t - 10224*d*w - 1536*j^2 - 240*j*t + 6528*j*w - 720*t*w + 25920*w^2)*p^5 +
    (-350208*A^2 - 82560*A*d + 73728*A*j + 11616*A*t + 240000*A*w + 1440*L + 3840*R - 288*Z + 3648*d^2 - 4416*d*j + 1956*d*t - 27072*d*w - 768*j^2 - 2976*j*t + 27648*j*w + 30*t^2 - 8736*t*w + 4032*v + 72336*w^2)*p^4)) +
    (((86016*A^2 - 65280*A*d - 92160*A*j + 27456*A*t + 211200*A*w + 7488*L + 12288*R - 192*Z + 3840*d^2 - 10368*d*j + 3144*d*t - 384*d*w + 10752*j^2 - 2112*j*t + 43776*j*w + 324*t^2 - 4920*t*w + 17664*v - 13152*w^2)*p^3 +
    (1548288*A^2 + 222720*A*d - 399360*A*j + 127872*A*t - 775680*A*w + 12672*L + 27648*R + 1536*Z + 384*d^2 - 11520*d*j + 336*d*t + 75072*d*w + 12288*j^2 + 1920*j*t + 5376*j*w + 396*t^2 + 18768*t*w + 21120*v - 266496*w^2)*p^2) +
    ((1622016*A^2 + 316416*A*d - 110592*A*j + 235776*A*t - 1397760*A*w + 6912*L + 39936*R + 1536*Z - 768*d^2 - 4608*d*j + 96*d*t + 64128*d*w - 1536*j*t - 16896*j*w - 360*t^2 + 7200*t*w + 3840*v - 239616*w^2)*p^1 +
    (196608*A^2 + 86016*A*d + 90624*A*t - 430080*A*w + 24576*R - 192*d*t + 3072*j*t + 192*t^2 - 14400*t*w))))


end QSR.Integration.Ord.AxisField.Lower
