import Common2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

noncomputable def numG2n {F : Type} [Field F] (p A t w d j v L R Z : F) : F :=
    (((-3904*A^2)*p^6 +
    ((-3904*A^2 - 1504*A*d + 448*A*j + 1600*A*w - 24*d^2 + 144*d*j + 360*d*w - 192*j^2 - 960*j*w - 1200*w^2)*p^5 +
    (227072*A^2 + 6912*A*d - 18624*A*j - 1864*A*t - 34400*A*w - 96*R - 512*d^2 + 2592*d*j + 6*d*t + 6104*d*w - 3264*j^2 - 15808*j*w - 19120*w^2)*p^4)) +
    (((878080*A^2 + 71232*A*d - 49408*A*j + 7400*A*t - 229760*A*w - 48*L + 800*R + 96*Z - 1872*d^2 + 9856*d*j + 96*d*t + 26064*d*w - 11200*j^2 - 128*j*t - 60832*j*w + 3*t^2 - 504*t*w + 624*v - 83952*w^2)*p^3 +
    (443392*A^2 + 79424*A*d + 171264*A*j + 50192*A*t - 246720*A*w - 688*L + 2720*R - 192*Z - 2416*d^2 + 14016*d*j - 544*d*t + 36944*d*w - 10880*j^2 + 1920*j*t - 75552*j*w + 47*t^2 + 5628*t*w - 400*v - 124912*w^2)*p^2) +
    ((-1934336*A^2 - 130048*A*d + 384000*A*j + 25088*A*t + 541440*A*w - 2176*L - 1792*R - 768*Z - 1200*d^2 + 7808*d*j - 1008*d*t + 6704*d*w + 3136*j*t - 21952*j*w - 185*t^2 + 6860*t*w - 3296*v - 20128*w^2)*p^1 +
    (-2125824*A^2 - 166656*A*d - 61568*A*t + 833280*A*w - 1984*L - 6528*R - 288*d^2 + 1536*d*j - 160*d*t - 12000*d*w + 1536*j*t - 6144*j*w + 354*t^2 - 3280*t*w + 55296*w^2))))


end QSR.Integration.Ord.AxisField.Lower
