import Common2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

noncomputable def numT2n {F : Type} [Field F] (p A t w d j v L R Z : F) : F :=
    ((((-3456*A^2)*p^8 +
    (61440*A^2 + 384*A*d - 4224*A*j - 10560*A*w - 1008*d^2 + 2016*d*j + 9072*d*w - 8064*j*w - 20160*w^2)*p^7) +
    ((408576*A^2 + 84288*A*d - 118272*A*j - 22320*A*t - 288960*A*w - 3840*R - 10368*d^2 + 14976*d*j - 1260*d*t + 90432*d*w + 7680*j^2 + 2016*j*t - 67584*j*w + 6048*t*w - 216960*w^2)*p^6 +
    (473088*A^2 + 269568*A*d - 173568*A*j - 102144*A*t - 994560*A*w - 7008*L - 29568*R + 1920*Z - 35952*d^2 + 48192*d*j - 12768*d*t + 292416*d*w + 12288*j^2 + 19488*j*t - 263040*j*w - 252*t^2 + 57936*t*w - 22560*v - 742848*w^2)*p^5)) +
    (((-1216512*A^2 - 51456*A*d + 423936*A*j - 554304*A*t - 80640*A*w - 46848*L - 137472*R + 3072*Z - 49920*d^2 + 72960*d*j - 29880*d*t + 213792*d*w - 27648*j^2 + 28032*j*t - 394752*j*w - 1788*t^2 + 83400*t*w - 119424*v - 514848*w^2)*p^4 +
    (-2998272*A^2 - 979968*A*d + 768000*A*j - 1890816*A*t + 3655680*A*w - 119040*L - 407040*R - 6912*Z - 19968*d^2 + 47616*d*j - 24000*d*t - 582912*d*w - 49152*j^2 - 5760*j*t - 82944*j*w - 4320*t^2 - 105216*t*w - 181248*v + 2007168*w^2)*p^3) +
    ((-1523712*A^2 - 1133568*A*d + 196608*A*j - 2777856*A*t + 4899840*A*w - 141312*L - 642048*R - 12288*Z + 3840*d^2 + 30720*d*j - 9600*d*t - 1116672*d*w - 12288*j^2 + 70656*j*w - 3456*t^2 - 322752*t*w - 12288*v + 4187904*w^2)*p^2 +
    ((491520*A^2 - 417792*A*d - 24576*A*j - 1665024*A*t + 1966080*A*w - 75264*L - 454656*R - 3072*Z - 5376*d^2 + 39936*d*j - 3072*d*t - 605184*d*w + 21504*j*t - 153600*j*w - 192*t^2 - 258432*t*w + 127488*v + 2726400*w^2)*p^1 +
    (294912*A^2 - 36864*A*d - 316416*A*t + 184320*A*w - 12288*L - 98304*R - 3072*d^2 + 12288*d*j - 384*d*t - 96768*d*w + 6144*j*t - 61440*j*w + 192*t^2 - 59520*t*w + 43008*v + 529920*w^2)))))


end QSR.Integration.Ord.AxisField.Lower
