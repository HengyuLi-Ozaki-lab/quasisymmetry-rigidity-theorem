import Common2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

noncomputable def numP2n {F : Type} [Field F] (p A t w d j v L R Z : F) : F :=
    (((-256*A^2)*p^5 +
    ((1024*A^2 - 256*A*d + 256*A*j + 640*A*w)*p^4 +
    (6144*A^2 - 160*A*t + 1280*A*w - 64*d^2 + 256*d*j + 512*d*w - 256*j^2 - 1024*j*w - 960*w^2)*p^3)) +
    ((-8192*A^2 - 768*A*d + 5120*A*j + 1088*A*t + 6400*A*w + 64*L + 128*R - 256*d^2 + 768*d*j + 2560*d*w - 512*j^2 - 3456*j*w - 32*t*w + 320*v - 5696*w^2)*p^2 +
    ((-53248*A^2 - 7168*A*d + 12288*A*j + 2560*A*t + 30720*A*w + 256*L + 512*R - 320*d^2 + 512*d*j - 128*d*t + 4416*d*w + 256*j*t - 2816*j*w + 4*t^2 + 1072*t*w + 640*v - 11904*w^2)*p^1 +
    (-49152*A^2 - 7168*A*d - 512*A*t + 35840*A*w + 256*L + 512*R - 128*d^2 - 128*d*t + 2688*d*w - 24*t^2 + 960*t*w - 8704*w^2))))

noncomputable def rateP2n {F : Type} [Field F] (p A t w d j v L R Z : F) : F :=
    (((256*A^2)*p^6 +
    ((4608*A^2 + 512*A*d - 512*A*j - 1280*A*w)*p^5 +
    (-10240*A^2 + 3072*A*d - 3072*A*j + 320*A*t - 8960*A*w + 192*d^2 - 768*d*j - 1536*d*w + 768*j^2 + 3072*j*w + 2880*w^2)*p^4)) +
    (((-102400*A^2 + 192*A*t - 12800*A*w - 128*L - 128*R + 896*d^2 - 3072*d*j - 8192*d*w + 2560*j^2 + 13056*j*w + 96*t*w - 640*v + 17152*w^2)*p^3 +
    (-61440*A^2 - 1024*A*d - 28672*A*j - 6528*A*t - 20480*A*w - 512*L - 768*R + 1344*d^2 - 3584*d*j + 256*d*t - 14656*d*w + 2048*j^2 - 512*j*t + 16640*j*w - 12*t^2 - 2080*t*w - 1920*v + 34688*w^2)*p^2) +
    ((335872*A^2 + 28672*A*d - 73728*A*j - 10752*A*t - 112640*A*w - 512*L - 1536*R + 640*d^2 - 1024*d*j + 128*d*t - 8832*d*w + 5632*j*w + 56*t^2 - 960*t*w - 1280*v + 23808*w^2)*p^1 +
    (393216*A^2 + 28672*A*d + 1024*A*t - 143360*A*w - 1024*R - 256*d*t - 96*t^2 + 1920*t*w))))


end QSR.Integration.Ord.AxisField.Lower
