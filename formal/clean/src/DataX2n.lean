import Common2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

noncomputable def numX2n {F : Type} [Field F] (p A t w d j v L R Z : F) : F :=
    (((1024*A^2)*p^5 +
    ((6144*A^2 + 1024*A*d - 1024*A*j - 2560*A*w - 32*d^2 + 128*d*j + 576*d*w - 512*j*w - 1280*w^2)*p^4 +
    (8192*A^2 + 4608*A*d - 2048*A*j + 2048*A*t - 12800*A*w - 128*L + 256*R - 64*d^2 + 256*d*j - 144*d*t + 1728*d*w + 384*j*t - 1024*j*w + 1024*t*w - 640*v - 2048*w^2)*p^3)) +
    ((-16384*A^2 + 5120*A*d + 4096*A*j + 9472*A*t - 15360*A*w - 256*L + 1536*R + 128*d^2 - 512*d*j + 160*d*t + 1024*d*w - 512*j*t + 2048*j*w - 16*t^2 - 832*t*w - 3072*v + 3072*w^2)*p^2 +
    ((-49152*A^2 - 2048*A*d + 8192*A*j + 13312*A*t + 10240*A*w + 512*L + 3072*R + 256*d^2 - 1024*d*j - 64*d*t + 1792*d*w + 4096*j*w + 64*t^2 + 2624*t*w - 4608*v - 4096*w^2)*p^1 +
    (-32768*A^2 - 4096*A*d + 5120*A*t + 20480*A*w + 1024*L + 2048*R - 640*d*t + 4096*d*w - 256*t^2 + 4480*t*w - 2048*v - 16384*w^2))))


end QSR.Integration.Ord.AxisField.Lower
