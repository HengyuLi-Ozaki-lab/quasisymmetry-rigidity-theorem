import Common2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

noncomputable def numH2n {F : Type} [Field F] (p A t w d j v L R Z : F) : F :=
    (((256*A^2)*p^6 +
    ((1024*A^2 + 256*A*d - 256*A*j - 640*A*w)*p^5 +
    (-18432*A^2 - 896*A*d + 2048*A*j + 160*A*t + 3200*A*w + 80*d^2 - 448*d*j - 992*d*w + 512*j^2 + 2304*j*w + 2560*w^2)*p^4)) +
    (((-98304*A^2 - 9984*A*d + 9216*A*j - 2624*A*t + 34560*A*w - 384*R + 32*d^2 - 512*d*j + 24*d*t - 2688*d*w + 512*j^2 - 128*j*t + 4736*j*w - 288*t*w + 8640*w^2)*p^3 +
    (-126976*A^2 - 22528*A*d + 4096*A*j - 11264*A*t + 87040*A*w + 128*L - 1536*R - 768*d^2 + 1792*d*j - 64*d*t + 2240*d*w - 1024*j^2 - 4864*j*w - 8*t^2 - 720*t*w + 2432*v)*p^2) +
    ((49152*A^2 - 19456*A*d - 8192*A*j - 12288*A*t + 87040*A*w + 512*L - 1536*R - 1280*d^2 + 2048*d*j - 288*d*t + 11392*d*w + 512*j*t - 10240*j*w - 8*t^2 + 448*t*w + 5888*v - 25600*w^2)*p^1 +
    (131072*A^2 - 6144*A*d - 3072*A*t + 30720*A*w + 512*L - 512*d^2 - 128*d*t + 8192*d*w + 16*t^2 + 640*t*w + 2048*v - 23040*w^2))))


end QSR.Integration.Ord.AxisField.Lower
