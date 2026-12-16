import Conflict2p
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

noncomputable def quad2q {F : Type} [CommRing F] (u t w A j v L R h n X Y DX : F) : F :=
    (((-1536*A^2 - 1536*A*w)*u^6 +
    ((24576*A^2 - 2304*A*h - 768*A*j - 1200*A*t + 2880*A*w - 192*R)*u^5 +
    (-73728*A^2 + 768*A*DX + 2304*A*X - 6144*A*Y + 19968*A*h + 3072*A*j + 19776*A*t + 94848*A*w + 384*DX*w - 672*L + 2112*R - 768*Y*w + 576*h*w - 2496*j*w + 96*n - 1728*v + 5808*w^2)*u^4)) +
    (((-6144*A*DX - 4608*A*X + 36864*A*Y - 33792*A*h - 103872*A*t - 271872*A*w + 24*DX^2 + 576*DX*h + 192*DX*j + 36*DX*t + 48*DX*w + 4032*L - 9216*R - 768*X*j - 3456*X*w - 1536*Y*h - 768*Y*j - 624*Y*t - 21120*Y*w + 96*h*t + 4992*h*w - 192*j*t + 11520*j*w - 1728*n - 2304*t*w + 12288*v - 14976*w^2)*u^3 +
    (-38400*A*X + 211584*A*t + 253440*A*w + 384*DX^2 - 576*DX*X - 1920*DX*Y - 3456*DX*h - 1176*DX*t - 2592*DX*w - 3456*L + 20736*R + 768*X*Y - 3072*X*h + 3840*X*j - 288*X*t - 4224*X*w - 4608*Y^2 + 1536*Y*h + 7776*Y*t + 65664*Y*w - 3072*h*t - 60672*h*w + 1920*j*t - 13056*j*w + 6528*n - 24*t^2 + 3408*t*w - 17664*v - 178944*w^2)*u^2) +
    ((-122112*A*t - 3168*DX^2 + 384*DX*X + 16128*DX*Y + 6912*DX*h + 2880*DX*t + 2304*DX*w + 2688*X^2 + 6144*X*Y + 13824*X*h + 3840*X*t + 60288*X*w - 13440*Y*t - 115200*Y*w + 10368*h*t + 96768*h*w - 768*j*t - 6912*n + 1104*t^2 + 4224*t*w - 6912*v + 388224*w^2)*u^1 +
    (5184*DX^2 + 3456*DX*X - 20736*DX*Y + 576*DX*t + 51840*DX*w + 1728*X*t + 4608*Y*t + 384*t^2 + 35136*t*w))))

theorem quad_center2q {F : Type} [Field F] [CharZero F] (p A t w d j v L R h n : F) :
    quad2q (p+2) t w A j v L R h n (centerX2n p A t w d j) (centerY2n p A t w d j) (centerB2n p A t w d j)
      = gamma2o p A t w d j v L R (n+2*h*(d-4*j-7*w)) := by
  unfold quad2q centerX2n centerY2n centerB2n gamma2o
  ring

end QSR.Integration.Ord.AxisField.Lower
