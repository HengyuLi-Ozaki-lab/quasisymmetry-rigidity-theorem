import PartsW0o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

theorem normHW0o {F : Type} [Field F] (a c l w p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 k t x d f g v p q r e H b X Y Z : F)
    (ex : e*x=1) (et : t=e*H) (ej : e^2*k^2=e*b-4)
    (el : e^2*d=1+e*X) (em : e^3*f=2+e*Y) (en : e^4*g=6+e*Z) :
    let J := e^2*k^2
    let U := e*x
    let L := e^2*d
    let T := e*p
    let Q := e^2*q
    let A := e^3*r
    e^4*directHW1j a c l w p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 k t x d f g v p q r =
    e*(48*a^2*((3*b+2*Y+Z)*v-(e^2*r+2*(e*q)+2*p)) +
       (e*(hTailW0o a c l w p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 t v e J U L T Q + hLowW0o a l w p7 v e H b X Y Z) +
        T*hPW0o a w e b X Y + Q*hQW0o a w b X + A*hNW0o a w)) := by
  intro J U L T Q A
  let M := e^3*f
  let N := e^4*g
  have id : e^4*directHW1j a c l w p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 k t x d f g v p q r =
    (-48*A*U*a^2 + 48*A*a^2*e*w + 48*J*L*a^2*v - 12*J*Q*a^2 + 24*J*T*U*a^2 - 12*J*T*a^2*e*w + 96*J*U^2*a^2*v - 96*J*U*a^3*e*l*w + 36*J*U*a^3*e*p7 - 72*J*U*a^2*e*v*w - 752*L^2*a^4*t^2 + 96*L^2*a^2*v - 48*L*Q*a^2 - 96*L*T*U*a^2 + 96*L*T*a^2*e*w + 2704*L*U^2*a^4*t^2 - 1584*L*U*a^4*e*t^2*w - 384*L*U*a^3*e*l*w + 144*L*U*a^3*e*p7 + 144*L*U*a^2*e*v*w + 48*M*T*a^2 - 752*M*U*a^4*t^2 + 96*M*U*a^2*v + 968*M*a^4*e*t^2*w - 216*M*a^2*e*v*w - 48*N*a^4*t^2 + 48*N*a^2*v - 96*Q*U^2*a^2 + 312*Q*U*a^2*e*w + 168*T*U^2*a^2*e*w - 1248*U^4*a^4*t^2 + 1664*U^3*a^4*e*t^2*w) + e^2*hTailW0o a c l w p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 t v e J U L T Q := by
    unfold directHW1j hTailW0o J U L M N T Q A
    ring
  rw [id,show U=1 from ex,show J=e*b-4 from ej,show L=1+e*X from el,
    show M=2+e*Y from em,show N=6+e*Z from en,et]
  unfold hLowW0o hPW0o hQW0o hNW0o T Q A
  ring

end QSR.Integration.Ord.AxisField.Lower
