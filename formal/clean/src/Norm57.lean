import Form57
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000

noncomputable def raw57 {F : Type} [Field F] (q j a b l k1 k2 k3 k4 j2 j3 j4 : F) : F :=
  ((((((-(2000*a*k1^6))+
    ((-(1360*q^4*j^2*a*k1^6))+
    (-(1200*q^4*b*k1^6))))+
    ((-(480*q^2*l*k1^6))+
    (2336*q*a*k1^4*k2+
    2872*q^5*j^2*a*k1^4*k2)))+
    ((2544*q^5*b*k1^4*k2+
    (984*q^3*l*k1^4*k2+
    320*q^2*a*k1^2*k2^2))+
    ((-(1280*q^6*j^2*a*k1^2*k2^2))+
    ((-(1152*q^6*b*k1^2*k2^2))+
    (-(384*q^4*l*k1^2*k2^2))))))+
    ((((-(192*q^3*a*k2^3))+
    (48*q^7*j^2*a*k2^3+
    48*q^7*b*k2^3))+
    ((-(600*q^2*a*k1^3*k3))+
    ((-(552*q^6*j^2*a*k1^3*k3))+
    (-(480*q^6*b*k1^3*k3)))))+
    (((-(216*q^4*l*k1^3*k3))+
    ((-(192*q^3*a*k1*k2*k3))+
    216*q^7*j^2*a*k1*k2*k3))+
    ((192*q^7*b*k1*k2*k3+
    72*q^5*l*k1*k2*k3)+
    (24*q^4*a*k3^2+
    88*q^3*a*k1^2*k4)))))+
    ((((56*q^7*j^2*a*k1^2*k4+
    (48*q^7*b*k1^2*k4+
    24*q^5*l*k1^2*k4))+
    (24*q^4*a*k2*k4+
    (708*q^6*j*a*k1^4*j2+
    (-(1272*q^7*j*a*k1^2*k2*j2)))))+
    ((156*q^8*j*a*k2^2*j2+
    (168*q^8*j*a*k1*k3*j2+
    436*q^8*a*k1^2*j2^2))+
    (128*q^12*j^2*a*k1^2*j2^2+
    (108*q^12*b*k1^2*j2^2+
    60*q^10*l*k1^2*j2^2))))+
    (((6*q^9*a*k2*j2^2+
    (12*q^13*j^2*a*k2*j2^2+
    12*q^13*b*k2*j2^2))+
    (39*q^14*j*a*j2^3+
    ((-(84*q^7*j*a*k1^3*j3))+
    (-(12*q^8*j*a*k1*k2*j3)))))+
    ((174*q^9*a*k1*j2*j3+
    (42*q^13*j^2*a*k1*j2*j3+
    36*q^13*b*k1*j2*j3))+
    ((18*q^11*l*k1*j2*j3+
    6*q^10*a*j3^2)+
    ((-(12*q^8*j*a*k1^2*j4))+
    6*q^10*a*j2*j4))))))

noncomputable def norm57 {F : Type} [Field F] (q j a b l k1 k2 k3 k4 j2 j3 j4 z w : F) : F :=
  ((((((-(2000*a*k1^6*z^4*w^2))+
    ((-(1360*q^4*j^2*a*k1^6*z^4*w^2))+
    (-(1200*q^4*b*k1^6*z^4*w^2))))+
    ((-(480*q^2*l*k1^6*z^4*w^2))+
    (2336*q*a*k1^4*k2*z^3*w^2+
    2872*q^5*j^2*a*k1^4*k2*z^3*w^2)))+
    ((2544*q^5*b*k1^4*k2*z^3*w^2+
    (984*q^3*l*k1^4*k2*z^3*w^2+
    320*q^2*a*k1^2*k2^2*z^2*w^2))+
    ((-(1280*q^6*j^2*a*k1^2*k2^2*z^2*w^2))+
    ((-(1152*q^6*b*k1^2*k2^2*z^2*w^2))+
    (-(384*q^4*l*k1^2*k2^2*z^2*w^2))))))+
    ((((-(192*q^3*a*k2^3*z*w^2))+
    (48*q^7*j^2*a*k2^3*z*w^2+
    48*q^7*b*k2^3*z*w^2))+
    ((-(600*q^2*a*k1^3*k3*z^2*w))+
    ((-(552*q^6*j^2*a*k1^3*k3*z^2*w))+
    (-(480*q^6*b*k1^3*k3*z^2*w)))))+
    (((-(216*q^4*l*k1^3*k3*z^2*w))+
    ((-(192*q^3*a*k1*k2*k3*z*w))+
    216*q^7*j^2*a*k1*k2*k3*z*w))+
    ((192*q^7*b*k1*k2*k3*z*w+
    72*q^5*l*k1*k2*k3*z*w)+
    (24*q^4*a*k3^2+
    88*q^3*a*k1^2*k4*z*w)))))+
    ((((56*q^7*j^2*a*k1^2*k4*z*w+
    (48*q^7*b*k1^2*k4*z*w+
    24*q^5*l*k1^2*k4*z*w))+
    (24*q^4*a*k2*k4*w+
    (708*q^6*j*a*k1^4*j2*z^3*w^2+
    (-(1272*q^7*j*a*k1^2*k2*j2*z^2*w^2)))))+
    ((156*q^8*j*a*k2^2*j2*z*w^2+
    (168*q^8*j*a*k1*k3*j2*z*w+
    436*q^8*a*k1^2*j2^2*z^2*w^2))+
    (128*q^12*j^2*a*k1^2*j2^2*z^2*w^2+
    (108*q^12*b*k1^2*j2^2*z^2*w^2+
    60*q^10*l*k1^2*j2^2*z^2*w^2))))+
    (((6*q^9*a*k2*j2^2*z*w^2+
    (12*q^13*j^2*a*k2*j2^2*z*w^2+
    12*q^13*b*k2*j2^2*z*w^2))+
    (39*q^14*j*a*j2^3*z*w^2+
    ((-(84*q^7*j*a*k1^3*j3*z^2*w))+
    (-(12*q^8*j*a*k1*k2*j3*z*w)))))+
    ((174*q^9*a*k1*j2*j3*z*w+
    (42*q^13*j^2*a*k1*j2*j3*z*w+
    36*q^13*b*k1*j2*j3*z*w))+
    ((18*q^11*l*k1*j2*j3*z*w+
    6*q^10*a*j3^2)+
    ((-(12*q^8*j*a*k1^2*j4*z*w))+
    6*q^10*a*j2*j4*w))))))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem read_g : read55 h r form57 =
    raw57 (k h) (j h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam)
    (δ (k h)) (δ^[2] (k h)) (δ^[3] (k h)) (δ^[4] (k h))
    (δ^[2] (j h)) (δ^[3] (j h)) (δ^[4] (j h)) := rfl

theorem norm_g {F : Type} [Field F] (q j a b l k1 k2 k3 k4 j2 j3 j4 z w ε : F) :
    ε^6*z^4*w^2*raw57 q j a b l k1 k2 k3 k4 j2 j3 j4 =
    norm57 q j a b l (ε*k1) (ε^2*z*k2) (ε^3*z^2*w*k3) (ε^4*z^3*w*k4) (ε^2*z*j2) (ε^3*z^2*w*j3) (ε^4*z^3*w*j4) z w := by
  unfold raw57 norm57
  ring

end QSR.Integration.Ord.AxisField.Fast
