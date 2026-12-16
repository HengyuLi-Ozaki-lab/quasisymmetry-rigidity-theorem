import DefsAP
import DefsAQ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.JointAR
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL RawAP

variable {F : Type} [_root_.Field F]

noncomputable def leadX (n t w ξ L J : F) := ax n t w L J-6*n*ξ
noncomputable def leadY (n t w ξ L J : F) := ay n t w L J-12*n*ξ
noncomputable def gap (n t w ζ L J : F) :=
  4*J+48*L-t-13*w+(-5*t+30*w+3*ζ)/n-4*t/n^2
noncomputable def dMu (n t w L x a d : F) :=
  -128*(2*x*L*n+L*a)+x*t*(n+6)-t*a+d*(10*n-20)+10*w*a
noncomputable def dGap (n t w ζ L x a d r : F) :=
  96*x*L+x*t-13*d+(5*x*t+30*d-3*r)/n-(-5*t+30*w+3*ζ)*a/n^2+4*x*t/n^2+8*t*a/n^3
noncomputable def corrQ (n t w L x a d r dr f : F) :=
  (f + (dMu n t w L x a d-x*mu n t w L+4*r+dr) + (n+4)*r)/2
noncomputable def corrB (n t w L x y r f g q : F) :=
  (-g+(12*y-58*x)*mu n t w L-182*r-6*x*MixedAK.h0 n t w L-40*f+(6*n+56)*q)/6
noncomputable def corrZ (n t w ξ L : F) := -2*n^2*ξ+mu n t w L/4
noncomputable def corrW (t w L A : F) := L*t-w^2-A
noncomputable def dotP (n t w ξ L J H A C D : F) := ((((((3*A*n^2)+(-6*A*n))+((-C*n^2)+((2*C*n)+(-D*n^2*(t⁻¹)))))+(((-2*D*n*(t⁻¹))+(112*J*L*n^2))+((672*J*L*n)+((-16*J*(n⁻¹)*t)+(-8*J*n^2*w)))))+((((16*J*n*w)+(-32*J*t))+((1344*L^2*n^2)+((3968*L^2*n)+(-864*L*(n⁻¹)*t))))+(((464*L*n^3*ξ)+((L*n^2*t)+(-416*L*n^2*w)))+((2784*L*n^2*ξ)+((-82*L*n*t)+(-440*L*n*w))))))+(((((-1168*L*t)+(4400*L*w))+((16*(n⁻¹)^3*t^2)+((28*(n⁻¹)^2*t^2)+(-120*(n⁻¹)^2*t*w))))+(((11*(n⁻¹)*t^2)+(-149*(n⁻¹)*t*w))+((-n^3*t*ξ)+((-28*n^3*w*ξ)+(-n^2*t*w)))))+((((6*n^2*t*ξ)+(18*n^2*w^2))+((56*n^2*w*ξ)+((n*t^2/4)+(21*n*t*w/2))))+(((-64*n*t*ξ)+((-106*n*w^2)+(-9*t^2)))+((189*t*w/2)+((-48*t*ξ)+(140*w^2)))))))
noncomputable def alpha (n t w ξ L J H A C D : F) := (((((((11*A*(n⁻¹)/2)+(-A/4))+((-C*(n⁻¹))+(C/4)))+(((3*D*(t⁻¹)/4)+(2*H^2*(n⁻¹)))+((-H^2)+(4*H*J*(n⁻¹)))))+((((-2*H*J)+(48*H*L*(n⁻¹)))+((-24*H*L)+(-4*H*(n⁻¹)^3*t)))+(((-3*H*(n⁻¹)^2*t)+(30*H*(n⁻¹)^2*w))+((3*H*(n⁻¹)*t)+(-21*H*(n⁻¹)*w)))))+(((((-6*H*n*ξ)+(-H*t/4))+((3*H*w)+(12*H*ξ)))+(((4*J^2*(n⁻¹))+(-2*J^2))+((80*J*L*(n⁻¹))+(-44*J*L))))+((((-6*J*(n⁻¹)^3*t)+(-3*J*(n⁻¹)^2*t))+((50*J*(n⁻¹)^2*w)+(7*J*(n⁻¹)*t/2)))+(((-41*J*(n⁻¹)*w)+(-8*J*n*ξ))+((-J*t/4)+((6*J*w)+(20*J*ξ)))))))+((((((384*L^2*(n⁻¹))+(-240*L^2))+((24*L*(n⁻¹)^3*t)+(-98*L*(n⁻¹)^2*t)))+(((480*L*(n⁻¹)^2*w)+(59*L*(n⁻¹)*t/2))+((-478*L*(n⁻¹)*w)+(-84*L*n*ξ))))+((((57*L*t/4)+(100*L*w))+((192*L*ξ)+(-8*(n⁻¹)^5*t^2)))+(((29*(n⁻¹)^4*t^2/4)+(15*(n⁻¹)^4*t*w))+((35*(n⁻¹)^3*t^2/8)+(-199*(n⁻¹)^3*t*w/4)))))+(((((150*(n⁻¹)^3*w^2)+(-27*(n⁻¹)^2*t^2/16))+((117*(n⁻¹)^2*t*w/4)+(6*(n⁻¹)^2*t*ξ)))+(((-205*(n⁻¹)^2*w^2)+(-5*(n⁻¹)*t^2/32))+((-89*(n⁻¹)*t*w/16)+(-63*(n⁻¹)*t*ξ/2))))+((((163*(n⁻¹)*w^2/2)+(120*(n⁻¹)*w*ξ))+((7*n*t*ξ/8)+(19*n*w*ξ)))+(((24*n*ξ^2)+(t*w/32))+((9*t*ξ/2)+((-11*w^2/2)+(-82*w*ξ))))))))
noncomputable def beta (n t w ξ L J H A C D : F) := (((((((-11*A*(n⁻¹))+(-11*A/2))+((2*C*(n⁻¹))+(C/2)))+(((-3*D*(t⁻¹)/2)+(-4*H^2*(n⁻¹)))+((2*H^2)+(-8*H*J*(n⁻¹)))))+((((4*H*J)+(-96*H*L*(n⁻¹)))+((48*H*L)+(8*H*(n⁻¹)^3*t)))+(((6*H*(n⁻¹)^2*t)+(-60*H*(n⁻¹)^2*w))+((-6*H*(n⁻¹)*t)+(42*H*(n⁻¹)*w)))))+(((((12*H*n*ξ)+(H*t/2))+((-6*H*w)+(-24*H*ξ)))+(((-8*J^2*(n⁻¹))+(-160*J*L*(n⁻¹)))+((8*J*L)+(12*J*(n⁻¹)^3*t))))+((((12*J*(n⁻¹)^2*t)+(-100*J*(n⁻¹)^2*w))+((-6*J*(n⁻¹)*t)+(32*J*(n⁻¹)*w)))+(((-4*J*n*ξ)+(-5*J*t/2))+((17*J*w)+((-40*J*ξ)+(-768*L^2*(n⁻¹))))))))+((((((96*L^2)+(-48*L*(n⁻¹)^3*t))+((172*L*(n⁻¹)^2*t)+(-960*L*(n⁻¹)^2*w)))+(((-29*L*(n⁻¹)*t)+(476*L*(n⁻¹)*w))+((-24*L*n*ξ)+(-119*L*t/2))))+((((164*L*w)+(-384*L*ξ))+((16*(n⁻¹)^5*t^2)+(-13*(n⁻¹)^4*t^2/2)))+(((-30*(n⁻¹)^4*t*w)+(-7*(n⁻¹)^3*t^2))+((169*(n⁻¹)^3*t*w/2)+((-300*(n⁻¹)^3*w^2)+(47*(n⁻¹)^2*t^2/8))))))+(((((-267*(n⁻¹)^2*t*w/4)+(-12*(n⁻¹)^2*t*ξ))+((260*(n⁻¹)^2*w^2)+(13*(n⁻¹)*t^2/8)))+(((-181*(n⁻¹)*t*w/8)+(57*(n⁻¹)*t*ξ))+((129*(n⁻¹)*w^2/2)+(-240*(n⁻¹)*w*ξ))))+((((-24*n^2*ξ^2)+(-9*n*t*ξ))+((53*n*w*ξ)+(-48*n*ξ^2)))+(((-7*t^2/16)+(10*t*w))+((t*ξ/2)+((-167*w^2/4)+(44*w*ξ))))))))
noncomputable def dotBeta (n t w ξ L J H A C D : F) := (((((((22*A*(n⁻¹))+(-11*A))+((-4*C*(n⁻¹))+(2*C)))+(((6*D*(t⁻¹))+(8*H^2*(n⁻¹)))+((-4*H^2)+(16*H*J*(n⁻¹)))))+((((-8*H*J)+(192*H*L*(n⁻¹)))+((-96*H*L)+(-16*H*(n⁻¹)^3*t)))+(((-12*H*(n⁻¹)^2*t)+(120*H*(n⁻¹)^2*w))+((12*H*(n⁻¹)*t)+((-84*H*(n⁻¹)*w)+(-24*H*n*ξ))))))+(((((-H*t)+(12*H*w))+((48*H*ξ)+(16*J^2*(n⁻¹))))+(((-8*J^2)+(320*J*L*(n⁻¹)))+((-352*J*L)+(-24*J*(n⁻¹)^3*t))))+((((-24*J*(n⁻¹)^2*t)+(200*J*(n⁻¹)^2*w))+((-4*J*(n⁻¹)*t)+(-184*J*(n⁻¹)*w)))+(((-40*J*n*ξ)+(-17*J*t))+((42*J*w)+((80*J*ξ)+(1536*L^2*(n⁻¹))))))))+((((((-3072*L^2)+(96*L*(n⁻¹)^3*t))+((-272*L*(n⁻¹)^2*t)+(1920*L*(n⁻¹)^2*w)))+(((402*L*(n⁻¹)*t)+(-4432*L*(n⁻¹)*w))+((-1728*L*n*ξ)+(-85*L*t))))+((((920*L*w)+(768*L*ξ))+((-32*(n⁻¹)^5*t^2)+(62*(n⁻¹)^4*t^2)))+(((60*(n⁻¹)^4*t*w)+(85*(n⁻¹)^3*t^2/2))+((-334*(n⁻¹)^3*t*w)+((600*(n⁻¹)^3*w^2)+(35*(n⁻¹)^2*t^2/2))))))+(((((239*(n⁻¹)^2*t*w/2)+(24*(n⁻¹)^2*t*ξ))+((-1120*(n⁻¹)^2*w^2)+(65*(n⁻¹)*t^2/8)))+(((-269*(n⁻¹)*t*w/2)+(-180*(n⁻¹)*t*ξ))+((546*(n⁻¹)*w^2)+(480*(n⁻¹)*w*ξ))))+((((-48*n^2*ξ^2)+(-95*n*t*ξ/2))+((164*n*w*ξ)+(96*n*ξ^2)))+(((-33*t^2/8)+(425*t*w/8))+((19*t*ξ)+((-68*w^2)+(-568*w*ξ))))))))
noncomputable def obsQ (n t w ξ L J H A C D : F) :=
  corrQ n t w L (leadX n t w ξ L J) (corrZ n t w ξ L) (corrW t w L A)
    (resP n t w ξ L J H A C D) (dotP n t w ξ L J H A C D) (resH n t w ξ L J H A C D)
noncomputable def obsB (n t w ξ L J H A C D : F) :=
  corrB n t w L (leadX n t w ξ L J) (leadY n t w ξ L J)
    (resP n t w ξ L J H A C D) (resH n t w ξ L J H A C D)
    (resG n t w ξ L J H A C D) (obsQ n t w ξ L J H A C D)

end QSR.Integration.Ord.AxisField.Lower.JointAR
