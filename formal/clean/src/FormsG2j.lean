import Slots2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def unscaledG2j {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 x p f j y v g i : F) : F :=
    ((((((((-((496*(a^5))*(b*(t*(x^4)))))+
    ((208*((a^5)*b))*(t*((x^2)*p))))+
    ((-((896*((a^5)*b))*(t*(x*f))))+
    ((-((752*(a^5))*(b*(t*(p^2)))))+
    (((144*(a^4))*(b*lam))*((w*(t^2))*(x*p))))))+
    (((-((432*((a^4)*b))*(((t^2)*r7)*(x*p))))+
    (((384*(a^4))*((lam^2)*(t*(x^4))))+
    (-((768*((a^4)*(lam^2)))*(t*((x^2)*p))))))+
    (((48*((a^4)*(lam^2)))*(t*(x*f)))+
    (((48*(a^4))*((lam^2)*(t*(p^2))))+
    (-((240*(a^4))*((w^2)*(t*(x^4)))))))))+
    ((((-((320*((a^4)*(w^2)))*(t*((x^2)*p))))+
    ((-((928*((a^4)*(w^2)))*(t*(x*f))))+
    (-((784*(a^4))*((w^2)*(t*(p^2)))))))+
    ((-((240*((a^4)*w))*((t^2)*(r6*(x^3)))))+
    ((-((816*((a^4)*w))*(((t^2)*r6)*(x*p))))+
    ((1200*(a^4))*(w*((t^2)*(x^3)))))))+
    ((((1600*((a^4)*w))*((t^2)*(x*p)))+
    (((272*(a^4))*(w*((t^2)*f)))+
    (-((1248*(a^4))*(w*(t*(x^5)))))))+
    (((800*((a^4)*w))*(t*((x^3)*p)))+
    ((-((1792*((a^4)*w))*(t*((x^2)*f))))+
    (-((1088*((a^4)*w))*(t*(x*(p^2))))))))))+
    ((((((608*((a^4)*w))*(t*(x*j)))+
    ((1536*((a^4)*w))*(t*(p*f))))+
    ((-((120*(a^4))*((t^3)*(r6*p))))+
    (((144*(a^4))*((t^3)*(x^2)))+
    ((288*(a^4))*((t^3)*p)))))+
    ((((960*((a^4)*(t^2)))*(r6*((x^2)*p)))+
    ((-((480*((a^4)*(t^2)))*(r6*(x*f))))+
    (-((480*(a^4))*((t^2)*(r6*(p^2)))))))+
    (((192*(a^4))*((t^2)*(x^4)))+
    ((-((560*(a^4))*((t^2)*((x^2)*p))))+
    ((1232*(a^4))*((t^2)*(x*f)))))))+
    (((((912*(a^4))*((t^2)*(p^2)))+
    ((-((1536*(a^4))*(t*(x^6))))+
    ((5376*(a^4))*(t*((x^4)*p)))))+
    ((-((2368*(a^4))*(t*((x^3)*f))))+
    ((-((1088*(a^4))*(t*((x^2)*(p^2)))))+
    ((896*(a^4))*(t*((x^2)*j))))))+
    ((((384*((a^4)*t))*(x*(p*f)))+
    ((-((960*(a^4))*(t*(p^3))))+
    ((192*(a^4))*(t*(p*j)))))+
    (((192*(a^4))*(t*(f^2)))+
    (((22032*(a^4))*((x^4)*y))+
    (-((6560*(a^4))*((x^3)*v)))))))))+
    ((((((-((26192*(a^4))*((x^2)*(p*y))))+
    ((240*(a^4))*((x^2)*g)))+
    (((304*(a^4))*(x*(p*v)))+
    (((3296*(a^4))*(x*(f*y)))+
    ((16*(a^4))*(x*i)))))+
    ((((3072*(a^4))*((p^2)*y))+
    (((672*(a^4))*(p*g))+
    ((240*(a^4))*(f*v))))+
    (((48*(a^4))*(j*y))+
    (((144*((a^3)*b))*((w*(t^2))*(r8*(x^3))))+
    (((432*(a^3))*(b*w))*(((t^2)*r8)*(x*p)))))))+
    (((((72*((a^3)*b))*((t^3)*(r8*p)))+
    ((-((576*((a^3)*b))*(((t^2)*r8)*((x^2)*p))))+
    ((288*((a^3)*b))*(((t^2)*r8)*(x*f)))))+
    (((288*((a^3)*b))*((t^2)*(r8*(p^2))))+
    ((-((52*((a^3)*b))*(t*((x^2)*(y^2)))))+
    ((352*((a^3)*b))*((t*x)*(y*v))))))+
    (((-((300*((a^3)*b))*(t*(p*(y^2)))))+
    ((-((224*((a^3)*b))*(t*(y*g))))+
    (-((188*(a^3))*(b*(t*(v^2)))))))+
    (((96*((a^3)*lam))*((w^3)*((t^2)*(x^3))))+
    (((96*((a^3)*lam))*(((w^3)*(t^2))*(x*p)))+
    ((48*((a^3)*lam))*((w^2)*((t^3)*p))))))))+
    (((((-((384*((a^3)*lam))*(((w^2)*(t^2))*((x^2)*p))))+
    ((192*((a^3)*lam))*(((w^2)*(t^2))*(x*f))))+
    (((192*((a^3)*lam))*((w^2)*((t^2)*(p^2))))+
    ((-((1104*((a^3)*lam))*((w*t)*((x^3)*y))))+
    (-((72*((a^3)*lam))*((w*t)*((x^2)*v)))))))+
    (((((864*(a^3))*(lam*w))*((t*x)*(p*y)))+
    (((72*((a^3)*lam))*((w*t)*(x*g)))+
    (-((72*((a^3)*lam))*((w*t)*(f*y))))))+
    (((168*((a^3)*lam))*((t^2)*(x*v)))+
    ((-((120*((a^3)*lam))*((t^2)*(p*y))))+
    (-((84*(a^3))*(lam*((t^2)*g))))))))+
    ((((-((768*((a^3)*lam))*(t*((x^4)*y))))+
    (((192*((a^3)*lam))*(t*((x^3)*v)))+
    ((2688*((a^3)*lam))*((t*(x^2))*(p*y)))))+
    (((192*((a^3)*lam))*(t*((x^2)*g)))+
    ((-((288*((a^3)*lam))*((t*x)*(p*v))))+
    (-((960*((a^3)*lam))*((t*x)*(f*y)))))))+
    (((-((48*((a^3)*lam))*(t*(x*i))))+
    ((-((768*((a^3)*lam))*(t*((p^2)*y))))+
    (-((48*((a^3)*lam))*(t*(p*g))))))+
    (((48*((a^3)*lam))*(t*(f*v)))+
    (((48*((a^3)*lam))*(t*(j*y)))+
    ((264*((a^3)*(w^2)))*((t^2)*(r7*(x^3)))))))))))+
    ((((((((264*((a^3)*(w^2)))*(((t^2)*r7)*(x*p)))+
    ((132*((a^3)*w))*((t^3)*(r7*p))))+
    ((-((1056*((a^3)*w))*(((t^2)*r7)*((x^2)*p))))+
    (((528*((a^3)*w))*(((t^2)*r7)*(x*f)))+
    ((528*((a^3)*w))*((t^2)*(r7*(p^2)))))))+
    (((-((48*((a^3)*(t^2)))*(r5*(x*v))))+
    (((24*(a^3))*((t^2)*(r5*g)))+
    ((288*((a^3)*t))*((r7*x)*(p*y)))))+
    ((((36*(a^2))*(b*lam))*((w*(t^2))*(y*v)))+
    ((-((108*((a^2)*b))*(((t^2)*r7)*(y*v))))+
    ((96*((a^2)*(lam^2)))*(t*((x^2)*(y^2))))))))+
    ((((-((168*((a^2)*(lam^2)))*((t*x)*(y*v))))+
    ((-((24*((a^2)*(lam^2)))*(t*(p*(y^2)))))+
    ((12*((a^2)*(lam^2)))*(t*(y*g)))))+
    (((12*(a^2))*((lam^2)*(t*(v^2))))+
    (((168*((a^2)*(w^2)))*(t*((x^2)*(y^2))))+
    ((288*((a^2)*(w^2)))*((t*x)*(y*v))))))+
    (((-((368*((a^2)*(w^2)))*(t*(p*(y^2)))))+
    ((-((232*((a^2)*(w^2)))*(t*(y*g))))+
    (-((196*(a^2))*((w^2)*(t*(v^2)))))))+
    ((-((60*((a^2)*w))*(((t^2)*r6)*(x*(y^2)))))+
    ((-((204*((a^2)*w))*(((t^2)*r6)*(y*v))))+
    (-((216*((a^2)*w))*((t^2)*(x*(y^2))))))))))+
    ((((((180*((a^2)*w))*((t^2)*(y*v)))+
    (-((72*((a^2)*w))*(t*((x^3)*(y^2))))))+
    (((496*((a^2)*w))*((t*(x^2))*(y*v)))+
    ((-((1232*((a^2)*w))*((t*x)*(p*(y^2)))))+
    (-((784*((a^2)*w))*((t*x)*(y*g)))))))+
    (((-((520*((a^2)*w))*(t*(x*(v^2)))))+
    (((248*((a^2)*w))*((t*p)*(y*v)))+
    ((336*((a^2)*w))*(t*(f*(y^2))))))+
    (((152*((a^2)*w))*(t*(y*i)))+
    (((384*((a^2)*w))*(t*(v*g)))+
    ((240*((a^2)*(t^2)))*((r6*x)*(y*v)))))))+
    ((((-((120*((a^2)*(t^2)))*(r6*(y*g))))+
    ((-((120*(a^2))*((t^2)*(r6*(v^2)))))+
    ((48*(a^2))*((t^2)*((x^2)*(y^2))))))+
    ((-((456*((a^2)*(t^2)))*(x*(y*v))))+
    ((-((144*(a^2))*((t^2)*(p*(y^2)))))+
    ((300*(a^2))*((t^2)*(y*g))))))+
    ((((288*(a^2))*((t^2)*(v^2)))+
    (((480*((a^2)*t))*((x^3)*(y*v)))+
    ((192*((a^2)*t))*((x^2)*(p*(y^2))))))+
    ((-((976*((a^2)*t))*((x^2)*(y*g))))+
    ((-((688*(a^2))*(t*((x^2)*(v^2)))))+
    ((1376*((a^2)*t))*((x*p)*(y*v)))))))))+
    (((((((384*((a^2)*t))*(x*(f*(y^2))))+
    ((416*((a^2)*t))*(x*(y*i))))+
    (((720*((a^2)*t))*(x*(v*g)))+
    ((-((192*(a^2))*(t*((p^2)*(y^2)))))+
    (-((96*((a^2)*t))*(p*(y*g)))))))+
    (((-((240*(a^2))*(t*(p*(v^2)))))+
    ((-((528*((a^2)*t))*(f*(y*v))))+
    (-((192*(a^2))*(t*(j*(y^2)))))))+
    (((48*(a^2))*(t*(v*i)))+
    (((48*(a^2))*(t*(g^2)))+
    ((2308*(a^2))*((x^2)*(y^3)))))))+
    ((((-((4028*(a^2))*(x*((y^2)*v))))+
    ((-((384*(a^2))*(p*(y^3))))+
    ((624*(a^2))*((y^2)*g))))+
    (((780*(a^2))*(y*(v^2)))+
    ((((36*a)*(b*w))*(((t^2)*r8)*(x*(y^2))))+
    (((108*a)*(b*w))*(((t^2)*r8)*(y*v))))))+
    (((-(((144*a)*(b*(t^2)))*((r8*x)*(y*v))))+
    (((72*(a*b))*(((t^2)*r8)*(y*g)))+
    ((72*(a*b))*((t^2)*(r8*(v^2))))))+
    (((18*a)*(b*(t*(y^4))))+
    (((24*(a*lam))*(((w^3)*(t^2))*(x*(y^2))))+
    ((24*(a*lam))*(((w^3)*(t^2))*(y*v))))))))+
    (((((-(((96*a)*(lam*(w^2)))*(((t^2)*x)*(y*v))))+
    (((48*(a*lam))*(((w^2)*(t^2))*(y*g)))+
    ((48*(a*lam))*((w^2)*((t^2)*(v^2))))))+
    ((-((276*(a*lam))*((w*t)*(x*(y^3)))))+
    (((198*(a*lam))*((w*t)*((y^2)*v)))+
    (-((192*(a*lam))*(t*((x^2)*(y^3))))))))+
    ((((672*(a*lam))*((t*x)*((y^2)*v)))+
    (((48*(a*lam))*(t*(p*(y^3))))+
    (-((192*(a*lam))*(t*((y^2)*g))))))+
    ((-((264*(a*lam))*(t*(y*(v^2)))))+
    (((66*(a*(w^2)))*(((t^2)*r7)*(x*(y^2))))+
    ((66*(a*(w^2)))*(((t^2)*r7)*(y*v)))))))+
    ((((-(((264*a)*(w*(t^2)))*((r7*x)*(y*v))))+
    (((132*(a*w))*(((t^2)*r7)*(y*g)))+
    ((132*(a*w))*((t^2)*(r7*(v^2))))))+
    (((72*(a*t))*(r7*((y^2)*v)))+
    (((57*(w^2))*(t*(y^4)))+
    ((60*w)*(t*(x*(y^4)))))))+
    (((-((234*w)*(t*((y^3)*v))))+
    (((96*t)*((x^2)*(y^4)))+
    (-((144*t)*(x*((y^3)*v))))))+
    ((-((24*t)*(p*(y^4))))+
    (((192*t)*((y^2)*(v^2)))+
    (-(120*(y^5)))))))))))

noncomputable def scaledG2j {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 x P N J y v g i e : F) : F :=
    ((((((((-((496*((a^5)*b))*(t*((x^4)*(e^2)))))+
    ((208*((a^5)*b))*((t*(x^2))*(P*(e^2)))))+
    ((-((896*((a^5)*b))*((t*x)*(N*(e^2)))))+
    ((-((752*((a^5)*b))*(t*((P^2)*(e^2)))))+
    (((144*(a^4))*(b*lam))*((w*(t^2))*(x*(P*(e^2))))))))+
    (((-(((432*(a^4))*(b*(t^2)))*((r7*x)*(P*(e^2)))))+
    (((384*((a^4)*(lam^2)))*(t*((x^4)*(e^2))))+
    (-((768*((a^4)*(lam^2)))*((t*(x^2))*(P*(e^2)))))))+
    (((48*((a^4)*(lam^2)))*((t*x)*(N*(e^2))))+
    (((48*((a^4)*(lam^2)))*(t*((P^2)*(e^2))))+
    (-((240*((a^4)*(w^2)))*(t*((x^4)*(e^2)))))))))+
    ((((-((320*((a^4)*(w^2)))*((t*(x^2))*(P*(e^2)))))+
    ((-((928*((a^4)*(w^2)))*((t*x)*(N*(e^2)))))+
    (-((784*((a^4)*(w^2)))*(t*((P^2)*(e^2)))))))+
    ((-((240*((a^4)*w))*(((t^2)*r6)*((x^3)*(e^2)))))+
    ((-(((816*(a^4))*(w*(t^2)))*((r6*x)*(P*(e^2)))))+
    ((1200*((a^4)*w))*((t^2)*((x^3)*(e^2)))))))+
    ((((1600*((a^4)*w))*(((t^2)*x)*(P*(e^2))))+
    (((272*((a^4)*w))*((t^2)*(N*(e^2))))+
    (-((1248*((a^4)*w))*(t*((x^5)*e))))))+
    (((800*((a^4)*w))*((t*(x^3))*(P*e)))+
    ((-((1792*((a^4)*w))*((t*(x^2))*(N*e))))+
    (-((1088*((a^4)*w))*((t*x)*((P^2)*e)))))))))+
    ((((((608*((a^4)*w))*((t*x)*(J*e)))+
    ((1536*((a^4)*w))*((t*P)*(N*e))))+
    ((-((120*((a^4)*(t^3)))*(r6*(P*(e^2)))))+
    (((144*(a^4))*((t^3)*((x^2)*(e^2))))+
    ((288*(a^4))*((t^3)*(P*(e^2)))))))+
    ((((960*((a^4)*(t^2)))*((r6*(x^2))*(P*e)))+
    ((-((480*((a^4)*(t^2)))*((r6*x)*(N*e))))+
    (-((480*((a^4)*(t^2)))*(r6*((P^2)*e))))))+
    (((192*(a^4))*((t^2)*((x^4)*e)))+
    ((-((560*((a^4)*(t^2)))*((x^2)*(P*e))))+
    ((1232*((a^4)*(t^2)))*(x*(N*e)))))))+
    (((((912*(a^4))*((t^2)*((P^2)*e)))+
    ((-((1536*(a^4))*(t*(x^6))))+
    ((5376*(a^4))*(t*((x^4)*P)))))+
    ((-((2368*(a^4))*(t*((x^3)*N))))+
    ((-((1088*(a^4))*(t*((x^2)*(P^2)))))+
    ((896*(a^4))*(t*((x^2)*J))))))+
    ((((384*((a^4)*t))*(x*(P*N)))+
    ((-((960*(a^4))*(t*(P^3))))+
    ((192*(a^4))*(t*(P*J)))))+
    (((192*(a^4))*(t*(N^2)))+
    (((22032*(a^4))*((x^4)*(y*(e^2))))+
    (-((6560*(a^4))*((x^3)*(v*(e^2)))))))))))+
    ((((((-((26192*((a^4)*(x^2)))*(P*(y*(e^2)))))+
    ((240*(a^4))*((x^2)*(g*(e^2)))))+
    (((304*((a^4)*x))*(P*(v*(e^2))))+
    (((3296*((a^4)*x))*(N*(y*(e^2))))+
    ((16*(a^4))*(x*(i*(e^2)))))))+
    ((((3072*(a^4))*((P^2)*(y*(e^2))))+
    (((672*(a^4))*(P*(g*(e^2))))+
    ((240*(a^4))*(N*(v*(e^2))))))+
    (((48*(a^4))*(J*(y*(e^2))))+
    ((((144*(a^3))*(b*w))*(((t^2)*r8)*((x^3)*(e^2))))+
    (((432*(a^3))*(b*w))*(((t^2)*r8)*(x*(P*(e^2)))))))))+
    (((((72*((a^3)*b))*(((t^3)*r8)*(P*(e^2))))+
    ((-(((576*(a^3))*(b*(t^2)))*((r8*(x^2))*(P*e))))+
    (((288*(a^3))*(b*(t^2)))*((r8*x)*(N*e)))))+
    (((288*((a^3)*b))*(((t^2)*r8)*((P^2)*e)))+
    ((-((52*((a^3)*b))*((t*(x^2))*((y^2)*(e^2)))))+
    (((352*(a^3))*(b*t))*((x*y)*(v*(e^2)))))))+
    (((-((300*((a^3)*b))*((t*P)*((y^2)*(e^2)))))+
    ((-((224*((a^3)*b))*((t*y)*(g*(e^2)))))+
    (-((188*((a^3)*b))*(t*((v^2)*(e^2)))))))+
    (((96*((a^3)*lam))*(((w^3)*(t^2))*((x^3)*(e^2))))+
    ((((96*(a^3))*(lam*(w^3)))*(((t^2)*x)*(P*(e^2))))+
    ((48*((a^3)*lam))*(((w^2)*(t^3))*(P*(e^2)))))))))+
    (((((-(((384*(a^3))*(lam*(w^2)))*(((t^2)*(x^2))*(P*e))))+
    (((192*(a^3))*(lam*(w^2)))*(((t^2)*x)*(N*e))))+
    (((192*((a^3)*lam))*(((w^2)*(t^2))*((P^2)*e)))+
    ((-(((1104*(a^3))*(lam*w))*((t*(x^3))*(y*(e^2)))))+
    (-(((72*(a^3))*(lam*w))*((t*(x^2))*(v*(e^2))))))))+
    (((((864*(a^3))*(lam*w))*((t*x)*(P*(y*(e^2)))))+
    ((((72*(a^3))*(lam*w))*((t*x)*(g*(e^2))))+
    (-(((72*(a^3))*(lam*w))*((t*N)*(y*(e^2)))))))+
    (((168*((a^3)*lam))*(((t^2)*x)*(v*(e^2))))+
    ((-((120*((a^3)*lam))*(((t^2)*P)*(y*(e^2)))))+
    (-((84*((a^3)*lam))*((t^2)*(g*(e^2)))))))))+
    ((((-((768*((a^3)*lam))*((t*(x^4))*(y*e))))+
    (((192*((a^3)*lam))*((t*(x^3))*(v*e)))+
    (((2688*(a^3))*(lam*t))*(((x^2)*P)*(y*e)))))+
    (((192*((a^3)*lam))*((t*(x^2))*(g*e)))+
    ((-(((288*(a^3))*(lam*t))*((x*P)*(v*e))))+
    (-(((960*(a^3))*(lam*t))*((x*N)*(y*e)))))))+
    (((-((48*((a^3)*lam))*((t*x)*(i*e))))+
    ((-((768*((a^3)*lam))*((t*(P^2))*(y*e))))+
    (-((48*((a^3)*lam))*((t*P)*(g*e))))))+
    (((48*((a^3)*lam))*((t*N)*(v*e)))+
    (((48*((a^3)*lam))*((t*J)*(y*e)))+
    ((264*((a^3)*(w^2)))*(((t^2)*r7)*((x^3)*(e^2)))))))))))+
    (((((((((264*(a^3))*((w^2)*(t^2)))*((r7*x)*(P*(e^2))))+
    ((132*((a^3)*w))*(((t^3)*r7)*(P*(e^2)))))+
    ((-(((1056*(a^3))*(w*(t^2)))*((r7*(x^2))*(P*e))))+
    ((((528*(a^3))*(w*(t^2)))*((r7*x)*(N*e)))+
    ((528*((a^3)*w))*(((t^2)*r7)*((P^2)*e))))))+
    (((-((48*((a^3)*(t^2)))*((r5*x)*(v*(e^2)))))+
    (((24*((a^3)*(t^2)))*(r5*(g*(e^2))))+
    (((288*(a^3))*(t*r7))*((x*P)*(y*(e^2))))))+
    ((((36*(a^2))*(b*lam))*((w*(t^2))*(y*(v*(e^2)))))+
    ((-(((108*(a^2))*(b*(t^2)))*((r7*y)*(v*(e^2)))))+
    ((96*((a^2)*(lam^2)))*((t*(x^2))*((y^2)*(e^2))))))))+
    ((((-(((168*(a^2))*((lam^2)*t))*((x*y)*(v*(e^2)))))+
    ((-((24*((a^2)*(lam^2)))*((t*P)*((y^2)*(e^2)))))+
    ((12*((a^2)*(lam^2)))*((t*y)*(g*(e^2))))))+
    (((12*((a^2)*(lam^2)))*(t*((v^2)*(e^2))))+
    (((168*((a^2)*(w^2)))*((t*(x^2))*((y^2)*(e^2))))+
    (((288*(a^2))*((w^2)*t))*((x*y)*(v*(e^2)))))))+
    (((-((368*((a^2)*(w^2)))*((t*P)*((y^2)*(e^2)))))+
    ((-((232*((a^2)*(w^2)))*((t*y)*(g*(e^2)))))+
    (-((196*((a^2)*(w^2)))*(t*((v^2)*(e^2)))))))+
    ((-(((60*(a^2))*(w*(t^2)))*((r6*x)*((y^2)*(e^2)))))+
    ((-(((204*(a^2))*(w*(t^2)))*((r6*y)*(v*(e^2)))))+
    (-((216*((a^2)*w))*(((t^2)*x)*((y^2)*(e^2))))))))))+
    ((((((180*((a^2)*w))*(((t^2)*y)*(v*(e^2))))+
    (-((72*((a^2)*w))*((t*(x^3))*((y^2)*e)))))+
    ((((496*(a^2))*(w*t))*(((x^2)*y)*(v*e)))+
    ((-(((1232*(a^2))*(w*t))*((x*P)*((y^2)*e))))+
    (-(((784*(a^2))*(w*t))*((x*y)*(g*e)))))))+
    (((-((520*((a^2)*w))*((t*x)*((v^2)*e))))+
    ((((248*(a^2))*(w*t))*((P*y)*(v*e)))+
    ((336*((a^2)*w))*((t*N)*((y^2)*e)))))+
    (((152*((a^2)*w))*((t*y)*(i*e)))+
    (((384*((a^2)*w))*((t*v)*(g*e)))+
    (((240*(a^2))*((t^2)*r6))*((x*y)*(v*e)))))))+
    ((((-((120*((a^2)*(t^2)))*((r6*y)*(g*e))))+
    ((-((120*((a^2)*(t^2)))*(r6*((v^2)*e))))+
    ((48*((a^2)*(t^2)))*((x^2)*((y^2)*e)))))+
    ((-((456*((a^2)*(t^2)))*((x*y)*(v*e))))+
    ((-((144*((a^2)*(t^2)))*(P*((y^2)*e))))+
    ((300*((a^2)*(t^2)))*(y*(g*e))))))+
    ((((288*(a^2))*((t^2)*((v^2)*e)))+
    (((480*((a^2)*t))*((x^3)*(y*v)))+
    ((192*((a^2)*t))*((x^2)*(P*(y^2))))))+
    ((-((976*((a^2)*t))*((x^2)*(y*g))))+
    ((-((688*(a^2))*(t*((x^2)*(v^2)))))+
    ((1376*((a^2)*t))*((x*P)*(y*v)))))))))+
    (((((((384*((a^2)*t))*(x*(N*(y^2))))+
    ((416*((a^2)*t))*(x*(y*i))))+
    (((720*((a^2)*t))*(x*(v*g)))+
    ((-((192*(a^2))*(t*((P^2)*(y^2)))))+
    (-((96*((a^2)*t))*(P*(y*g)))))))+
    (((-((240*(a^2))*(t*(P*(v^2)))))+
    ((-((528*((a^2)*t))*(N*(y*v))))+
    (-((192*(a^2))*(t*(J*(y^2)))))))+
    (((48*(a^2))*(t*(v*i)))+
    (((48*(a^2))*(t*(g^2)))+
    ((2308*(a^2))*((x^2)*((y^3)*(e^2))))))))+
    ((((-((4028*((a^2)*x))*((y^2)*(v*(e^2)))))+
    ((-((384*(a^2))*(P*((y^3)*(e^2)))))+
    ((624*(a^2))*((y^2)*(g*(e^2))))))+
    (((780*(a^2))*(y*((v^2)*(e^2))))+
    ((((36*a)*(b*w))*(((t^2)*r8)*(x*((y^2)*(e^2)))))+
    (((108*a)*(b*w))*(((t^2)*r8)*(y*(v*(e^2))))))))+
    (((-(((144*a)*(b*(t^2)))*((r8*x)*(y*(v*e)))))+
    ((((72*a)*(b*(t^2)))*((r8*y)*(g*e)))+
    ((72*(a*b))*(((t^2)*r8)*((v^2)*e)))))+
    (((18*(a*b))*(t*((y^4)*(e^2))))+
    ((((24*a)*(lam*(w^3)))*(((t^2)*x)*((y^2)*(e^2))))+
    (((24*a)*(lam*(w^3)))*(((t^2)*y)*(v*(e^2)))))))))+
    (((((-(((96*a)*(lam*(w^2)))*(((t^2)*x)*(y*(v*e)))))+
    ((((48*a)*(lam*(w^2)))*(((t^2)*y)*(g*e)))+
    ((48*(a*lam))*(((w^2)*(t^2))*((v^2)*e)))))+
    ((-(((276*a)*(lam*w))*((t*x)*((y^3)*(e^2)))))+
    ((((198*a)*(lam*w))*((t*(y^2))*(v*(e^2))))+
    (-((192*(a*lam))*((t*(x^2))*((y^3)*e)))))))+
    (((((672*a)*(lam*t))*((x*(y^2))*(v*e)))+
    (((48*(a*lam))*((t*P)*((y^3)*e)))+
    (-((192*(a*lam))*((t*(y^2))*(g*e))))))+
    ((-((264*(a*lam))*((t*y)*((v^2)*e))))+
    ((((66*a)*((w^2)*(t^2)))*((r7*x)*((y^2)*(e^2))))+
    (((66*a)*((w^2)*(t^2)))*((r7*y)*(v*(e^2))))))))+
    ((((-(((264*a)*(w*(t^2)))*((r7*x)*(y*(v*e)))))+
    ((((132*a)*(w*(t^2)))*((r7*y)*(g*e)))+
    ((132*(a*w))*(((t^2)*r7)*((v^2)*e)))))+
    (((72*(a*t))*((r7*(y^2))*(v*(e^2))))+
    (((57*(w^2))*(t*((y^4)*(e^2))))+
    ((60*(w*t))*(x*((y^4)*e))))))+
    (((-((234*(w*t))*((y^3)*(v*e))))+
    (((96*t)*((x^2)*(y^4)))+
    (-((144*t)*(x*((y^3)*v))))))+
    ((-((24*t)*(P*(y^4))))+
    (((192*t)*((y^2)*(v^2)))+
    (-(120*((y^5)*(e^2))))))))))))

noncomputable def scaledFormG2j : Form65 :=
    (.add (.add (.add (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 496) (.mul (powHW1j (.atom 2) 5) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j x0Form2j 4) (powHW1j (.atom 9) 2)))))
    (.mul (.mul (.lit 208) (.mul (powHW1j (.atom 2) 5) (.atom 3))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul x1Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 896) (.mul (powHW1j (.atom 2) 5) (.atom 3))) (.mul (.mul (.atom 14) x0Form2j) (.mul x2Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 752) (.mul (powHW1j (.atom 2) 5) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j x1Form2j 2) (powHW1j (.atom 9) 2)))))
    (.mul (.mul (.mul (.lit 144) (powHW1j (.atom 2) 4)) (.mul (.atom 3) (.atom 4))) (.mul (.mul (.atom 1) (powHW1j (.atom 14) 2)) (.mul x0Form2j (.mul x1Form2j (powHW1j (.atom 9) 2))))))))
    (.add (.add (negHW1j (.mul (.mul (.mul (.lit 432) (powHW1j (.atom 2) 4)) (.mul (.atom 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) x0Form2j) (.mul x1Form2j (powHW1j (.atom 9) 2)))))
    (.add (.mul (.mul (.lit 384) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 4) 2))) (.mul (.atom 14) (.mul (powHW1j x0Form2j 4) (powHW1j (.atom 9) 2))))
    (negHW1j (.mul (.mul (.lit 768) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 4) 2))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul x1Form2j (powHW1j (.atom 9) 2)))))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 4) 2))) (.mul (.mul (.atom 14) x0Form2j) (.mul x2Form2j (powHW1j (.atom 9) 2))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 4) 2))) (.mul (.atom 14) (.mul (powHW1j x1Form2j 2) (powHW1j (.atom 9) 2))))
    (negHW1j (.mul (.mul (.lit 240) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 1) 2))) (.mul (.atom 14) (.mul (powHW1j x0Form2j 4) (powHW1j (.atom 9) 2)))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 320) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul x1Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 928) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) x0Form2j) (.mul x2Form2j (powHW1j (.atom 9) 2)))))
    (negHW1j (.mul (.mul (.lit 784) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 1) 2))) (.mul (.atom 14) (.mul (powHW1j x1Form2j 2) (powHW1j (.atom 9) 2)))))))
    (.add (negHW1j (.mul (.mul (.lit 240) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 6)) (.mul (powHW1j x0Form2j 3) (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 816) (powHW1j (.atom 2) 4)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 6) x0Form2j) (.mul x1Form2j (powHW1j (.atom 9) 2)))))
    (.mul (.mul (.lit 1200) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (powHW1j (.atom 14) 2) (.mul (powHW1j x0Form2j 3) (powHW1j (.atom 9) 2)))))))
    (.add (.add (.mul (.mul (.lit 1600) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) x0Form2j) (.mul x1Form2j (powHW1j (.atom 9) 2))))
    (.add (.mul (.mul (.lit 272) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (powHW1j (.atom 14) 2) (.mul x2Form2j (powHW1j (.atom 9) 2))))
    (negHW1j (.mul (.mul (.lit 1248) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.atom 14) (.mul (powHW1j x0Form2j 5) (.atom 9)))))))
    (.add (.mul (.mul (.lit 800) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 3)) (.mul x1Form2j (.atom 9))))
    (.add (negHW1j (.mul (.mul (.lit 1792) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul x2Form2j (.atom 9)))))
    (negHW1j (.mul (.mul (.lit 1088) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.mul (.atom 14) x0Form2j) (.mul (powHW1j x1Form2j 2) (.atom 9))))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 608) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.mul (.atom 14) x0Form2j) (.mul x3Form2j (.atom 9))))
    (.mul (.mul (.lit 1536) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul (.mul (.atom 14) x1Form2j) (.mul x2Form2j (.atom 9)))))
    (.add (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 3))) (.mul (.atom 6) (.mul x1Form2j (powHW1j (.atom 9) 2)))))
    (.add (.mul (.mul (.lit 144) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 3) (.mul (powHW1j x0Form2j 2) (powHW1j (.atom 9) 2))))
    (.mul (.mul (.lit 288) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 3) (.mul x1Form2j (powHW1j (.atom 9) 2)))))))
    (.add (.add (.mul (.mul (.lit 960) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 6) (powHW1j x0Form2j 2)) (.mul x1Form2j (.atom 9))))
    (.add (negHW1j (.mul (.mul (.lit 480) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 6) x0Form2j) (.mul x2Form2j (.atom 9)))))
    (negHW1j (.mul (.mul (.lit 480) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 2))) (.mul (.atom 6) (.mul (powHW1j x1Form2j 2) (.atom 9)))))))
    (.add (.mul (.mul (.lit 192) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 2) (.mul (powHW1j x0Form2j 4) (.atom 9))))
    (.add (negHW1j (.mul (.mul (.lit 560) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 2))) (.mul (powHW1j x0Form2j 2) (.mul x1Form2j (.atom 9)))))
    (.mul (.mul (.lit 1232) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 2))) (.mul x0Form2j (.mul x2Form2j (.atom 9))))))))
    (.add (.add (.add (.mul (.mul (.lit 912) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 2) (.mul (powHW1j x1Form2j 2) (.atom 9))))
    (.add (negHW1j (.mul (.mul (.lit 1536) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (powHW1j x0Form2j 6))))
    (.mul (.mul (.lit 5376) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.mul (powHW1j x0Form2j 4) x1Form2j)))))
    (.add (negHW1j (.mul (.mul (.lit 2368) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.mul (powHW1j x0Form2j 3) x2Form2j))))
    (.add (negHW1j (.mul (.mul (.lit 1088) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.mul (powHW1j x0Form2j 2) (powHW1j x1Form2j 2)))))
    (.mul (.mul (.lit 896) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.mul (powHW1j x0Form2j 2) x3Form2j))))))
    (.add (.add (.mul (.mul (.lit 384) (.mul (powHW1j (.atom 2) 4) (.atom 14))) (.mul x0Form2j (.mul x1Form2j x2Form2j)))
    (.add (negHW1j (.mul (.mul (.lit 960) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (powHW1j x1Form2j 3))))
    (.mul (.mul (.lit 192) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.mul x1Form2j x3Form2j)))))
    (.add (.mul (.mul (.lit 192) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (powHW1j x2Form2j 2)))
    (.add (.mul (.mul (.lit 22032) (powHW1j (.atom 2) 4)) (.mul (powHW1j x0Form2j 4) (.mul v0Form2j (powHW1j (.atom 9) 2))))
    (negHW1j (.mul (.mul (.lit 6560) (powHW1j (.atom 2) 4)) (.mul (powHW1j x0Form2j 3) (.mul v1Form2j (powHW1j (.atom 9) 2)))))))))))
    (.add (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 26192) (.mul (powHW1j (.atom 2) 4) (powHW1j x0Form2j 2))) (.mul x1Form2j (.mul v0Form2j (powHW1j (.atom 9) 2)))))
    (.mul (.mul (.lit 240) (powHW1j (.atom 2) 4)) (.mul (powHW1j x0Form2j 2) (.mul v2Form2j (powHW1j (.atom 9) 2)))))
    (.add (.mul (.mul (.lit 304) (.mul (powHW1j (.atom 2) 4) x0Form2j)) (.mul x1Form2j (.mul v1Form2j (powHW1j (.atom 9) 2))))
    (.add (.mul (.mul (.lit 3296) (.mul (powHW1j (.atom 2) 4) x0Form2j)) (.mul x2Form2j (.mul v0Form2j (powHW1j (.atom 9) 2))))
    (.mul (.mul (.lit 16) (powHW1j (.atom 2) 4)) (.mul x0Form2j (.mul v3Form2j (powHW1j (.atom 9) 2)))))))
    (.add (.add (.mul (.mul (.lit 3072) (powHW1j (.atom 2) 4)) (.mul (powHW1j x1Form2j 2) (.mul v0Form2j (powHW1j (.atom 9) 2))))
    (.add (.mul (.mul (.lit 672) (powHW1j (.atom 2) 4)) (.mul x1Form2j (.mul v2Form2j (powHW1j (.atom 9) 2))))
    (.mul (.mul (.lit 240) (powHW1j (.atom 2) 4)) (.mul x2Form2j (.mul v1Form2j (powHW1j (.atom 9) 2))))))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 4)) (.mul x3Form2j (.mul v0Form2j (powHW1j (.atom 9) 2))))
    (.add (.mul (.mul (.mul (.lit 144) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul (powHW1j x0Form2j 3) (powHW1j (.atom 9) 2))))
    (.mul (.mul (.mul (.lit 432) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul x0Form2j (.mul x1Form2j (powHW1j (.atom 9) 2)))))))))
    (.add (.add (.add (.mul (.mul (.lit 72) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (powHW1j (.atom 14) 3) (.atom 8)) (.mul x1Form2j (powHW1j (.atom 9) 2))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 576) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 8) (powHW1j x0Form2j 2)) (.mul x1Form2j (.atom 9)))))
    (.mul (.mul (.mul (.lit 288) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 8) x0Form2j) (.mul x2Form2j (.atom 9))))))
    (.add (.mul (.mul (.lit 288) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul (powHW1j x1Form2j 2) (.atom 9))))
    (.add (negHW1j (.mul (.mul (.lit 52) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2)))))
    (.mul (.mul (.mul (.lit 352) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (.atom 14))) (.mul (.mul x0Form2j v0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 300) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) x1Form2j) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 224) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) v0Form2j) (.mul v2Form2j (powHW1j (.atom 9) 2)))))
    (negHW1j (.mul (.mul (.lit 188) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j v1Form2j 2) (powHW1j (.atom 9) 2)))))))
    (.add (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 3) (powHW1j (.atom 14) 2)) (.mul (powHW1j x0Form2j 3) (powHW1j (.atom 9) 2))))
    (.add (.mul (.mul (.mul (.lit 96) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (powHW1j (.atom 1) 3))) (.mul (.mul (powHW1j (.atom 14) 2) x0Form2j) (.mul x1Form2j (powHW1j (.atom 9) 2))))
    (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 3)) (.mul x1Form2j (powHW1j (.atom 9) 2)))))))))
    (.add (.add (.add (.add (negHW1j (.mul (.mul (.mul (.lit 384) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) (powHW1j x0Form2j 2)) (.mul x1Form2j (.atom 9)))))
    (.mul (.mul (.mul (.lit 192) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) x0Form2j) (.mul x2Form2j (.atom 9)))))
    (.add (.mul (.mul (.lit 192) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2)) (.mul (powHW1j x1Form2j 2) (.atom 9))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 1104) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 3)) (.mul v0Form2j (powHW1j (.atom 9) 2)))))
    (negHW1j (.mul (.mul (.mul (.lit 72) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul v1Form2j (powHW1j (.atom 9) 2))))))))
    (.add (.add (.mul (.mul (.mul (.lit 864) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) x0Form2j) (.mul x1Form2j (.mul v0Form2j (powHW1j (.atom 9) 2)))))
    (.add (.mul (.mul (.mul (.lit 72) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) x0Form2j) (.mul v2Form2j (powHW1j (.atom 9) 2))))
    (negHW1j (.mul (.mul (.mul (.lit 72) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) x2Form2j) (.mul v0Form2j (powHW1j (.atom 9) 2)))))))
    (.add (.mul (.mul (.lit 168) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (powHW1j (.atom 14) 2) x0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2))))
    (.add (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (powHW1j (.atom 14) 2) x1Form2j) (.mul v0Form2j (powHW1j (.atom 9) 2)))))
    (negHW1j (.mul (.mul (.lit 84) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (powHW1j (.atom 14) 2) (.mul v2Form2j (powHW1j (.atom 9) 2)))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 768) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 4)) (.mul v0Form2j (.atom 9)))))
    (.add (.mul (.mul (.lit 192) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 3)) (.mul v1Form2j (.atom 9))))
    (.mul (.mul (.mul (.lit 2688) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 14))) (.mul (.mul (powHW1j x0Form2j 2) x1Form2j) (.mul v0Form2j (.atom 9))))))
    (.add (.mul (.mul (.lit 192) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul v2Form2j (.atom 9))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 288) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 14))) (.mul (.mul x0Form2j x1Form2j) (.mul v1Form2j (.atom 9)))))
    (negHW1j (.mul (.mul (.mul (.lit 960) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 14))) (.mul (.mul x0Form2j x2Form2j) (.mul v0Form2j (.atom 9))))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) x0Form2j) (.mul v3Form2j (.atom 9)))))
    (.add (negHW1j (.mul (.mul (.lit 768) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) (powHW1j x1Form2j 2)) (.mul v0Form2j (.atom 9)))))
    (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) x1Form2j) (.mul v2Form2j (.atom 9)))))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) x2Form2j) (.mul v1Form2j (.atom 9))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 14) x3Form2j) (.mul v0Form2j (.atom 9))))
    (.mul (.mul (.lit 264) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 7)) (.mul (powHW1j x0Form2j 3) (powHW1j (.atom 9) 2)))))))))))
    (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit 264) (powHW1j (.atom 2) 3)) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) x0Form2j) (.mul x1Form2j (powHW1j (.atom 9) 2))))
    (.mul (.mul (.lit 132) (.mul (powHW1j (.atom 2) 3) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 3) (.atom 7)) (.mul x1Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 1056) (powHW1j (.atom 2) 3)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) (powHW1j x0Form2j 2)) (.mul x1Form2j (.atom 9)))))
    (.add (.mul (.mul (.mul (.lit 528) (powHW1j (.atom 2) 3)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) x0Form2j) (.mul x2Form2j (.atom 9))))
    (.mul (.mul (.lit 528) (.mul (powHW1j (.atom 2) 3) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 7)) (.mul (powHW1j x1Form2j 2) (.atom 9)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 5) x0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2)))))
    (.add (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 14) 2))) (.mul (.atom 5) (.mul v2Form2j (powHW1j (.atom 9) 2))))
    (.mul (.mul (.mul (.lit 288) (powHW1j (.atom 2) 3)) (.mul (.atom 14) (.atom 7))) (.mul (.mul x0Form2j x1Form2j) (.mul v0Form2j (powHW1j (.atom 9) 2))))))
    (.add (.mul (.mul (.mul (.lit 36) (powHW1j (.atom 2) 2)) (.mul (.atom 3) (.atom 4))) (.mul (.mul (.atom 1) (powHW1j (.atom 14) 2)) (.mul v0Form2j (.mul v1Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 108) (powHW1j (.atom 2) 2)) (.mul (.atom 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) v0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2)))))
    (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 4) 2))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.mul (.lit 168) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 4) 2) (.atom 14))) (.mul (.mul x0Form2j v0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 4) 2))) (.mul (.mul (.atom 14) x1Form2j) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2)))))
    (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 4) 2))) (.mul (.mul (.atom 14) v0Form2j) (.mul v2Form2j (powHW1j (.atom 9) 2))))))
    (.add (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 4) 2))) (.mul (.atom 14) (.mul (powHW1j v1Form2j 2) (powHW1j (.atom 9) 2))))
    (.add (.mul (.mul (.lit 168) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2))))
    (.mul (.mul (.mul (.lit 288) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 1) 2) (.atom 14))) (.mul (.mul x0Form2j v0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 368) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) x1Form2j) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 232) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) v0Form2j) (.mul v2Form2j (powHW1j (.atom 9) 2)))))
    (negHW1j (.mul (.mul (.lit 196) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.atom 14) (.mul (powHW1j v1Form2j 2) (powHW1j (.atom 9) 2)))))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 60) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 6) x0Form2j) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 204) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 6) v0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2)))))
    (negHW1j (.mul (.mul (.lit 216) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) x0Form2j) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2))))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 180) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) v0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2))))
    (negHW1j (.mul (.mul (.lit 72) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 3)) (.mul (powHW1j v0Form2j 2) (.atom 9))))))
    (.add (.mul (.mul (.mul (.lit 496) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.atom 14))) (.mul (.mul (powHW1j x0Form2j 2) v0Form2j) (.mul v1Form2j (.atom 9))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 1232) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.atom 14))) (.mul (.mul x0Form2j x1Form2j) (.mul (powHW1j v0Form2j 2) (.atom 9)))))
    (negHW1j (.mul (.mul (.mul (.lit 784) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.atom 14))) (.mul (.mul x0Form2j v0Form2j) (.mul v2Form2j (.atom 9))))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 520) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x0Form2j) (.mul (powHW1j v1Form2j 2) (.atom 9)))))
    (.add (.mul (.mul (.mul (.lit 248) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.atom 14))) (.mul (.mul x1Form2j v0Form2j) (.mul v1Form2j (.atom 9))))
    (.mul (.mul (.lit 336) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x2Form2j) (.mul (powHW1j v0Form2j 2) (.atom 9))))))
    (.add (.mul (.mul (.lit 152) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) v0Form2j) (.mul v3Form2j (.atom 9))))
    (.add (.mul (.mul (.lit 384) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) v1Form2j) (.mul v2Form2j (.atom 9))))
    (.mul (.mul (.mul (.lit 240) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.atom 6))) (.mul (.mul x0Form2j v0Form2j) (.mul v1Form2j (.atom 9))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 6) v0Form2j) (.mul v2Form2j (.atom 9)))))
    (.add (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.atom 6) (.mul (powHW1j v1Form2j 2) (.atom 9)))))
    (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (powHW1j x0Form2j 2) (.mul (powHW1j v0Form2j 2) (.atom 9))))))
    (.add (negHW1j (.mul (.mul (.lit 456) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.mul x0Form2j v0Form2j) (.mul v1Form2j (.atom 9)))))
    (.add (negHW1j (.mul (.mul (.lit 144) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul x1Form2j (.mul (powHW1j v0Form2j 2) (.atom 9)))))
    (.mul (.mul (.lit 300) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul v0Form2j (.mul v2Form2j (.atom 9)))))))
    (.add (.add (.mul (.mul (.lit 288) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul (powHW1j v1Form2j 2) (.atom 9))))
    (.add (.mul (.mul (.lit 480) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (powHW1j x0Form2j 3) (.mul v0Form2j v1Form2j)))
    (.mul (.mul (.lit 192) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (powHW1j x0Form2j 2) (.mul x1Form2j (powHW1j v0Form2j 2))))))
    (.add (negHW1j (.mul (.mul (.lit 976) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (powHW1j x0Form2j 2) (.mul v0Form2j v2Form2j))))
    (.add (negHW1j (.mul (.mul (.lit 688) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x0Form2j 2) (powHW1j v1Form2j 2)))))
    (.mul (.mul (.lit 1376) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.mul x0Form2j x1Form2j) (.mul v0Form2j v1Form2j)))))))))
    (.add (.add (.add (.add (.add (.mul (.mul (.lit 384) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x0Form2j (.mul x2Form2j (powHW1j v0Form2j 2))))
    (.mul (.mul (.lit 416) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x0Form2j (.mul v0Form2j v3Form2j))))
    (.add (.mul (.mul (.lit 720) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x0Form2j (.mul v1Form2j v2Form2j)))
    (.add (negHW1j (.mul (.mul (.lit 192) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x1Form2j 2) (powHW1j v0Form2j 2)))))
    (negHW1j (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x1Form2j (.mul v0Form2j v2Form2j)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 240) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x1Form2j (powHW1j v1Form2j 2)))))
    (.add (negHW1j (.mul (.mul (.lit 528) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x2Form2j (.mul v0Form2j v1Form2j))))
    (negHW1j (.mul (.mul (.lit 192) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x3Form2j (powHW1j v0Form2j 2)))))))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul v1Form2j v3Form2j)))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (powHW1j v2Form2j 2)))
    (.mul (.mul (.lit 2308) (powHW1j (.atom 2) 2)) (.mul (powHW1j x0Form2j 2) (.mul (powHW1j v0Form2j 3) (powHW1j (.atom 9) 2))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 4028) (.mul (powHW1j (.atom 2) 2) x0Form2j)) (.mul (powHW1j v0Form2j 2) (.mul v1Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 384) (powHW1j (.atom 2) 2)) (.mul x1Form2j (.mul (powHW1j v0Form2j 3) (powHW1j (.atom 9) 2)))))
    (.mul (.mul (.lit 624) (powHW1j (.atom 2) 2)) (.mul (powHW1j v0Form2j 2) (.mul v2Form2j (powHW1j (.atom 9) 2))))))
    (.add (.mul (.mul (.lit 780) (powHW1j (.atom 2) 2)) (.mul v0Form2j (.mul (powHW1j v1Form2j 2) (powHW1j (.atom 9) 2))))
    (.add (.mul (.mul (.mul (.lit 36) (.atom 2)) (.mul (.atom 3) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul x0Form2j (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2)))))
    (.mul (.mul (.mul (.lit 108) (.atom 2)) (.mul (.atom 3) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul v0Form2j (.mul v1Form2j (powHW1j (.atom 9) 2))))))))
    (.add (.add (negHW1j (.mul (.mul (.mul (.lit 144) (.atom 2)) (.mul (.atom 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 8) x0Form2j) (.mul v0Form2j (.mul v1Form2j (.atom 9))))))
    (.add (.mul (.mul (.mul (.lit 72) (.atom 2)) (.mul (.atom 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 8) v0Form2j) (.mul v2Form2j (.atom 9))))
    (.mul (.mul (.lit 72) (.mul (.atom 2) (.atom 3))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul (powHW1j v1Form2j 2) (.atom 9))))))
    (.add (.mul (.mul (.lit 18) (.mul (.atom 2) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j v0Form2j 4) (powHW1j (.atom 9) 2))))
    (.add (.mul (.mul (.mul (.lit 24) (.atom 2)) (.mul (.atom 4) (powHW1j (.atom 1) 3))) (.mul (.mul (powHW1j (.atom 14) 2) x0Form2j) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2))))
    (.mul (.mul (.mul (.lit 24) (.atom 2)) (.mul (.atom 4) (powHW1j (.atom 1) 3))) (.mul (.mul (powHW1j (.atom 14) 2) v0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2)))))))))
    (.add (.add (.add (.add (negHW1j (.mul (.mul (.mul (.lit 96) (.atom 2)) (.mul (.atom 4) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) x0Form2j) (.mul v0Form2j (.mul v1Form2j (.atom 9))))))
    (.add (.mul (.mul (.mul (.lit 48) (.atom 2)) (.mul (.atom 4) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) v0Form2j) (.mul v2Form2j (.atom 9))))
    (.mul (.mul (.lit 48) (.mul (.atom 2) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2)) (.mul (powHW1j v1Form2j 2) (.atom 9))))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 276) (.atom 2)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) x0Form2j) (.mul (powHW1j v0Form2j 3) (powHW1j (.atom 9) 2)))))
    (.add (.mul (.mul (.mul (.lit 198) (.atom 2)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j v0Form2j 2)) (.mul v1Form2j (powHW1j (.atom 9) 2))))
    (negHW1j (.mul (.mul (.lit 192) (.mul (.atom 2) (.atom 4))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul (powHW1j v0Form2j 3) (.atom 9))))))))
    (.add (.add (.mul (.mul (.mul (.lit 672) (.atom 2)) (.mul (.atom 4) (.atom 14))) (.mul (.mul x0Form2j (powHW1j v0Form2j 2)) (.mul v1Form2j (.atom 9))))
    (.add (.mul (.mul (.lit 48) (.mul (.atom 2) (.atom 4))) (.mul (.mul (.atom 14) x1Form2j) (.mul (powHW1j v0Form2j 3) (.atom 9))))
    (negHW1j (.mul (.mul (.lit 192) (.mul (.atom 2) (.atom 4))) (.mul (.mul (.atom 14) (powHW1j v0Form2j 2)) (.mul v2Form2j (.atom 9)))))))
    (.add (negHW1j (.mul (.mul (.lit 264) (.mul (.atom 2) (.atom 4))) (.mul (.mul (.atom 14) v0Form2j) (.mul (powHW1j v1Form2j 2) (.atom 9)))))
    (.add (.mul (.mul (.mul (.lit 66) (.atom 2)) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) x0Form2j) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2))))
    (.mul (.mul (.mul (.lit 66) (.atom 2)) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) v0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.mul (.lit 264) (.atom 2)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) x0Form2j) (.mul v0Form2j (.mul v1Form2j (.atom 9))))))
    (.add (.mul (.mul (.mul (.lit 132) (.atom 2)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) v0Form2j) (.mul v2Form2j (.atom 9))))
    (.mul (.mul (.lit 132) (.mul (.atom 2) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 7)) (.mul (powHW1j v1Form2j 2) (.atom 9))))))
    (.add (.mul (.mul (.lit 72) (.mul (.atom 2) (.atom 14))) (.mul (.mul (.atom 7) (powHW1j v0Form2j 2)) (.mul v1Form2j (powHW1j (.atom 9) 2))))
    (.add (.mul (.mul (.lit 57) (powHW1j (.atom 1) 2)) (.mul (.atom 14) (.mul (powHW1j v0Form2j 4) (powHW1j (.atom 9) 2))))
    (.mul (.mul (.lit 60) (.mul (.atom 1) (.atom 14))) (.mul x0Form2j (.mul (powHW1j v0Form2j 4) (.atom 9)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 234) (.mul (.atom 1) (.atom 14))) (.mul (powHW1j v0Form2j 3) (.mul v1Form2j (.atom 9)))))
    (.add (.mul (.mul (.lit 96) (.atom 14)) (.mul (powHW1j x0Form2j 2) (powHW1j v0Form2j 4)))
    (negHW1j (.mul (.mul (.lit 144) (.atom 14)) (.mul x0Form2j (.mul (powHW1j v0Form2j 3) v1Form2j))))))
    (.add (negHW1j (.mul (.mul (.lit 24) (.atom 14)) (.mul x1Form2j (powHW1j v0Form2j 4))))
    (.add (.mul (.mul (.lit 192) (.atom 14)) (.mul (powHW1j v0Form2j 2) (powHW1j v1Form2j 2)))
    (negHW1j (.mul (.lit 120) (.mul (powHW1j v0Form2j 5) (powHW1j (.atom 9) 2))))))))))))

noncomputable def firstG2j {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 : F) : F :=
    (((((-((240*(a^4))*((t^2)*(p^2))))+
    ((1840*(a^4))*((t^2)*p)))+
    (((32*(a^4))*((t^2)*f))+
    (-((544*((a^2)*t))*((p^2)*(s*z))))))+
    (((-((480*((a^2)*t))*((p^2)*(s*z1))))+
    (-((624*((a^2)*t))*((p*f)*(s*z)))))+
    (((2976*((a^2)*t))*(p*(s*z)))+
    ((-((1536*((a^2)*t))*(p*(s*z1))))+
    ((624*((a^2)*t))*(p*(s*z2)))))))+
    (((((48*((a^2)*t))*(p*(s*z3)))+
    (-((208*((a^2)*t))*(f*(s*z)))))+
    (((192*((a^2)*t))*(f*(s*z1)))+
    (((96*((a^2)*t))*(f*(s*z2)))+
    ((32*((a^2)*t))*(j*(s*z))))))+
    ((((48*((a^2)*t))*(j*(s*z1)))+
    (-((1536*(a^2))*(t*(s*z)))))+
    (((1056*(a^2))*(t*(s*z1)))+
    ((-((976*(a^2))*(t*(s*z2))))+
    ((416*(a^2))*(t*(s*z3))))))))

noncomputable def firstFormG2j : Form65 :=
    (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 240) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 2) (powHW1j (.atom 10) 2))))
    (.mul (.mul (.lit 1840) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 2) (.atom 10))))
    (.add (.mul (.mul (.lit 32) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 2) (.atom 11)))
    (negHW1j (.mul (.mul (.lit 544) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (powHW1j (.atom 10) 2) (.mul signForm2j (.atom 15)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 480) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (powHW1j (.atom 10) 2) (.mul signForm2j (.atom 16)))))
    (negHW1j (.mul (.mul (.lit 624) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.mul (.atom 10) (.atom 11)) (.mul signForm2j (.atom 15))))))
    (.add (.mul (.mul (.lit 2976) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 10) (.mul signForm2j (.atom 15))))
    (.add (negHW1j (.mul (.mul (.lit 1536) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 10) (.mul signForm2j (.atom 16)))))
    (.mul (.mul (.lit 624) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 10) (.mul signForm2j (.atom 17))))))))
    (.add (.add (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 10) (.mul signForm2j (.atom 18))))
    (negHW1j (.mul (.mul (.lit 208) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 11) (.mul signForm2j (.atom 15))))))
    (.add (.mul (.mul (.lit 192) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 11) (.mul signForm2j (.atom 16))))
    (.add (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 11) (.mul signForm2j (.atom 17))))
    (.mul (.mul (.lit 32) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 12) (.mul signForm2j (.atom 15)))))))
    (.add (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 12) (.mul signForm2j (.atom 16))))
    (negHW1j (.mul (.mul (.lit 1536) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul signForm2j (.atom 15))))))
    (.add (.mul (.mul (.lit 1056) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul signForm2j (.atom 16))))
    (.add (negHW1j (.mul (.mul (.lit 976) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul signForm2j (.atom 17)))))
    (.mul (.mul (.lit 416) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul signForm2j (.atom 18)))))))))

noncomputable def forceG2j {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 : F) : F :=
    (((((((-((2800*(a^4))*(w*((t^2)*p))))+
    ((240*(a^4))*(w*((t^2)*f))))+
    (((2064*(a^4))*(w*(t^2)))+
    ((-((120*(a^4))*((t^3)*(r6*p))))+
    ((288*(a^4))*((t^3)*p)))))+
    (((144*((a^4)*(t^3)))+
    ((256*(a^4))*((p^2)*s)))+
    (((912*(a^4))*(p*(f*s)))+
    ((-((15104*(a^4))*(p*s)))+
    ((1040*(a^4))*(f*s))))))+
    (((((64*(a^4))*(j*s))+
    (10880*((a^4)*s)))+
    (((72*((a^3)*b))*((t^3)*(r8*p)))+
    (((48*((a^3)*lam))*((w^2)*((t^3)*p)))+
    ((48*((a^3)*lam))*((t^2)*(p*s))))))+
    (((-((84*((a^3)*lam))*((t^2)*(f*s))))+
    ((288*((a^3)*lam))*(t*((p^2)*z))))+
    ((-((3264*((a^3)*lam))*(t*(p*z))))+
    (((1824*((a^3)*lam))*(t*(p*z1)))+
    (-((48*((a^3)*lam))*(t*(p*z2)))))))))+
    ((((((576*((a^3)*lam))*(t*(f*z)))+
    ((48*((a^3)*lam))*(t*(f*z1))))+
    (((48*((a^3)*lam))*(t*(j*z)))+
    (((1536*(a^3))*(lam*(t*z)))+
    (-((2496*(a^3))*(lam*(t*z1)))))))+
    ((((960*(a^3))*(lam*(t*z2)))+
    (-((48*(a^3))*(lam*(t*z3)))))+
    (((132*((a^3)*w))*((t^3)*(r7*p)))+
    ((-((48*((a^3)*(t^2)))*(r5*(p*s))))+
    ((24*((a^3)*(t^2)))*(r5*(f*s)))))))+
    (((((792*((a^2)*w))*((t*(p^2))*(s*z)))+
    (-((8088*((a^2)*w))*((t*p)*(s*z)))))+
    (((2280*((a^2)*w))*((t*p)*(s*z1)))+
    ((-((240*((a^2)*w))*((t*p)*(s*z2))))+
    ((304*((a^2)*w))*((t*f)*(s*z))))))+
    ((((192*((a^2)*w))*((t*f)*(s*z1)))+
    (((120*((a^2)*w))*((t*j)*(s*z)))+
    ((6576*((a^2)*w))*(t*(s*z)))))+
    ((-((2792*((a^2)*w))*(t*(s*z1))))+
    (((2144*((a^2)*w))*(t*(s*z2)))+
    (-((680*((a^2)*w))*(t*(s*z3))))))))))+
    (((((((240*((a^2)*(t^2)))*((r6*p)*(s*z)))+
    (-((240*((a^2)*(t^2)))*((r6*p)*(s*z1)))))+
    ((-((120*((a^2)*(t^2)))*((r6*f)*(s*z))))+
    (((240*((a^2)*(t^2)))*(r6*(s*z1)))+
    (-((120*((a^2)*(t^2)))*(r6*(s*z2)))))))+
    (((-((744*((a^2)*(t^2)))*(p*(s*z))))+
    ((576*((a^2)*(t^2)))*(p*(s*z1))))+
    (((300*((a^2)*(t^2)))*(f*(s*z)))+
    (((96*(a^2))*((t^2)*(s*z)))+
    (-((456*(a^2))*((t^2)*(s*z1))))))))+
    (((((300*(a^2))*((t^2)*(s*z2)))+
    (-((960*(a^2))*(t*((p^2)*(z^2))))))+
    (((2496*(a^2))*(t*(p*(z^2))))+
    ((-((1696*((a^2)*t))*(p*(z*z1))))+
    (-((96*((a^2)*t))*(p*(z*z2)))))))+
    (((-((240*(a^2))*(t*(p*(z1^2)))))+
    (((384*(a^2))*(t*(f*(z^2))))+
    (-((528*((a^2)*t))*(f*(z*z1))))))+
    ((-((192*(a^2))*(t*(j*(z^2)))))+
    ((-((2304*(a^2))*(t*(z^2))))+
    ((2208*(a^2))*(t*(z*z1))))))))+
    (((((-((976*(a^2))*(t*(z*z2))))+
    ((416*(a^2))*(t*(z*z3))))+
    ((-((1456*(a^2))*(t*(z1^2))))+
    (((720*(a^2))*(t*(z1*z2)))+
    ((48*(a^2))*(t*(z1*z3))))))+
    ((((48*(a^2))*(t*(z2^2)))+
    (-(((144*a)*(b*(t^2)))*((r8*p)*(s*z)))))+
    ((((144*a)*(b*(t^2)))*((r8*p)*(s*z1)))+
    ((((72*a)*(b*(t^2)))*((r8*f)*(s*z)))+
    (-((144*(a*b))*(((t^2)*r8)*(s*z1))))))))+
    (((((72*(a*b))*(((t^2)*r8)*(s*z2)))+
    (-(((96*a)*(lam*(w^2)))*(((t^2)*p)*(s*z)))))+
    ((((96*a)*(lam*(w^2)))*(((t^2)*p)*(s*z1)))+
    ((((48*a)*(lam*(w^2)))*(((t^2)*f)*(s*z)))+
    (-((96*(a*lam))*(((w^2)*(t^2))*(s*z1)))))))+
    ((((48*(a*lam))*(((w^2)*(t^2))*(s*z2)))+
    ((-(((264*a)*(w*(t^2)))*((r7*p)*(s*z))))+
    (((264*a)*(w*(t^2)))*((r7*p)*(s*z1)))))+
    ((((132*a)*(w*(t^2)))*((r7*f)*(s*z)))+
    ((-((264*(a*w))*(((t^2)*r7)*(s*z1))))+
    ((132*(a*w))*(((t^2)*r7)*(s*z2))))))))))

noncomputable def forceFormG2j : Form65 :=
    (.add (.add (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 2800) (powHW1j (.atom 2) 4)) (.mul (.atom 1) (.mul (powHW1j (.atom 14) 2) (.atom 10)))))
    (.mul (.mul (.lit 240) (powHW1j (.atom 2) 4)) (.mul (.atom 1) (.mul (powHW1j (.atom 14) 2) (.atom 11)))))
    (.add (.mul (.mul (.lit 2064) (powHW1j (.atom 2) 4)) (.mul (.atom 1) (powHW1j (.atom 14) 2)))
    (.add (negHW1j (.mul (.mul (.lit 120) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 3) (.mul (.atom 6) (.atom 10)))))
    (.mul (.mul (.lit 288) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 14) 3) (.atom 10))))))
    (.add (.add (.mul (.lit 144) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 3)))
    (.mul (.mul (.lit 256) (powHW1j (.atom 2) 4)) (.mul (powHW1j (.atom 10) 2) signForm2j)))
    (.add (.mul (.mul (.lit 912) (powHW1j (.atom 2) 4)) (.mul (.atom 10) (.mul (.atom 11) signForm2j)))
    (.add (negHW1j (.mul (.mul (.lit 15104) (powHW1j (.atom 2) 4)) (.mul (.atom 10) signForm2j)))
    (.mul (.mul (.lit 1040) (powHW1j (.atom 2) 4)) (.mul (.atom 11) signForm2j))))))
    (.add (.add (.add (.mul (.mul (.lit 64) (powHW1j (.atom 2) 4)) (.mul (.atom 12) signForm2j))
    (.mul (.lit 10880) (.mul (powHW1j (.atom 2) 4) signForm2j)))
    (.add (.mul (.mul (.lit 72) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (powHW1j (.atom 14) 3) (.mul (.atom 8) (.atom 10))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (powHW1j (.atom 1) 2) (.mul (powHW1j (.atom 14) 3) (.atom 10))))
    (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 10) signForm2j))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 84) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 11) signForm2j))))
    (.mul (.mul (.lit 288) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.atom 14) (.mul (powHW1j (.atom 10) 2) (.atom 15)))))
    (.add (negHW1j (.mul (.mul (.lit 3264) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.atom 14) (.mul (.atom 10) (.atom 15)))))
    (.add (.mul (.mul (.lit 1824) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.atom 14) (.mul (.atom 10) (.atom 16))))
    (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.atom 14) (.mul (.atom 10) (.atom 17))))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 576) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.atom 14) (.mul (.atom 11) (.atom 15))))
    (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.atom 14) (.mul (.atom 11) (.atom 16)))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.atom 14) (.mul (.atom 12) (.atom 15))))
    (.add (.mul (.mul (.lit 1536) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.mul (.atom 14) (.atom 15))))
    (negHW1j (.mul (.mul (.lit 2496) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.mul (.atom 14) (.atom 16))))))))
    (.add (.add (.mul (.mul (.lit 960) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.mul (.atom 14) (.atom 17))))
    (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.mul (.atom 14) (.atom 18))))))
    (.add (.mul (.mul (.lit 132) (.mul (powHW1j (.atom 2) 3) (.atom 1))) (.mul (powHW1j (.atom 14) 3) (.mul (.atom 7) (.atom 10))))
    (.add (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 14) 2))) (.mul (.atom 5) (.mul (.atom 10) signForm2j))))
    (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 14) 2))) (.mul (.atom 5) (.mul (.atom 11) signForm2j)))))))
    (.add (.add (.add (.mul (.mul (.lit 792) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j (.atom 10) 2)) (.mul signForm2j (.atom 15))))
    (negHW1j (.mul (.mul (.lit 8088) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) (.atom 10)) (.mul signForm2j (.atom 15))))))
    (.add (.mul (.mul (.lit 2280) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) (.atom 10)) (.mul signForm2j (.atom 16))))
    (.add (negHW1j (.mul (.mul (.lit 240) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) (.atom 10)) (.mul signForm2j (.atom 17)))))
    (.mul (.mul (.lit 304) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) (.atom 11)) (.mul signForm2j (.atom 15)))))))
    (.add (.add (.mul (.mul (.lit 192) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) (.atom 11)) (.mul signForm2j (.atom 16))))
    (.add (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) (.atom 12)) (.mul signForm2j (.atom 15))))
    (.mul (.mul (.lit 6576) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.atom 14) (.mul signForm2j (.atom 15))))))
    (.add (negHW1j (.mul (.mul (.lit 2792) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.atom 14) (.mul signForm2j (.atom 16)))))
    (.add (.mul (.mul (.lit 2144) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.atom 14) (.mul signForm2j (.atom 17))))
    (negHW1j (.mul (.mul (.lit 680) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.atom 14) (.mul signForm2j (.atom 18)))))))))))
    (.add (.add (.add (.add (.add (.mul (.mul (.lit 240) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 6) (.atom 10)) (.mul signForm2j (.atom 15))))
    (negHW1j (.mul (.mul (.lit 240) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 6) (.atom 10)) (.mul signForm2j (.atom 16))))))
    (.add (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 6) (.atom 11)) (.mul signForm2j (.atom 15)))))
    (.add (.mul (.mul (.lit 240) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.atom 6) (.mul signForm2j (.atom 16))))
    (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.atom 6) (.mul signForm2j (.atom 17))))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 744) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.atom 10) (.mul signForm2j (.atom 15)))))
    (.mul (.mul (.lit 576) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.atom 10) (.mul signForm2j (.atom 16)))))
    (.add (.mul (.mul (.lit 300) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.atom 11) (.mul signForm2j (.atom 15))))
    (.add (.mul (.mul (.lit 96) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul signForm2j (.atom 15))))
    (negHW1j (.mul (.mul (.lit 456) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul signForm2j (.atom 16)))))))))
    (.add (.add (.add (.mul (.mul (.lit 300) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul signForm2j (.atom 17))))
    (negHW1j (.mul (.mul (.lit 960) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j (.atom 10) 2) (powHW1j (.atom 15) 2))))))
    (.add (.mul (.mul (.lit 2496) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 10) (powHW1j (.atom 15) 2))))
    (.add (negHW1j (.mul (.mul (.lit 1696) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 10) (.mul (.atom 15) (.atom 16)))))
    (negHW1j (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 10) (.mul (.atom 15) (.atom 17))))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 240) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 10) (powHW1j (.atom 16) 2)))))
    (.add (.mul (.mul (.lit 384) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 11) (powHW1j (.atom 15) 2))))
    (negHW1j (.mul (.mul (.lit 528) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 11) (.mul (.atom 15) (.atom 16)))))))
    (.add (negHW1j (.mul (.mul (.lit 192) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 12) (powHW1j (.atom 15) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 2304) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (powHW1j (.atom 15) 2))))
    (.mul (.mul (.lit 2208) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 15) (.atom 16)))))))))
    (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 976) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 15) (.atom 17)))))
    (.mul (.mul (.lit 416) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 15) (.atom 18)))))
    (.add (negHW1j (.mul (.mul (.lit 1456) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (powHW1j (.atom 16) 2))))
    (.add (.mul (.mul (.lit 720) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 16) (.atom 17))))
    (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 16) (.atom 18)))))))
    (.add (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (powHW1j (.atom 17) 2)))
    (negHW1j (.mul (.mul (.mul (.lit 144) (.atom 2)) (.mul (.atom 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 8) (.atom 10)) (.mul signForm2j (.atom 15))))))
    (.add (.mul (.mul (.mul (.lit 144) (.atom 2)) (.mul (.atom 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 8) (.atom 10)) (.mul signForm2j (.atom 16))))
    (.add (.mul (.mul (.mul (.lit 72) (.atom 2)) (.mul (.atom 3) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 8) (.atom 11)) (.mul signForm2j (.atom 15))))
    (negHW1j (.mul (.mul (.lit 144) (.mul (.atom 2) (.atom 3))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul signForm2j (.atom 16)))))))))
    (.add (.add (.add (.mul (.mul (.lit 72) (.mul (.atom 2) (.atom 3))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul signForm2j (.atom 17))))
    (negHW1j (.mul (.mul (.mul (.lit 96) (.atom 2)) (.mul (.atom 4) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 10)) (.mul signForm2j (.atom 15))))))
    (.add (.mul (.mul (.mul (.lit 96) (.atom 2)) (.mul (.atom 4) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 10)) (.mul signForm2j (.atom 16))))
    (.add (.mul (.mul (.mul (.lit 48) (.atom 2)) (.mul (.atom 4) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 11)) (.mul signForm2j (.atom 15))))
    (negHW1j (.mul (.mul (.lit 96) (.mul (.atom 2) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2)) (.mul signForm2j (.atom 16))))))))
    (.add (.add (.mul (.mul (.lit 48) (.mul (.atom 2) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2)) (.mul signForm2j (.atom 17))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 264) (.atom 2)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) (.atom 10)) (.mul signForm2j (.atom 15)))))
    (.mul (.mul (.mul (.lit 264) (.atom 2)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) (.atom 10)) (.mul signForm2j (.atom 16))))))
    (.add (.mul (.mul (.mul (.lit 132) (.atom 2)) (.mul (.atom 1) (powHW1j (.atom 14) 2))) (.mul (.mul (.atom 7) (.atom 11)) (.mul signForm2j (.atom 15))))
    (.add (negHW1j (.mul (.mul (.lit 264) (.mul (.atom 2) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 7)) (.mul signForm2j (.atom 16)))))
    (.mul (.mul (.lit 132) (.mul (.atom 2) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 7)) (.mul signForm2j (.atom 17)))))))))))

noncomputable def gapG2j : Form65 :=
  subHW1j scaledFormG2j (.mul (.atom 9) (.add firstFormG2j (.mul (.atom 9) forceFormG2j)))

end QSR.Integration.Ord.AxisField.Lower
