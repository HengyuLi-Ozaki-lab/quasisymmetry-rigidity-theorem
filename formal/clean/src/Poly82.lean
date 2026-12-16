import Assembly81
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

noncomputable def val82_0 {F : Type} [Field F] (a x y d p c f q e : F) : F :=
  ((((6*a)*(x*f))+
    (((6*a)*(y*q))+
    (6*(a*c))))+
    ((-((21*x^2)*(d*e)))+
    (((18*x)*(y*(p*e)))+
    ((6*y^2)*(d*e)))))

noncomputable def val82_1 {F : Type} [Field F] (a x y d p f q z r e : F) : F :=
  ((((6*a)*(x*z))+
    (((6*a)*(y*r))+
    ((18*a)*(d*f))))+
    ((((18*a)*(p*q))+
    (-((48*x)*(d^2*e))))+
    (((30*x)*(p^2*e))+
    ((30*y)*(d*(p*e))))))

noncomputable def val82_2 {F : Type} [Field F] (a x y d p z r M N e : F) : F :=
  ((((6*a)*(x*M))+
    (((6*a)*(y*N))+
    ((24*a)*(d*z))))+
    (((24*a)*(p*r))+
    ((-(48*(d^3*e)))+
    ((60*d)*(p^2*e)))))

noncomputable def val82_3 {F : Type} [Field F] (a b w x y d p f q z r e : F) : F :=
  (((((10*a)*(b*(d^2*e)))+
    ((10*a)*(b*(p^2*e))))+
    ((-((6*a)*(x*r)))+
    ((6*a)*(y*z))))+
    (((-((6*a)*(d*q)))+
    ((6*a)*(p*f)))+
    (((10*w^2)*(d^2*e))+
    (((10*w^2)*(p^2*e))+
    (-((45*x)*(d*(p*e))))))))

noncomputable def val82_4 {F : Type} [Field F] (y d p e : F) : F :=
  (((3*y)*(d^2*e))+
    ((12*y)*(p^2*e)))

noncomputable def val82_5 {F : Type} [Field F] (a d p z r e : F) : F :=
  ((((6*a)*(d*z))+
    ((6*a)*(p*r)))+
    ((-(24*(d^3*e)))+
    ((3*d)*(p^2*e))))

noncomputable def val82_6 {F : Type} [Field F] (a d p M N : F) : F :=
  (((6*a)*(d*M))+
    ((6*a)*(p*N)))

noncomputable def val82_7 {F : Type} [Field F] (a b t x y d p c q z r M N : F) : F :=
  (((((48*(a^4*t^4))*(d*(p*c)))+
    (-((6*a^3)*(b*(x^3*N)))))+
    (((6*(a^3*b))*(x^2*(y*M)))+
    (-((48*(a^3*b))*(x^2*(d*r))))))+
    ((((32*(a^3*b))*(x^2*(p*z)))+
    (-((6*(a^3*b))*(x*(y^2*N)))))+
    (((16*(a^3*b))*((x*y)*(d*z)))+
    ((-((16*(a^3*b))*((x*y)*(p*r))))+
    ((24*(a^3*b))*(x*(d^2*q)))))))

noncomputable def val82_8 {F : Type} [Field F] (a b w t x y d p c f q z r M : F) : F :=
  (((((96*(a^3*b))*((x*d)*(p*f)))+
    ((120*(a^3*b))*(x*(p^2*q))))+
    (((6*a^3)*(b*(y^3*M)))+
    (-((32*(a^3*b))*(y^2*(d*r))))))+
    ((((48*(a^3*b))*(y^2*(p*z)))+
    (-((120*(a^3*b))*(y*(d^2*f)))))+
    ((-((96*(a^3*b))*((y*d)*(p*q))))+
    ((-((24*(a^3*b))*(y*(p^2*f))))+
    ((474*(a^3*w))*(t^2*(d^2*c)))))))

noncomputable def val82_9 {F : Type} [Field F] (a b w t x y d p c r M N e : F) : F :=
  (((((54*(a^3*w))*(t^2*(p^2*c)))+
    (-((464*(a^2*b))*((x^2*d^2)*(p*e)))))+
    (((120*(a^2*b))*(x^2*(p^3*e)))+
    ((86*(a^2*b))*((x*y)*(d^3*e)))))+
    (((-(((290*a^2)*(b*x))*((y*d)*(p^2*e))))+
    (-((208*(a^2*b))*((y^2*d^2)*(p*e)))))+
    (((12*a^2)*(w^2*(x^3*N)))+
    ((-((12*(a^2*w^2))*(x^2*(y*M))))+
    ((96*(a^2*w^2))*(x^2*(d*r)))))))

noncomputable def val82_10 {F : Type} [Field F] (a w x y d p f q z r M N : F) : F :=
  ((((-((4*(a^2*w^2))*(x^2*(p*z))))+
    ((12*(a^2*w^2))*(x*(y^2*N))))+
    ((-((92*(a^2*w^2))*((x*y)*(d*z))))+
    ((92*(a^2*w^2))*((x*y)*(p*r)))))+
    ((((132*(a^2*w^2))*(x*(d^2*q)))+
    (-((12*(a^2*w^2))*((x*d)*(p*f)))))+
    (((120*(a^2*w^2))*(x*(p^2*q)))+
    ((-((12*a^2)*(w^2*(y^3*M))))+
    ((4*(a^2*w^2))*(y^2*(d*r)))))))

noncomputable def val82_11 {F : Type} [Field F] (a w l x y d p f q z r M N : F) : F :=
  ((((-((96*(a^2*w^2))*(y^2*(p*z))))+
    (-((120*(a^2*w^2))*(y*(d^2*f)))))+
    (((12*(a^2*w^2))*((y*d)*(p*q)))+
    (-((132*(a^2*w^2))*(y*(p^2*f))))))+
    (((-((21*(a^2*w))*(l*(x^3*M))))+
    (-((21*(a^2*w))*((l*x^2)*(y*N)))))+
    ((-((210*(a^2*w))*((l*x^2)*(d*z))))+
    ((-((84*(a^2*w))*((l*x^2)*(p*r))))+
    (-((21*(a^2*w))*((l*x)*(y^2*M))))))))

noncomputable def val82_12 {F : Type} [Field F] (a w l x y d p f q z r N : F) : F :=
  ((((-(((126*a^2)*(w*l))*((x*y)*(d*r))))+
    (-(((126*a^2)*(w*l))*((x*y)*(p*z)))))+
    ((-((378*(a^2*w))*((l*x)*(d^2*f))))+
    (-(((378*a^2)*(w*l))*((x*d)*(p*q))))))+
    (((-((21*(a^2*w))*(l*(y^3*N))))+
    (-((84*(a^2*w))*((l*y^2)*(d*z)))))+
    ((-((210*(a^2*w))*((l*y^2)*(p*r))))+
    ((-(((378*a^2)*(w*l))*((y*d)*(p*f))))+
    (-((378*(a^2*w))*((l*y)*(p^2*q))))))))

noncomputable def val82_13 {F : Type} [Field F] (a u x y d p f q z r M N : F) : F :=
  (((((3*a^2)*(u*(x^3*M)))+
    ((3*(a^2*u))*(x^2*(y*N))))+
    (((30*(a^2*u))*(x^2*(d*z)))+
    ((12*(a^2*u))*(x^2*(p*r)))))+
    ((((3*(a^2*u))*(x*(y^2*M)))+
    ((18*(a^2*u))*((x*y)*(d*r))))+
    (((18*(a^2*u))*((x*y)*(p*z)))+
    (((54*(a^2*u))*(x*(d^2*f)))+
    ((54*(a^2*u))*((x*d)*(p*q)))))))

noncomputable def val82_14 {F : Type} [Field F] (a u x y d p f q z r M N : F) : F :=
  (((((3*a^2)*(u*(y^3*N)))+
    ((12*(a^2*u))*(y^2*(d*z))))+
    (((30*(a^2*u))*(y^2*(p*r)))+
    ((54*(a^2*u))*((y*d)*(p*f)))))+
    ((((54*(a^2*u))*(y*(p^2*q)))+
    ((22*a^2)*(x^4*M)))+
    (((64*a^2)*(x^3*(y*N)))+
    (((308*a^2)*(x^3*(d*z)))+
    ((214*a^2)*(x^3*(p*r)))))))

noncomputable def val82_15 {F : Type} [Field F] (a x y d p f q z r M N : F) : F :=
  ((((-((2*a^2)*(x^2*(y^2*M))))+
    ((550*(a^2*x^2))*(y*(d*r))))+
    (((6*(a^2*x^2))*(y*(p*z)))+
    (-((72*a^2)*(x^2*(d^2*f))))))+
    ((((666*(a^2*x^2))*(d*(p*q)))+
    (-((174*a^2)*(x^2*(p^2*f)))))+
    (((64*a^2)*(x*(y^3*N)))+
    ((-((226*(a^2*x))*(y^2*(d*z))))+
    ((478*(a^2*x))*(y^2*(p*r)))))))

noncomputable def val82_16 {F : Type} [Field F] (a x y d p c f q z r M : F) : F :=
  (((((210*(a^2*x))*(y*(d^2*q)))+
    (-((102*(a^2*x))*((y*d)*(p*f)))))+
    (((912*(a^2*x))*(y*(p^2*q)))+
    (-((288*a^2)*(x*(d^2*c))))))+
    ((((84*a^2)*(x*(p^2*c)))+
    (-((24*a^2)*(y^4*M))))+
    (((16*a^2)*(y^3*(d*r)))+
    ((-((258*a^2)*(y^3*(p*z))))+
    (-((258*a^2)*(y^2*(d^2*f))))))))

noncomputable def val82_17 {F : Type} [Field F] (a w l x y d p c f q e : F) : F :=
  (((((18*(a^2*y^2))*(d*(p*q)))+
    (-((516*a^2)*(y^2*(p^2*f)))))+
    ((-((48*(a^2*y))*(d*(p*c))))+
    ((508*(a*w^2))*((x^2*d^2)*(p*e)))))+
    ((((120*(a*w^2))*(x^2*(p^3*e)))+
    ((248*(a*w^2))*((x*y)*(d^3*e))))+
    ((((520*a)*(w^2*x))*((y*d)*(p^2*e)))+
    (((116*(a*w^2))*((y^2*d^2)*(p*e)))+
    ((1155*(a*w))*((l*x^2)*(d^3*e)))))))

noncomputable def val82_18 {F : Type} [Field F] (a w l v x y d p z r M N e : F) : F :=
  ((((-(((861*a)*(w*l))*((x^2*d)*(p^2*e))))+
    (((360*a)*(w*l))*((x*y)*(d^2*(p*e)))))+
    ((-(((648*a)*(w*l))*((x*y)*(p^3*e))))+
    ((165*(a*w))*((l*y^2)*(d^3*e)))))+
    (((-(((843*a)*(w*l))*((y^2*d)*(p^2*e))))+
    (-((6*(a*w))*(v*(x^3*M)))))+
    ((-((6*(a*w))*((v*x^2)*(y*N))))+
    ((-((60*(a*w))*((v*x^2)*(d*z))))+
    (-((24*(a*w))*((v*x^2)*(p*r))))))))

noncomputable def val82_19 {F : Type} [Field F] (a w v x y d p f q z r M N : F) : F :=
  ((((-((6*(a*w))*((v*x)*(y^2*M))))+
    (-(((36*a)*(w*v))*((x*y)*(d*r)))))+
    ((-(((36*a)*(w*v))*((x*y)*(p*z))))+
    (-((108*(a*w))*((v*x)*(d^2*f))))))+
    (((-(((108*a)*(w*v))*((x*d)*(p*q))))+
    (-((6*(a*w))*(v*(y^3*N)))))+
    ((-((24*(a*w))*((v*y^2)*(d*z))))+
    ((-((60*(a*w))*((v*y^2)*(p*r))))+
    (-(((108*a)*(w*v))*((y*d)*(p*f))))))))

noncomputable def val82_20 {F : Type} [Field F] (a w u v x y d p q e : F) : F :=
  ((((-((108*(a*w))*((v*y)*(p^2*q))))+
    (-((189*(a*u))*(x^2*(d^3*e)))))+
    (((99*(a*u))*((x^2*d)*(p^2*e)))+
    (-(((72*a)*(u*x))*((y*d^2)*(p*e))))))+
    ((((72*(a*u))*((x*y)*(p^3*e)))+
    (-((27*(a*u))*(y^2*(d^3*e)))))+
    (((117*(a*u))*((y^2*d)*(p^2*e)))+
    (((2*a)*(x^3*(d^3*e)))+
    ((1977*(a*x^3))*(d*(p^2*e)))))))

noncomputable def val82_21 {F : Type} [Field F] (a w v x y d p e : F) : F :=
  (((((2618*(a*x^2))*((y*d^2)*(p*e)))+
    ((1530*(a*x^2))*(y*(p^3*e))))+
    (((572*(a*x))*(y^2*(d^3*e)))+
    ((3552*(a*x))*((y^2*d)*(p^2*e)))))+
    ((((467*(a*y^3))*(d^2*(p*e)))+
    ((384*a)*(y^3*(p^3*e))))+
    (((378*(w*v))*(x^2*(d^3*e)))+
    ((-((198*(w*v))*((x^2*d)*(p^2*e))))+
    (((144*w)*(v*x))*((y*d^2)*(p*e)))))))

noncomputable def val82_22 {F : Type} [Field F] (w v x y d p e : F) : F :=
  ((-((144*(w*v))*((x*y)*(p^3*e))))+
    (((54*(w*v))*(y^2*(d^3*e)))+
    (-((234*(w*v))*((y^2*d)*(p^2*e))))))

set_option linter.unusedVariables false in
noncomputable def poly82P0 {F : Type} [Field F] (a b w l u v t x y d p c f q z r M N e : F) : F :=
  (val82_0 a x y d p c f q e)

set_option linter.unusedVariables false in
noncomputable def poly82P1 {F : Type} [Field F] (a b w l u v t x y d p c f q z r M N e : F) : F :=
  (val82_1 a x y d p f q z r e)

set_option linter.unusedVariables false in
noncomputable def poly82P2 {F : Type} [Field F] (a b w l u v t x y d p c f q z r M N e : F) : F :=
  (val82_2 a x y d p z r M N e)

set_option linter.unusedVariables false in
noncomputable def poly82H0 {F : Type} [Field F] (a b w l u v t x y d p c f q z r M N e : F) : F :=
  ((val82_3 a b w x y d p f q z r e)+
    (val82_4 y d p e))

set_option linter.unusedVariables false in
noncomputable def poly82G0 {F : Type} [Field F] (a b w l u v t x y d p c f q z r M N e : F) : F :=
  (val82_5 a d p z r e)

set_option linter.unusedVariables false in
noncomputable def poly82G1 {F : Type} [Field F] (a b w l u v t x y d p c f q z r M N e : F) : F :=
  (val82_6 a d p M N)

set_option linter.unusedVariables false in
noncomputable def poly82B0 {F : Type} [Field F] (a b w l u v t x y d p c f q z r M N e : F) : F :=
  (((((val82_7 a b t x y d p c q z r M N)+
    (val82_8 a b w t x y d p c f q z r M))+
    ((val82_9 a b w t x y d p c r M N e)+
    (val82_10 a w x y d p f q z r M N)))+
    (((val82_11 a w l x y d p f q z r M N)+
    (val82_12 a w l x y d p f q z r N))+
    ((val82_13 a u x y d p f q z r M N)+
    (val82_14 a u x y d p f q z r M N))))+
    ((((val82_15 a x y d p f q z r M N)+
    (val82_16 a x y d p c f q z r M))+
    ((val82_17 a w l x y d p c f q e)+
    (val82_18 a w l v x y d p z r M N e)))+
    (((val82_19 a w v x y d p f q z r M N)+
    (val82_20 a w u v x y d p q e))+
    ((val82_21 a w v x y d p e)+
    (val82_22 w v x y d p e)))))

end QSR.Integration.Ord.AxisField.Lower
