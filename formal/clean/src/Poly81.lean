import Assembly80
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

noncomputable def val81_0 {F : Type} [Field F] (a b x y d p f q z r M N : F) : F :=
  ((((-((6*a^2)*(b*(x^3*N))))+
    ((6*(a^2*b))*(x^2*(y*M))))+
    ((-((48*(a^2*b))*(x^2*(d*r))))+
    (((32*(a^2*b))*(x^2*(p*z)))+
    ((60*(a^2*b))*(x^2*(f*q))))))+
    (((-((6*(a^2*b))*(x*(y^2*N))))+
    ((16*(a^2*b))*((x*y)*(d*z))))+
    ((-((16*(a^2*b))*((x*y)*(p*r))))+
    ((-((60*(a^2*b))*(x*(y*f^2))))+
    ((60*(a^2*b))*(x*(y*q^2)))))))

noncomputable def val81_1 {F : Type} [Field F] (a b x y d p f q z r M : F) : F :=
  (((((24*(a^2*b))*(x*(d^2*q)))+
    ((96*(a^2*b))*((x*d)*(p*f))))+
    (((120*(a^2*b))*(x*(p^2*q)))+
    (((6*a^2)*(b*(y^3*M)))+
    (-((32*(a^2*b))*(y^2*(d*r)))))))+
    ((((48*(a^2*b))*(y^2*(p*z)))+
    (-((60*(a^2*b))*(y^2*(f*q)))))+
    ((-((120*(a^2*b))*(y*(d^2*f))))+
    ((-((96*(a^2*b))*((y*d)*(p*q))))+
    (-((24*(a^2*b))*(y*(p^2*f))))))))

noncomputable def val81_2 {F : Type} [Field F] (a w x y d p f q z r M N : F) : F :=
  (((((12*a)*(w^2*(x^3*N)))+
    (-((12*(a*w^2))*(x^2*(y*M)))))+
    (((96*(a*w^2))*(x^2*(d*r)))+
    ((-((4*(a*w^2))*(x^2*(p*z))))+
    ((60*(a*w^2))*(x^2*(f*q))))))+
    ((((12*(a*w^2))*(x*(y^2*N)))+
    (-((92*(a*w^2))*((x*y)*(d*z)))))+
    (((92*(a*w^2))*((x*y)*(p*r)))+
    ((-((60*(a*w^2))*(x*(y*f^2))))+
    ((60*(a*w^2))*(x*(y*q^2)))))))

noncomputable def val81_3 {F : Type} [Field F] (a w x y d p f q z r M : F) : F :=
  (((((132*(a*w^2))*(x*(d^2*q)))+
    (-((12*(a*w^2))*((x*d)*(p*f)))))+
    (((120*(a*w^2))*(x*(p^2*q)))+
    ((-((12*a)*(w^2*(y^3*M))))+
    ((4*(a*w^2))*(y^2*(d*r))))))+
    (((-((96*(a*w^2))*(y^2*(p*z))))+
    (-((60*(a*w^2))*(y^2*(f*q)))))+
    ((-((120*(a*w^2))*(y*(d^2*f))))+
    (((12*(a*w^2))*((y*d)*(p*q)))+
    (-((132*(a*w^2))*(y*(p^2*f))))))))

noncomputable def val81_4 {F : Type} [Field F] (a w l x y d p f q z r M N : F) : F :=
  ((((-((21*(a*w))*(l*(x^3*M))))+
    (-((21*(a*w))*((l*x^2)*(y*N)))))+
    ((-((210*(a*w))*((l*x^2)*(d*z))))+
    ((-((84*(a*w))*((l*x^2)*(p*r))))+
    (-((63*(a*w))*(l*(x^2*f^2)))))))+
    (((-((63*(a*w))*(l*(x^2*q^2))))+
    (-((21*(a*w))*((l*x)*(y^2*M)))))+
    ((-(((126*a)*(w*l))*((x*y)*(d*r))))+
    ((-(((126*a)*(w*l))*((x*y)*(p*z))))+
    (-((378*(a*w))*((l*x)*(d^2*f))))))))

noncomputable def val81_5 {F : Type} [Field F] (a w l u x y d p f q z r M N : F) : F :=
  ((((-(((378*a)*(w*l))*((x*d)*(p*q))))+
    (-((21*(a*w))*(l*(y^3*N)))))+
    ((-((84*(a*w))*((l*y^2)*(d*z))))+
    ((-((210*(a*w))*((l*y^2)*(p*r))))+
    (-((63*(a*w))*(l*(y^2*f^2)))))))+
    (((-((63*(a*w))*(l*(y^2*q^2))))+
    (-(((378*a)*(w*l))*((y*d)*(p*f)))))+
    ((-((378*(a*w))*((l*y)*(p^2*q))))+
    (((3*a)*(u*(x^3*M)))+
    ((3*(a*u))*(x^2*(y*N)))))))

noncomputable def val81_6 {F : Type} [Field F] (a u x y d p f q z r M N : F) : F :=
  (((((30*(a*u))*(x^2*(d*z)))+
    ((12*(a*u))*(x^2*(p*r))))+
    (((9*a)*(u*(x^2*f^2)))+
    (((9*a)*(u*(x^2*q^2)))+
    ((3*(a*u))*(x*(y^2*M))))))+
    ((((18*(a*u))*((x*y)*(d*r)))+
    ((18*(a*u))*((x*y)*(p*z))))+
    (((54*(a*u))*(x*(d^2*f)))+
    (((54*(a*u))*((x*d)*(p*q)))+
    ((3*a)*(u*(y^3*N)))))))

noncomputable def val81_7 {F : Type} [Field F] (a u x y d p f q z r M N : F) : F :=
  (((((12*(a*u))*(y^2*(d*z)))+
    ((30*(a*u))*(y^2*(p*r))))+
    (((9*a)*(u*(y^2*f^2)))+
    (((9*a)*(u*(y^2*q^2)))+
    ((54*(a*u))*((y*d)*(p*f))))))+
    ((((54*(a*u))*(y*(p^2*q)))+
    ((22*a)*(x^4*M)))+
    (((64*a)*(x^3*(y*N)))+
    (((308*a)*(x^3*(d*z)))+
    ((214*a)*(x^3*(p*r)))))))

noncomputable def val81_8 {F : Type} [Field F] (a x y d p f q z r M N : F) : F :=
  ((((-((60*a)*(x^3*f^2)))+
    ((72*a)*(x^3*q^2)))+
    ((-((2*a)*(x^2*(y^2*M))))+
    (((550*(a*x^2))*(y*(d*r)))+
    ((6*(a*x^2))*(y*(p*z))))))+
    ((((120*(a*x^2))*(y*(f*q)))+
    (-((72*a)*(x^2*(d^2*f)))))+
    (((666*(a*x^2))*(d*(p*q)))+
    ((-((174*a)*(x^2*(p^2*f))))+
    ((64*a)*(x*(y^3*N)))))))

noncomputable def val81_9 {F : Type} [Field F] (a x y d p f q z r : F) : F :=
  ((((-((226*(a*x))*(y^2*(d*z))))+
    ((478*(a*x))*(y^2*(p*r))))+
    ((-((96*a)*(x*(y^2*f^2))))+
    (((270*a)*(x*(y^2*q^2)))+
    ((210*(a*x))*(y*(d^2*q))))))+
    (((-((102*(a*x))*((y*d)*(p*f))))+
    ((912*(a*x))*(y*(p^2*q))))+
    ((-((288*a)*(x*d^4)))+
    ((-((204*a)*(x*(d^2*p^2))))+
    ((84*a)*(x*p^4))))))

noncomputable def val81_10 {F : Type} [Field F] (a w v x y d p f q z r M : F) : F :=
  ((((-((24*a)*(y^4*M)))+
    ((16*a)*(y^3*(d*r))))+
    ((-((258*a)*(y^3*(p*z))))+
    ((-((114*a)*(y^3*(f*q))))+
    (-((258*a)*(y^2*(d^2*f)))))))+
    ((((18*(a*y^2))*(d*(p*q)))+
    (-((516*a)*(y^2*(p^2*f)))))+
    ((-((48*a)*(y*(d^3*p))))+
    ((-((48*a)*(y*(d*p^3))))+
    (-((6*w)*(v*(x^3*M))))))))

noncomputable def val81_11 {F : Type} [Field F] (w v x y d p f q z r M N : F) : F :=
  ((((-((6*(w*v))*(x^2*(y*N))))+
    (-((60*(w*v))*(x^2*(d*z)))))+
    ((-((24*(w*v))*(x^2*(p*r))))+
    ((-((18*w)*(v*(x^2*f^2))))+
    (-((18*w)*(v*(x^2*q^2)))))))+
    (((-((6*(w*v))*(x*(y^2*M))))+
    (-((36*(w*v))*((x*y)*(d*r)))))+
    ((-((36*(w*v))*((x*y)*(p*z))))+
    ((-((108*(w*v))*(x*(d^2*f))))+
    (-((108*(w*v))*((x*d)*(p*q))))))))

noncomputable def val81_12 {F : Type} [Field F] (w v y d p f q z r N : F) : F :=
  (((-((6*w)*(v*(y^3*N))))+
    ((-((24*(w*v))*(y^2*(d*z))))+
    (-((60*(w*v))*(y^2*(p*r))))))+
    (((-((18*w)*(v*(y^2*f^2))))+
    (-((18*w)*(v*(y^2*q^2)))))+
    ((-((108*(w*v))*((y*d)*(p*f))))+
    (-((108*(w*v))*(y*(p^2*q)))))))

noncomputable def poly81 {F : Type} [Field F] (a b w l u v x y d p f q z r M N : F) : F :=
  ((((val81_0 a b x y d p f q z r M N)+
    ((val81_1 a b x y d p f q z r M)+
    (val81_2 a w x y d p f q z r M N)))+
    ((val81_3 a w x y d p f q z r M)+
    ((val81_4 a w l x y d p f q z r M N)+
    (val81_5 a w l u x y d p f q z r M N))))+
    (((val81_6 a u x y d p f q z r M N)+
    ((val81_7 a u x y d p f q z r M N)+
    (val81_8 a x y d p f q z r M N)))+
    (((val81_9 a x y d p f q z r)+
    (val81_10 a w v x y d p f q z r M))+
    ((val81_11 w v x y d p f q z r M N)+
    (val81_12 w v y d p f q z r N)))))

end QSR.Integration.Ord.AxisField.Lower
