import Face86
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000

noncomputable def raw86P0 {F : Type} [Field F] (a x d c f e : F) : F :=
  ((2*(a*c))+((((-7)*d)*(e*(x^2)))+((2*a)*(f*x))))
noncomputable def eval86P0 {F : Type} [Field F] (a x d c f e : F) : F :=
  (((2*a)*(f*x))+
    ((2*(a*c))+
    (((-7)*d)*(e*(x^2)))))

noncomputable def raw86P1 {F : Type} [Field F] (a x d p f q z e : F) : F :=
  (((((-16)*e)*(x*(d^2)))+((2*a)*(x*z)))+(((6*a)*(d*f))+(((6*a)*(p*q))+((10*e)*(x*(p^2))))))
noncomputable def eval86P1 {F : Type} [Field F] (a x d p f q z e : F) : F :=
  ((((2*a)*(x*z))+
    ((6*a)*(d*f)))+
    (((6*a)*(p*q))+
    ((((-16)*e)*(x*(d^2)))+
    ((10*e)*(x*(p^2))))))

noncomputable def raw86P2 {F : Type} [Field F] (a x d p f q z r M e : F) : F :=
  ((((-16)*(e*(d^3)))+((6*(a*(f^2)))+(6*(a*(q^2)))))+((((2*M)*(a*x))+((8*a)*(d*z)))+(((8*a)*(p*r))+((20*d)*(e*(p^2))))))
noncomputable def eval86P2 {F : Type} [Field F] (a x d p f q z r M e σ : F) : F :=
  ((((2*M)*(a*x))+
    (((8*a)*(d*z))+
    ((8*a)*(p*r))))+
    ((((6*(a*(f^2)))*σ^1)+
    ((6*(a*(q^2)))*σ^1))+
    (((-16)*(e*(d^3)))+
    ((20*d)*(e*(p^2))))))

noncomputable def raw86P3 {F : Type} [Field F] (a x d p f q z r M N L : F) : F :=
  ((((2*L)*(a*x))+((10*M)*(a*d)))+(((10*N)*(a*p))+(((20*a)*(f*z))+((20*a)*(q*r)))))
noncomputable def eval86P3 {F : Type} [Field F] (a x d p f q z r M N L σ : F) : F :=
  ((((2*L)*(a*x))+
    ((10*M)*(a*d)))+
    (((10*N)*(a*p))+
    ((((20*a)*(f*z))*σ^1)+
    (((20*a)*(q*r))*σ^1))))

noncomputable def raw86H0 {F : Type} [Field F] (a x d p f q r e : F) : F :=
  (((((-2)*a)*(d*q))+(((-2)*a)*(r*x)))+(((2*a)*(f*p))+(((-15)*d)*(e*(p*x)))))
noncomputable def eval86H0 {F : Type} [Field F] (a x d p f q r e : F) : F :=
  (((((-2)*a)*(r*x))+
    (((-2)*a)*(d*q)))+
    (((2*a)*(f*p))+
    (((-15)*d)*(e*(p*x)))))

noncomputable def raw86H1 {F : Type} [Field F] (a x d p z r N e : F) : F :=
  (((4*(e*(p^3)))+(((-14)*e)*(p*(d^2))))+((((-4)*a)*(d*r))+((((-2)*N)*(a*x))+((4*a)*(p*z)))))
noncomputable def eval86H1 {F : Type} [Field F] (a x d p z r N e : F) : F :=
  (((((-2)*N)*(a*x))+
    (((-4)*a)*(d*r)))+
    (((4*a)*(p*z))+
    ((((-14)*e)*(p*(d^2)))+
    (4*(e*(p^3))))))

noncomputable def raw86H2 {F : Type} [Field F] (a x d p f q z r M N T : F) : F :=
  (((((-6)*N)*(a*d))+(((-4)*a)*(f*r)))+((((-2)*T)*(a*x))+(((4*a)*(q*z))+((6*M)*(a*p)))))
noncomputable def eval86H2 {F : Type} [Field F] (a x d p f q z r M N T σ : F) : F :=
  (((((-2)*T)*(a*x))+
    (((-6)*N)*(a*d)))+
    (((6*M)*(a*p))+
    (((((-4)*a)*(f*r))*σ^1)+
    (((4*a)*(q*z))*σ^1))))

noncomputable def raw86G0 {F : Type} [Field F] (a d p f q z r e : F) : F :=
  ((((-8)*(e*(d^3)))+((2*(a*(f^2)))+(2*(a*(q^2)))))+((d*(e*(p^2)))+(((2*a)*(d*z))+((2*a)*(p*r)))))
noncomputable def eval86G0 {F : Type} [Field F] (a d p f q z r e σ : F) : F :=
  ((((2*a)*(d*z))+
    (((2*a)*(p*r))+
    ((2*(a*(f^2)))*σ^1)))+
    (((2*(a*(q^2)))*σ^1)+
    (((-8)*(e*(d^3)))+
    (d*(e*(p^2))))))

noncomputable def raw86G1 {F : Type} [Field F] (a d p f q z r M N : F) : F :=
  ((((2*M)*(a*d))+((2*N)*(a*p)))+(((6*a)*(f*z))+((6*a)*(q*r))))
noncomputable def eval86G1 {F : Type} [Field F] (a d p f q z r M N σ : F) : F :=
  ((((2*M)*(a*d))+
    ((2*N)*(a*p)))+
    ((((6*a)*(f*z))*σ^1)+
    (((6*a)*(q*r))*σ^1)))

noncomputable def raw86B0 {F : Type} [Field F] (a b w t x y d p c f q z r M e : F) : F :=
  (((((((-60)*a)*((f^2)*(x^3)))+((2*e)*((d^3)*(x^3))))+(((22*M)*(a*(x^4)))+((72*a)*((q^2)*(x^3)))))+(((((-288)*a)*(c*(x*(d^2))))+(((-174)*a)*(f*((p^2)*(x^2)))))+((((-72)*a)*(f*((d^2)*(x^2))))+(((84*a)*(c*(x*(p^2))))+((214*a)*(p*(r*(x^3))))))))+(((((308*a)*(d*(z*(x^3))))+((1977*d)*(e*((p^2)*(x^3)))))+((((-48)*(a*c))*(d*(p*y)))+(((-48)*(a*c))*(d*(p*(w^2))))))+(((((-48)*(b*c))*(d*(p*(a^2))))+((48*(c*d))*(p*((a^3)*(t^4)))))+(((54*(c*w))*((a^2)*((p^2)*(t^2))))+(((474*(c*w))*((a^2)*((d^2)*(t^2))))+((666*(a*d))*(p*(q*(x^2)))))))))
noncomputable def eval86B0 {F : Type} [Field F] (a b w t x y d p c f q z r M e β σ : F) : F :=
  (((((((48*(c*d))*(p*((a^3)*(t^4))))*β^1)+
    ((((-48)*(b*c))*(d*(p*(a^2))))*β^1))+
    ((((474*(c*w))*((a^2)*((d^2)*(t^2))))*β^1)+
    (((54*(c*w))*((a^2)*((p^2)*(t^2))))*β^1)))+
    ((((((-48)*(a*c))*(d*(p*(w^2))))*β^1)+
    ((22*M)*(a*(x^4))))+
    (((308*a)*(d*(z*(x^3))))+
    (((214*a)*(p*(r*(x^3))))+
    ((((-60)*a)*((f^2)*(x^3)))*σ^1)))))+
    ((((((72*a)*((q^2)*(x^3)))*σ^1)+
    (((-72)*a)*(f*((d^2)*(x^2)))))+
    (((666*(a*d))*(p*(q*(x^2))))+
    (((-174)*a)*(f*((p^2)*(x^2))))))+
    (((((-288)*a)*(c*(x*(d^2))))+
    ((84*a)*(c*(x*(p^2)))))+
    ((((-48)*(a*c))*(d*(p*y)))+
    (((2*e)*((d^3)*(x^3)))+
    ((1977*d)*(e*((p^2)*(x^3)))))))))

noncomputable def raw86B1 {F : Type} [Field F] (a x d p c f q z r M N L e : F) : F :=
  (((((((-288)*a)*(c*(d^3)))+((22*L)*(a*(x^4))))+(((726*e)*((d^4)*(x^2)))+(((1824*e)*((p^4)*(x^2)))+(((-1296)*a)*(f*(x*(d^3)))))))+(((((-324)*a)*(d*((f^2)*(x^2))))+(((-168)*a)*(z*((p^2)*(x^2)))))+(((36*a)*(c*(d*(p^2))))+(((188*a)*(f*(z*(x^3))))+((278*N)*(a*(p*(x^3))))))))+(((((358*a)*(q*(r*(x^3))))+((396*M)*(a*(d*(x^3)))))+(((852*a)*(z*((d^2)*(x^2))))+(((882*a)*(d*((q^2)*(x^2))))+((1248*a)*(q*(x*(p^3)))))))+((((8447*e)*((d^2)*((p^2)*(x^2))))+(((-858)*(a*d))*(f*(x*(p^2)))))+(((438*(a*f))*(p*(q*(x^2))))+(((1134*(a*p))*(q*(x*(d^2))))+((1858*(a*d))*(p*(r*(x^2)))))))))
noncomputable def eval86B1 {F : Type} [Field F] (a x d p c f q z r M N L e σ : F) : F :=
  ((((((22*L)*(a*(x^4)))+
    ((396*M)*(a*(d*(x^3)))))+
    (((278*N)*(a*(p*(x^3))))+
    ((((188*a)*(f*(z*(x^3))))*σ^1)+
    (((358*a)*(q*(r*(x^3))))*σ^1))))+
    ((((852*a)*(z*((d^2)*(x^2))))+
    ((1858*(a*d))*(p*(r*(x^2)))))+
    (((((-324)*a)*(d*((f^2)*(x^2))))*σ^1)+
    ((((882*a)*(d*((q^2)*(x^2))))*σ^1)+
    (((-168)*a)*(z*((p^2)*(x^2))))))))+
    ((((((438*(a*f))*(p*(q*(x^2))))*σ^1)+
    (((-1296)*a)*(f*(x*(d^3)))))+
    (((1134*(a*p))*(q*(x*(d^2))))+
    ((((-858)*(a*d))*(f*(x*(p^2))))+
    ((1248*a)*(q*(x*(p^3)))))))+
    (((((-288)*a)*(c*(d^3)))+
    ((36*a)*(c*(d*(p^2)))))+
    (((726*e)*((d^4)*(x^2)))+
    (((8447*e)*((d^2)*((p^2)*(x^2))))+
    ((1824*e)*((p^4)*(x^2))))))))

end QSR.Integration.Ord.AxisField.Lower
