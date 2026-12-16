import Use00ah
import Use10ah
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 420000000
set_option maxRecDepth 160000
attribute [local instance] czW1f

variable {F : Type} [Field F] [CharZero F]

theorem atA0 (a b l w p q r ξ T J d v C D i : F) :
    formA0 (grid a b l w p q r ξ T J d v C D i)=((C*(((D*(((((((16*ξ)*(a^2))*J)+(D*((((((8*(ξ^2))*a)*d)*i)-((((16*(ξ^2))*a)*i)*v))+((16*ξ)*(a^2)))))-((48*(a^3))*i))+(d*((((((-8)*(ξ^2))*a)*d)*i)+(ξ*(((((24*ξ)*a)*i)*J)+(40*(a^2)))))))+(v*(((((((-4)*(ξ^2))*a)*d)*i)+((((8*(ξ^2))*a)*i)*v))+(ξ*((((((-16)*ξ)*a)*i)*J)-(88*(a^2))))))))+(d*(((ξ*d)*((((((-16)*ξ)*a)*i)*J)-(16*(a^2))))+(ξ*(((((16*ξ)*a)*i)*(J^2))+((16*(a^2))*J))))))+(v*((((16*(a^3))*i)+(d*(((((24*(ξ^2))*a)*d)*i)+(ξ*((((((-4)*ξ)*a)*i)*J)+(32*(a^2)))))))+(v*(((((((-40)*(ξ^2))*a)*d)*i)+((((24*(ξ^2))*a)*i)*v))-((32*ξ)*(a^2))))))))+((T*v)*(((((ξ*a)*d)*(((6*i)*q)-(l^2)))+(((ξ*a)*v)*((((-12)*i)*q)+(2*(l^2)))))+((a^2)*(((2*i)*(l^2))+(12*q)))))) := by rfl

theorem atB0 (a b l w p q r ξ T J d v C D i : F) :
    formB0 (grid a b l w p q r ξ T J d v C D i)=((C*(((D*((((D*((((D*(((((288*ξ)*(a^2))*d)-(((576*ξ)*(a^2))*v))-((576*(a^3))*i)))-(((1728*(a^3))*i)*J))+(d*(((((-768)*ξ)*(a^2))*d)+(((1632*ξ)*(a^2))*J))))+(v*((((((1152*ξ)*(a^2))*d)-(((1728*ξ)*(a^2))*J))-(((768*ξ)*(a^2))*v))+((768*(a^3))*i)))))-(((1152*(a^3))*i)*(J^2)))+(d*(((((2688*ξ)*(a^2))*(J^2))-(((288*(a^3))*i)*J))+(d*(((((576*ξ)*(a^2))*d)-(((2688*ξ)*(a^2))*J))+((288*(a^3))*i))))))+(v*(((((((-1152)*ξ)*(a^2))*(J^2))+(((768*(a^3))*i)*J))+(d*(((((48*ξ)*(a^2))*d)+(((1296*ξ)*(a^2))*J))-((576*(a^3))*i))))+(v*(((((((-672)*ξ)*(a^2))*d)-(((768*ξ)*(a^2))*J))+(((1248*ξ)*(a^2))*v))+((2112*(a^3))*i)))))))+(d*((((1152*ξ)*(a^2))*(J^3))+(d*(((((-2016)*ξ)*(a^2))*(J^2))+(d*(((((-96)*ξ)*(a^2))*d)+(((960*ξ)*(a^2))*J))))))))+(v*((d*((((((-480)*ξ)*(a^2))*(J^2))+(((96*(a^3))*i)*J))+(d*((((((-672)*ξ)*(a^2))*d)+(((1152*ξ)*(a^2))*J))-((96*(a^3))*i)))))+(v*((d*(((((2064*ξ)*(a^2))*d)-(((1584*ξ)*(a^2))*J))+((192*(a^3))*i)))+(v*((((((-4608)*ξ)*(a^2))*d)+(((5472*ξ)*(a^2))*v))+((2496*(a^3))*i)))))))))+((T*v)*((d*((((a^2)*d)*((((-12)*i)*(l^2))-(72*q)))+((a^2)*((((12*i)*J)*(l^2))+((72*J)*q)))))+(v*((((a^2)*d)*(((24*i)*(l^2))+(144*q)))+(((a^2)*v)*((((-24)*i)*(l^2))-(144*q)))))))) := by rfl

theorem atC0 (a b l w p q r ξ T J d v C D i : F) :
    formC0 (grid a b l w p q r ξ T J d v C D i)=((C*(((D*(((D*(((D*((d*(((((((-528)*ξ)*(a^2))*d)*i)+((((96*ξ)*(a^2))*i)*J))-(864*(a^3))))+(v*((((((1488*ξ)*(a^2))*d)*i)-((((1056*ξ)*(a^2))*i)*v))+(864*(a^3))))))+(d*((((((768*ξ)*(a^2))*i)*(J^2))-((2304*(a^3))*J))+(d*((((((768*ξ)*(a^2))*d)*i)-((((3264*ξ)*(a^2))*i)*J))-(1152*(a^3)))))))+(v*((((2592*(a^3))*J)+(d*(((((((-480)*ξ)*(a^2))*d)*i)+((((5472*ξ)*(a^2))*i)*J))+(3744*(a^3)))))+(v*((((((((-288)*ξ)*(a^2))*d)*i)-((((3168*ξ)*(a^2))*i)*J))+((((96*ξ)*(a^2))*i)*v))-(2688*(a^3))))))))+(d*((((((1824*ξ)*(a^2))*i)*(J^3))-((576*(a^3))*(J^2)))+(d*(((((((-6096)*ξ)*(a^2))*i)*(J^2))-((1872*(a^3))*J))+(d*(((((((-336)*ξ)*(a^2))*d)*i)+((((3312*ξ)*(a^2))*i)*J))-(144*(a^3)))))))))+(v*((((1728*(a^3))*(J^2))+(d*((((((4512*ξ)*(a^2))*i)*(J^2))+((4080*(a^3))*J))+(d*(((((((-984)*ξ)*(a^2))*d)*i)-((((216*ξ)*(a^2))*i)*J))+(1968*(a^3)))))))+(v*((((((((-2112)*ξ)*(a^2))*i)*(J^2))-((2688*(a^3))*J))+(d*((((((1800*ξ)*(a^2))*d)*i)-((((1896*ξ)*(a^2))*i)*J))-(2016*(a^3)))))+(v*((((((((-2736)*ξ)*(a^2))*d)*i)+((((96*ξ)*(a^2))*i)*J))+((((3408*ξ)*(a^2))*i)*v))-(1632*(a^3))))))))))+(d*(((((1152*ξ)*(a^2))*i)*(J^4))+(d*((((((-3648)*ξ)*(a^2))*i)*(J^3))+(d*(((((((-768)*ξ)*(a^2))*d)*i)*J)+((((3264*ξ)*(a^2))*i)*(J^2)))))))))+(v*((d*((((((432*ξ)*(a^2))*i)*(J^3))-((288*(a^3))*(J^2)))+(d*((((((1176*ξ)*(a^2))*i)*(J^2))+((240*(a^3))*J))+(d*((((((672*ξ)*(a^2))*d)*i)-((((2280*ξ)*(a^2))*i)*J))+(48*(a^3))))))))+(v*((d*(((((((-2112)*ξ)*(a^2))*i)*(J^2))-((240*(a^3))*J))+(d*(((((((-1368)*ξ)*(a^2))*d)*i)+((((3576*ξ)*(a^2))*i)*J))-(144*(a^3))))))+(v*((d*((((((3120*ξ)*(a^2))*d)*i)-((((3168*ξ)*(a^2))*i)*J))-(96*(a^3))))+(v*(((((((-6192)*ξ)*(a^2))*d)*i)+((((7488*ξ)*(a^2))*i)*v))-(2208*(a^3))))))))))))+((T*v)*((d*(((a^2)*((((216*i)*(J^2))*q)-((36*(J^2))*(l^2))))+(d*((((a^2)*d)*((((-36)*i)*q)+(6*(l^2))))+((a^2)*(((((-180)*i)*J)*q)+((30*J)*(l^2))))))))+(v*((d*((((a^2)*d)*(((108*i)*q)-(18*(l^2))))+((a^2)*((((180*i)*J)*q)-((30*J)*(l^2))))))+(v*((((a^2)*d)*(((72*i)*q)-(12*(l^2))))+(((a^2)*v)*((((-360)*i)*q)+(60*(l^2))))))))))) := by rfl

def constraints0 (ρ : ℕ → F) := formA0 ρ=0 ∧ formB0 ρ=0 ∧ formC0 ρ=0

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
end
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 420000000
set_option maxRecDepth 160000
attribute [local instance] czW1f

variable {F : Type} [Field F] [CharZero F]

theorem atA1 (a b l w p q r ξ T J d v C D i : F) :
    formA1 (grid a b l w p q r ξ T J d v C D i)=((C*(((D*(((((((16*ξ)*(a^2))*J)+(D*((((((8*(ξ^2))*a)*d)*i)-((((16*(ξ^2))*a)*i)*v))+((16*ξ)*(a^2)))))-((48*(a^3))*i))+(d*((((((-8)*(ξ^2))*a)*d)*i)+(ξ*(((((24*ξ)*a)*i)*J)+(40*(a^2)))))))+(v*(((((((-4)*(ξ^2))*a)*d)*i)+((((8*(ξ^2))*a)*i)*v))+(ξ*((((((-16)*ξ)*a)*i)*J)-(88*(a^2))))))))+(d*(((ξ*d)*((((((-16)*ξ)*a)*i)*J)-(16*(a^2))))+(ξ*(((((16*ξ)*a)*i)*(J^2))+((16*(a^2))*J))))))+(v*((((16*(a^3))*i)+(d*(((((24*(ξ^2))*a)*d)*i)+(ξ*((((((-4)*ξ)*a)*i)*J)+(32*(a^2)))))))+(v*(((((((-40)*(ξ^2))*a)*d)*i)+((((24*(ξ^2))*a)*i)*v))-((32*ξ)*(a^2))))))))+(T*((((ξ*d)*(((((-2)*ξ)*a)*J)+(a*((a*(((8*i)*p)-(2*i)))-(((4*b)*i)*r)))))+((a^2)*((a*((16*p)-12))-((8*b)*r))))+(v*(((((6*(ξ^2))*a)*d)+(((ξ^2)*v)*((a*(((-4)*p)-4))+((2*b)*r))))+((ξ*a)*((a*((((-24)*i)*p)+(8*i)))+(((12*b)*i)*r)))))))) := by rfl

theorem atB1 (a b l w p q r ξ T J d v C D i : F) :
    formB1 (grid a b l w p q r ξ T J d v C D i)=((C*(((D*((((D*((((D*(((((288*ξ)*(a^2))*d)-(((576*ξ)*(a^2))*v))-((576*(a^3))*i)))-(((1728*(a^3))*i)*J))+(d*(((((-768)*ξ)*(a^2))*d)+(((1632*ξ)*(a^2))*J))))+(v*((((((1152*ξ)*(a^2))*d)-(((1728*ξ)*(a^2))*J))-(((768*ξ)*(a^2))*v))+((768*(a^3))*i)))))-(((1152*(a^3))*i)*(J^2)))+(d*(((((2688*ξ)*(a^2))*(J^2))-(((288*(a^3))*i)*J))+(d*(((((576*ξ)*(a^2))*d)-(((2688*ξ)*(a^2))*J))+((288*(a^3))*i))))))+(v*(((((((-1152)*ξ)*(a^2))*(J^2))+(((768*(a^3))*i)*J))+(d*(((((48*ξ)*(a^2))*d)+(((1296*ξ)*(a^2))*J))-((576*(a^3))*i))))+(v*(((((((-672)*ξ)*(a^2))*d)-(((768*ξ)*(a^2))*J))+(((1248*ξ)*(a^2))*v))+((2112*(a^3))*i)))))))+(d*((((1152*ξ)*(a^2))*(J^3))+(d*(((((-2016)*ξ)*(a^2))*(J^2))+(d*(((((-96)*ξ)*(a^2))*d)+(((960*ξ)*(a^2))*J))))))))+(v*((d*((((((-480)*ξ)*(a^2))*(J^2))+(((96*(a^3))*i)*J))+(d*((((((-672)*ξ)*(a^2))*d)+(((1152*ξ)*(a^2))*J))-((96*(a^3))*i)))))+(v*((d*(((((2064*ξ)*(a^2))*d)-(((1584*ξ)*(a^2))*J))+((192*(a^3))*i)))+(v*((((((-4608)*ξ)*(a^2))*d)+(((5472*ξ)*(a^2))*v))+((2496*(a^3))*i)))))))))+(T*((d*((((((96*ξ)*(a^2))*i)*(J^2))+((a^2)*((a*(((96*J)*p)-(72*J)))-(((48*b)*J)*r))))+(d*((((((24*ξ)*(a^2))*d)*i)-((((120*ξ)*(a^2))*i)*J))+((a^2)*((a*(72-(96*p)))+((48*b)*r)))))))+(v*((d*((((((168*ξ)*(a^2))*d)*i)-((((120*ξ)*(a^2))*i)*J))+((a^2)*((a*((192*p)-144))-((96*b)*r)))))+(v*(((((ξ*a)*d)*((a*((((-192)*i)*p)-(204*i)))+(((96*b)*i)*r)))+(((ξ*a)*v)*((a*(((288*i)*p)+(168*i)))-(((144*b)*i)*r))))+((a^2)*((a*(120-(384*p)))+((192*b)*r)))))))))) := by rfl

theorem atC1 (a b l w p q r ξ T J d v C D i : F) :
    formC1 (grid a b l w p q r ξ T J d v C D i)=((C*(((D*(((D*(((D*((d*(((((((-528)*ξ)*(a^2))*d)*i)+((((96*ξ)*(a^2))*i)*J))-(864*(a^3))))+(v*((((((1488*ξ)*(a^2))*d)*i)-((((1056*ξ)*(a^2))*i)*v))+(864*(a^3))))))+(d*((((((768*ξ)*(a^2))*i)*(J^2))-((2304*(a^3))*J))+(d*((((((768*ξ)*(a^2))*d)*i)-((((3264*ξ)*(a^2))*i)*J))-(1152*(a^3)))))))+(v*((((2592*(a^3))*J)+(d*(((((((-480)*ξ)*(a^2))*d)*i)+((((5472*ξ)*(a^2))*i)*J))+(3744*(a^3)))))+(v*((((((((-288)*ξ)*(a^2))*d)*i)-((((3168*ξ)*(a^2))*i)*J))+((((96*ξ)*(a^2))*i)*v))-(2688*(a^3))))))))+(d*((((((1824*ξ)*(a^2))*i)*(J^3))-((576*(a^3))*(J^2)))+(d*(((((((-6096)*ξ)*(a^2))*i)*(J^2))-((1872*(a^3))*J))+(d*(((((((-336)*ξ)*(a^2))*d)*i)+((((3312*ξ)*(a^2))*i)*J))-(144*(a^3)))))))))+(v*((((1728*(a^3))*(J^2))+(d*((((((4512*ξ)*(a^2))*i)*(J^2))+((4080*(a^3))*J))+(d*(((((((-984)*ξ)*(a^2))*d)*i)-((((216*ξ)*(a^2))*i)*J))+(1968*(a^3)))))))+(v*((((((((-2112)*ξ)*(a^2))*i)*(J^2))-((2688*(a^3))*J))+(d*((((((1800*ξ)*(a^2))*d)*i)-((((1896*ξ)*(a^2))*i)*J))-(2016*(a^3)))))+(v*((((((((-2736)*ξ)*(a^2))*d)*i)+((((96*ξ)*(a^2))*i)*J))+((((3408*ξ)*(a^2))*i)*v))-(1632*(a^3))))))))))+(d*(((((1152*ξ)*(a^2))*i)*(J^4))+(d*((((((-3648)*ξ)*(a^2))*i)*(J^3))+(d*(((((((-768)*ξ)*(a^2))*d)*i)*J)+((((3264*ξ)*(a^2))*i)*(J^2)))))))))+(v*((d*((((((432*ξ)*(a^2))*i)*(J^3))-((288*(a^3))*(J^2)))+(d*((((((1176*ξ)*(a^2))*i)*(J^2))+((240*(a^3))*J))+(d*((((((672*ξ)*(a^2))*d)*i)-((((2280*ξ)*(a^2))*i)*J))+(48*(a^3))))))))+(v*((d*(((((((-2112)*ξ)*(a^2))*i)*(J^2))-((240*(a^3))*J))+(d*(((((((-1368)*ξ)*(a^2))*d)*i)+((((3576*ξ)*(a^2))*i)*J))-(144*(a^3))))))+(v*((d*((((((3120*ξ)*(a^2))*d)*i)-((((3168*ξ)*(a^2))*i)*J))-(96*(a^3))))+(v*(((((((-6192)*ξ)*(a^2))*d)*i)+((((7488*ξ)*(a^2))*i)*v))-(2208*(a^3))))))))))))+(T*((d*((((((-72)*ξ)*(a^2))*(J^3))+((a^2)*((a*((((288*i)*(J^2))*p)-((216*i)*(J^2))))-((((144*b)*i)*(J^2))*r))))+(d*(((((180*ξ)*(a^2))*(J^2))+((a^2)*((a*(((((-240)*i)*J)*p)+((180*i)*J)))+((((120*b)*i)*J)*r))))+(d*(((((-108)*ξ)*(a^2))*J)+((a^2)*((a*((((-48)*i)*p)+(36*i)))+(((24*b)*i)*r)))))))))+(v*((d*(((((144*ξ)*(a^2))*(J^2))+((a^2)*((a*((((144*i)*J)*p)-((108*i)*J)))-((((72*b)*i)*J)*r))))+(d*(((((168*ξ)*(a^2))*d)-(((300*ξ)*(a^2))*J))+((a^2)*((a*(((528*i)*p)-(396*i)))-(((264*b)*i)*r)))))))+(v*((d*(((((ξ*a)*d)*((a*(((-120)*p)-162))+((60*b)*r)))+((ξ*a)*((a*(((120*J)*p)+(162*J)))-(((60*b)*J)*r))))+((a^2)*((a*((((-480)*i)*p)+(360*i)))+(((240*b)*i)*r)))))+(v*(((((ξ*a)*d)*((a*((384*p)+108))-((192*b)*r)))+(((ξ*a)*v)*((a*(((-432)*p)-132))+((216*b)*r))))+((a^2)*((a*((((-288)*i)*p)+(120*i)))+(((144*b)*i)*r)))))))))))) := by rfl

def constraints1 (ρ : ℕ → F) := formA1 ρ=0 ∧ formB1 ρ=0 ∧ formC1 ρ=0

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
end
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 420000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {F : Type} [Field F] [CharZero F]
variable {a b l w p q r ξ d D i : F}

theorem high_quiet (na : a≠0) (ni : i≠0) (spec : d=1 ∨ ξ=0)
    (nz : -ξ+2*a*i≠0) (nd : D≠0) (nd1 : D+1≠0) (nd2 : D+2≠0)
    (rows : constraints0 (grid a b l w p q r ξ 0 1 d 0 1 D i)) : False := by
  obtain ⟨hA,hB,_⟩ := rows
  rcases spec with hd|hd
  · subst d
    rw [atB0] at hB
    have t : -288*D*a^2*(-ξ+2*a*i)*(D+1)*(D+2)=0 := by linear_combination hB
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) nd) (pow_ne_zero 2 na)) nz) nd1) nd2 t
  · subst ξ
    rw [atA0] at hA
    have t : -48*D*a^3*i=0 := by linear_combination hA
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nd) (pow_ne_zero 3 na)) ni t

theorem high_fast (na : a≠0) (sq : i^2= -1) (spec : d=1 ∨ ξ=0)
    (nz : ξ+2*a*i≠0)
    (rows : constraints0 (grid a b l w p q r ξ 0 1 d 1 1 D i)) : False := by
  obtain ⟨hA,hB,hC⟩ := rows
  have ni : i≠0 := by intro e;rw [e] at sq;norm_num at sq
  rcases spec with hd|hd
  · subst d
    rw [atB0] at hB
    rw [atC0] at hC
    have t : -96*a^2*(ξ+2*a*i)*(3*D^3+5*D^2-6*D-14)=0 := by linear_combination hB
    have u : 96*a^2*(-ξ*i+2*a)*(D^2-6*D-14)=0 := by linear_combination hC
    have nx : -ξ*i+2*a≠0 := by intro v;apply nz;linear_combination i*v+ξ*sq
    have tb := (mul_eq_zero.mp t).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 na)) nz)
    have tc := (mul_eq_zero.mp u).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 na)) nx)
    have z : (3724:F)=0 := by
      linear_combination (87*D-676)*tb+(-261*D^2+27*D+410)*tc
    norm_num at z
  · subst ξ
    rw [atA0] at hA
    have t : -16*a^3*i*(3*D-1)=0 := by linear_combination hA
    have z := (mul_eq_zero.mp t).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 na)) ni)
    have eq : D=1/3 := by linear_combination z/3
    subst D
    rw [atB0] at hB
    have u : 2944*a^3*i=0 := by linear_combination hB
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 na)) ni u

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
end
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 420000000
set_option maxRecDepth 160000
attribute [local instance] czW1f

variable {F : Type} [Field F] [CharZero F]
variable {a b l w p q r ξ d C i : F}

theorem stationary0 (na : a≠0) (sq : i^2= -1) (spec : d=1 ∨ ξ=0)
    (nz : ξ+2*a*i≠0)
    (rows : constraints0 (grid a b l w p q r ξ 1 1 d 1 C (0) i)) :
    C=0 ∧ l^2-6*i*q=0 := by
  obtain ⟨hA,hB,hC⟩ := rows
  rw [atA0] at hA
  rw [atB0] at hB
  have e0 : (a*((((4*C)*i)*((ξ^2)+(4*(a^2))))+((ξ+((2*a)*i))*((((-6)*i)*q)+(l^2)))))=0 := by
    rcases spec with hd|hd
    · subst d
      linear_combination hA + (((-12)*(a^2))*q)*sq
    · subst ξ
      linear_combination hA + (((-12)*(a^2))*q)*sq
  have e1 : (((1344*C)*(a^2))*(ξ+((2*a)*i)))=0 := by
    rcases spec with hd|hd
    · subst d
      linear_combination hB
    · subst ξ
      linear_combination hB + (((6*(d^2))-(18*d))+12) * hA

  have z : C=0 := by
    by_contra nc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nc) (pow_ne_zero 2 na)) nz e1
  subst C
  simp only [mul_zero,zero_mul,zero_add] at e0
  refine ⟨rfl,?_⟩
  have eq := (mul_eq_zero.mp e0).resolve_left na
  have eq' := (mul_eq_zero.mp eq).resolve_left nz
  linear_combination eq'

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
end
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 420000000
set_option maxRecDepth 160000
attribute [local instance] czW1f

variable {F : Type} [Field F] [CharZero F]
variable {a b l w p q r ξ d C i : F}

theorem stationary1 (na : a≠0) (sq : i^2= -1) (spec : d=1 ∨ ξ=0)
    (nz : ξ+2*a*i≠0)
    (rows : constraints1 (grid a b l w p q r ξ 1 1 d 1 C (-1) i)) :
    False := by
  obtain ⟨hA,hB,hC⟩ := rows
  rw [atA1] at hA
  rw [atB1] at hB
  rw [atC1] at hC
  have e0 : ((((-ξ)*i)+(2*a))*((((((8*C)*a)*i)*(((-ξ)*i)+(4*a)))-(6*(a^2)))+((((-ξ)*i)+(2*a))*(((4*a)*p)-((2*b)*r)))))=0 := by
    rcases spec with hd|hd
    · subst d
      linear_combination hA + ((2*ξ)*(((((((4*ξ)*C)*a)*i)+(((2*ξ)*a)*p))-((ξ*b)*r))-((24*C)*(a^2))))*sq
    · subst ξ
      linear_combination hA
  have e1 : ((((-12)*a)*(((-ξ)*i)+(2*a)))*(((((((-48)*C)*a)*i)+((8*a)*p))+a)-((4*b)*r)))=0 := by
    rcases spec with hd|hd
    · subst d
      linear_combination hB + ((((-576)*ξ)*C)*(a^2))*sq
    · subst ξ
      linear_combination hB + (((6*(d^2))-(18*d))+12) * hA
  have e2 : ((((-12)*a)*(((-ξ)*i)+(2*a)))*(((56*C)*a)+(i*((((4*a)*p)+a)-((2*b)*r)))))=0 := by
    rcases spec with hd|hd
    · subst d
      linear_combination hC + (((12*ξ)*a)*((((4*a)*p)+a)-((2*b)*r)))*sq
    · subst ξ
      linear_combination hC + ((3*i)*((((d^3)-(6*(d^2)))+d)+4)) * hA + (((((-192)*C)*(a^3))*(d-1))*(((d^2)-(5*d))-4))*sq

  have nn : -ξ*i+2*a≠0 := by
    intro v
    apply nz
    linear_combination i*v+ξ*sq
  have r0 := (mul_eq_zero.mp e0).resolve_left nn
  have r1 := (mul_eq_zero.mp e1).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) na) nn)
  have r2 := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) na) nn)
  have r3 : 8*(4*a*p-2*b*r)+a=0 := by
    linear_combination 7*r1+6*i*r2-6*(4*a*p-2*b*r+a)*sq
  have r4 : 69*a^2=0 := by
    linear_combination -12*r0-2*(4*a-ξ*i)*r1+(5*a-2*ξ*i)*r3
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 na) r4

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
end
