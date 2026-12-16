import ShapeTK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTK
open FaceZ





variable {F : Type} [Field F] [CharZero F]
noncomputable def coef (a b l K0 p q r m0 m2 f0 f2 R Z E : F) := 316*E*R*a^2 + 688*E*a^2 + 18*K0*R*a^2*b + 1162*R^3*Z^2*a^2 + 2727*R^2*Z^2*a^2 + 1832*R*Z^2*a^2 - 12*R*a^2*b^2*l^2 - 12*R*a^2*b*l*p + 42*R*a^2*b*l + 72*R*a^2*f0 - 192*R*a^2*m0 - 144*R*a^2*p + 36*R*a^2 + 48*R*a*b^2*l*r - 24*R*a*b*f2 + 48*R*a*b*m2 + 30*R*a*b*q^2 + 24*R*a*b*r - 24*R*b^2*r^2 + 392*Z^2*a^2 - 12*a^2
noncomputable def first (a b l p r R Z E : F) := 8*E*R^2*a + 32*E*R*a + 40*R^3*Z^2*a + 80*R^2*Z^2*a - R^2*a*b*l + 4*R^2*a*p + 4*R^2*a - 2*R^2*b*r + 40*R*Z^2*a + 8*R*a
noncomputable def reduced (R Z E : F) := 3216*E^2*R^3 + 10080*E^2*R^2 + 7680*E^2*R - 91968*E*R^5*Z^2 - 149088*E*R^4*Z^2 - 19440*E*R^3*Z^2 - 5952*E*R^3 + 55488*E*R^2*Z^2 - 19584*E*R^2 + 29376*E*R*Z^2 - 21840*E*R + 7680*E*Z^2 - 8448*E - 138240*R^7*Z^4 - 272704*R^6*Z^4 - 150320*R^5*Z^4 - 6720*R^5*Z^2 - 117568*R^4*Z^4 - 23136*R^4*Z^2 - 199472*R^3*Z^4 - 34848*R^3*Z^2 + 48*R^3 - 113440*R^2*Z^4 - 26976*R^2*Z^2 + 288*R^2 - 15680*R*Z^4 - 10080*R*Z^2 + 432*R - 1536*Z^2 + 192
noncomputable def lifts (a b l K0 p q r m0 m2 f0 f2 R Z T : F) (i : ℕ) :=
  (entry i).read (chart a b l K0 p q r m0 m2 f0 f2 R Z T)

omit [CharZero F] in
theorem decode (a b l K0 p q r m0 m2 f0 f2 R Z T : F) :
    target.read (chart a b l K0 p q r m0 m2 f0 f2 R Z T) =
      first a b l p r R Z (T^2)*coef a b l K0 p q r m0 m2 f0 f2 R Z (T^2)+a^3*reduced R Z (T^2) := by
  have v : target.read (chart a b l K0 p q r m0 m2 f0 f2 R Z T) = ((((((4:ℕ):F)*(a*(R^2)))+(((8:ℕ):F)*(R*a)))+((((-((2:ℕ):F))*b)*(r*(R^2)))+(((((4:ℕ):F)*a)*(p*(R^2)))+((((8:ℕ):F)*a)*((R^2)*(T^2))))))+((((((32:ℕ):F)*R)*(a*(T^2)))+((((40:ℕ):F)*R)*(a*(Z^2))))+(((((40:ℕ):F)*a)*((R^3)*(Z^2)))+(((((80:ℕ):F)*a)*((R^2)*(Z^2)))+(((-((1:ℕ):F))*a)*(b*(l*(R^2)))))))) * ((((((-((12:ℕ):F))*(a^2))+(((36:ℕ):F)*(R*(a^2))))+((((392:ℕ):F)*((Z^2)*(a^2)))+((((688:ℕ):F)*((T^2)*(a^2)))+(((-((192:ℕ):F))*R)*(m0*(a^2))))))+(((((-((144:ℕ):F))*R)*(p*(a^2)))+(((-((24:ℕ):F))*R)*((b^2)*(r^2))))+(((((72:ℕ):F)*R)*(f0*(a^2)))+(((((316:ℕ):F)*R)*((T^2)*(a^2)))+((((1162:ℕ):F)*(R^3))*((Z^2)*(a^2)))))))+(((((((1832:ℕ):F)*R)*((Z^2)*(a^2)))+((((2727:ℕ):F)*(R^2))*((Z^2)*(a^2))))+((((-((24:ℕ):F))*R)*(a*(b*f2)))+((((-((12:ℕ):F))*R)*((a^2)*((b^2)*(l^2))))+((((18:ℕ):F)*K0)*(R*(b*(a^2)))))))+((((((24:ℕ):F)*R)*(a*(b*r)))+(((((30:ℕ):F)*R)*(a*(b*(q^2))))+((((42:ℕ):F)*R)*(b*(l*(a^2))))))+(((((48:ℕ):F)*R)*(a*(b*m2)))+((((-((12:ℕ):F))*(R*b))*(l*(p*(a^2))))+((((48:ℕ):F)*(R*a))*(l*(r*(b^2))))))))) +
      a^3 * ((((((192:ℕ):F)+(((-((8448:ℕ):F))*(T^2))+((-((1536:ℕ):F))*(Z^2))))+(((((48:ℕ):F)*(R^3))+(((288:ℕ):F)*(R^2)))+((((432:ℕ):F)*R)+((-((272704:ℕ):F))*((R^6)*(Z^4))))))+(((((-((199472:ℕ):F))*((R^3)*(Z^4)))+((-((150320:ℕ):F))*((R^5)*(Z^4))))+(((-((138240:ℕ):F))*((R^7)*(Z^4)))+((-((117568:ℕ):F))*((R^4)*(Z^4)))))+((((-((113440:ℕ):F))*((R^2)*(Z^4)))+((-((34848:ℕ):F))*((R^3)*(Z^2))))+(((-((26976:ℕ):F))*((R^2)*(Z^2)))+((-((23136:ℕ):F))*((R^4)*(Z^2)))))))+(((((-((21840:ℕ):F))*(R*(T^2)))+(((-((19584:ℕ):F))*((R^2)*(T^2)))+((-((15680:ℕ):F))*(R*(Z^4)))))+((((-((10080:ℕ):F))*(R*(Z^2)))+((-((6720:ℕ):F))*((R^5)*(Z^2))))+(((-((5952:ℕ):F))*((R^3)*(T^2)))+(((3216:ℕ):F)*((R^3)*(T^4))))))+((((((7680:ℕ):F)*(R*(T^4)))+(((7680:ℕ):F)*((T^2)*(Z^2))))+((((10080:ℕ):F)*((R^2)*(T^4)))+(((-((149088:ℕ):F))*(R^4))*((T^2)*(Z^2)))))+(((((-((91968:ℕ):F))*(R^5))*((T^2)*(Z^2)))+(((-((19440:ℕ):F))*(R^3))*((T^2)*(Z^2))))+(((((29376:ℕ):F)*R)*((T^2)*(Z^2)))+((((55488:ℕ):F)*(R^2))*((T^2)*(Z^2)))))))) := rfl
  rw [v]
  unfold coef first reduced
  push_cast
  ring

theorem slice {a b l K0 p q r m0 m2 f0 f2 R Z T X : F}
    (na : a≠0) (hx : a*X-4*a*p+2*b*r+a*b*l=0)
    (pr : CommonTD.first R Z (T^2) X=0)
    (zero : head.read (lifts a b l K0 p q r m0 m2 f0 f2 R Z T)=0) : reduced R Z (T^2)=0 := by
  have h0 : first a b l p r R Z (T^2)=0 := by
    unfold first
    unfold CommonTD.first at pr
    linear_combination a*pr-R^2*hx
  have z := expr_equal68 (chart a b l K0 p q r m0 m2 f0 f2 R Z T) entry head target certificate
  change head.read (lifts a b l K0 p q r m0 m2 f0 f2 R Z T) = _ at z
  rw [z,decode,h0,zero_mul,zero_add] at zero
  exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero 3 na)

end CommonTK
end QSR.Integration.Ord.AxisField.Lower
