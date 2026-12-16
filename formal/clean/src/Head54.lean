import Assembly53
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000

noncomputable def rawHead {F : Type} [Field F] (a b l k j u x y z p v w : F) : F :=
    (-250)*a*x^6 +
    (292)*a*x^4*y +
    (40)*a*x^2*y^2 +
    (-24)*a*y^3 +
    (-75)*a*x^3*z +
    (-24)*a*x*y*z +
    (318)*k^4*b*x^4*y +
    (-144)*k^4*b*x^2*y^2 +
    (-60)*k^4*b*x^3*z +
    (6)*k^4*b*y^3 +
    (24)*k^4*b*x*y*z +
    (359)*k^4*j^2*a*x^4*y +
    (-160)*k^4*j^2*a*x^2*y^2 +
    (-69)*k^4*j^2*a*x^3*z +
    (6)*k^4*j^2*a*y^3 +
    (27)*k^4*j^2*a*x*y*z +
    (318)*k^4*u*x^4*y +
    (-144)*k^4*u*x^2*y^2 +
    (-60)*k^4*u*x^3*z +
    (204)*k^4*x^3*y*v +
    (6)*k^4*u*y^3 +
    (24)*k^4*u*x*y*z +
    (-90)*k^4*x*y^2*v +
    (123)*k^2*l*x^4*y +
    (-48)*k^2*l*x^2*y^2 +
    (-27)*k^2*l*x^3*z +
    (9)*k^2*l*x*y*z +
    (-60)*k^2*l*x^6 +
    (-150)*k^4*b*x^6 +
    (-150)*k^4*u*x^6 +
    (-90)*k^4*x^5*v +
    (15)*k^4*x^4*w +
    (-170)*k^4*j^2*a*x^6 +
    (-48)*k^4*x^2*z*v +
    (-21)*k^4*x^2*y*w +
    (18)*k^4*y*z*v +
    (3)*k^4*y^2*w +
    (11)*a*x^2*p +
    (3)*k^2*l*x^2*p +
    (6)*k^4*b*x^2*p +
    (6)*k^4*u*x^2*p +
    (6)*k^4*x*p*v +
    (3)*k^4*x*z*w +
    (7)*k^4*j^2*a*x^2*p +
    (3)*a*y*p +
    (3)*a*z^2

theorem head_scaled {F : Type} [Field F] (a b l k j u x y z p v w e : F) (hx : x ≠ 0) :
    (x⁻¹)^6*e^4*rawHead a b l k j u x y z p v w =
      shortG a b l k j u (x⁻¹*v) ((x⁻¹)^2*e*w) e
        ((x⁻¹)^2*e*y) ((x⁻¹)^3*e^2*z) ((x⁻¹)^4*e^3*p) := by
  have homogeneous (t : F) :
      t^6 * e^4 * rawHead a b l k j u x y z p v w =
        e^4 * rawHead a b l k j u (t*x) (t^2*y) (t^3*z) (t^4*p) (t*v) (t^2*w) := by
    unfold rawHead
    ring
  rw [homogeneous, inv_mul_cancel₀ hx]
  unfold rawHead shortG
  ring

end QSR.Integration.Ord.AxisField.Lower
