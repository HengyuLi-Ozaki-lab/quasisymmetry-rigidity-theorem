import Assembly52

/-! The two homogeneous charts use one integer polynomial.
The identification with the Frenet contraction is a separate obligation. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option maxHeartbeats 4200000
set_option maxRecDepth 5500

noncomputable def shortG {F : Type} [CommRing F] (a b l k j u v w e r i q : F) : F :=
    -170*a*e^4*j^2*k^4 +
    359*a*e^3*j^2*k^4*r -
    160*a*e^2*j^2*k^4*r^2 -
    69*a*e^2*i*j^2*k^4 +
    6*a*e*j^2*k^4*r^3 +
    27*a*e*i*j^2*k^4*r +
    7*a*e*j^2*k^4*q -
    250*a*e^4 +
    292*a*e^3*r +
    40*a*e^2*r^2 -
    75*a*e^2*i -
    24*a*e*r^3 -
    24*a*e*i*r +
    11*a*e*q +
    3*a*q*r +
    3*a*i^2 -
    150*b*e^4*k^4 +
    318*b*e^3*k^4*r -
    144*b*e^2*k^4*r^2 -
    60*b*e^2*i*k^4 +
    6*b*e*k^4*r^3 +
    24*b*e*i*k^4*r +
    6*b*e*k^4*q -
    60*e^4*k^2*l +
    123*e^3*k^2*l*r -
    48*e^2*k^2*l*r^2 -
    27*e^2*i*k^2*l +
    9*e*i*k^2*l*r +
    3*e*k^2*l*q -
    150*e^4*k^4*u +
    318*e^3*k^4*r*u -
    144*e^2*k^4*r^2*u -
    60*e^2*i*k^4*u +
    6*e*k^4*r^3*u +
    24*e*i*k^4*r*u +
    6*e*k^4*q*u -
    90*e^4*k^4*v +
    204*e^3*k^4*r*v -
    90*e^2*k^4*r^2*v -
    48*e^2*i*k^4*v +
    18*e*i*k^4*r*v +
    6*e*k^4*q*v +
    15*e^3*k^4*w -
    21*e^2*k^4*r*w +
    3*e*k^4*r^2*w +
    3*e*i*k^4*w

theorem short_map {S F : Type} [CommRing S] [CommRing F] (f : S →+* F)
    (a b l k j u v w e r i q : S) :
    f (shortG a b l k j u v w e r i q) =
      shortG (f a) (f b) (f l) (f k) (f j) (f u) (f v) (f w) (f e) (f r) (f i) (f q) := by
  simp only [shortG,map_add,map_mul,map_pow,map_neg,map_sub,map_ofNat]

theorem short_value {F : Type} [Field F] (a b l k j u v w : F) {e r i q : F}
    (rp : RowP e r i) (rd : RowDP e r i q) :
    shortG a b l k j u v w e r i q =
      3*a*(4*r^4 - 17*e*r^3 + 27*e^2*r^2 + 3*e^3*r - 25*e^4) := by
  obtain ⟨si,sq⟩ := solve_low rp rd
  rw [si,sq]
  unfold shortG
  ring

end QSR.Integration.Ord.AxisField.Lower
