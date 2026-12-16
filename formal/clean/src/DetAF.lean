import HigherAF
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
namespace LastAF
open FaceZ





variable {F : Type} [Field F]
  {cc w A Bv C L u0 u1 u2 v0 v1 v2 p0 p1 p2 : F}

noncomputable def minor {F : Type} [Field F] (cc w : F) :=
  -841*cc^3*w - 1242*cc^2*w^3 + 987*cc*w^5 - 328*w^7

noncomputable def obstruction {F : Type} [Field F] (cc w u0 u1 u2 v0 v1 v2 p0 p1 p2 : F) :=
  -378450*cc^5*(15*cc*p2 + 17*p0 - 225*u0 + 630*v0)+
  (300*cc^4*(-33375*cc*p2 - 529830*cc*u2 + 1551645*cc*v2 + 70664*p0 + 588930*u0 + 1007715*v0))*w^2+
  (-975*cc^4*(28337*p1 + 66357*u1 - 1167228*v1))*w^3+
  (150*cc^3*(-307683*cc*p2 - 3751041*cc*u2 + 18421734*cc*v2 + 264703*p0 + 1161989*u0 + 3256354*v0))*w^4+
  (-375*cc^3*(146437*p1 + 405817*u1 - 4962508*v1))*w^5+
  (-300*cc^2*(248943*cc*p2 + 2279402*cc*u2 - 12882293*cc*v2 + 73806*p0 - 63396*u0 + 177039*v0))*w^6+
  (-225*cc^2*(122417*p1 + 478437*u1 - 1782348*v1))*w^7+
  (-150*cc*(113460*cc*p2 + 1325763*cc*u2 - 4973922*cc*v2 + 267368*p0 + 613404*u0 - 3072456*v0))*w^8+
  (-75*cc*(62639*p1 + 219579*u1 - 1340916*v1))*w^9+
  (3000*(2466*cc*p2 + 29373*cc*u2 - 116367*cc*v2 + 1640*p0 - 4100*u0 - 47560*v0))*w^10+
  (24600*(259*p1 + 799*u1 - 7396*v1))*w^11+
  (393600*(6*p2 + 58*u2 - 337*v2))*w^12

theorem projected
    (e0 : line0 cc w A Bv C L p0 p1 p2=0)
    (e1 : line1 cc w A Bv C L u0 u1 u2 v0 v1 v2 p0 p1 p2=0)
    (e2 : line2 cc w A Bv C L u0 u1 u2 v0 v1 v2 p0 p1 p2=0)
    (e3 : line3 cc w A Bv C L u0 u1 u2 v0 v1 v2 p0 p1 p2=0) :
    obstruction cc w u0 u1 u2 v0 v1 v2 p0 p1 p2*L=0 := by
  unfold line0 at e0
  unfold line1 at e1
  unfold line2 at e2
  unfold line3 at e3
  unfold obstruction
  linear_combination (-4541400*cc^5 + 30591900*cc^4*w^2 + 72274500*cc^3*w^4 + 3688200*cc^2*w^6 - 52030800*cc*w^8 - 2361600*w^10)*e0 +
    (-302760*cc^4*w + 1713045*cc^3*w^3 + 3139110*cc^2*w^5 - 384075*cc*w^7 - 1687560*w^9)*e1 +
    (-12615*cc^4 - 112237*cc^3*w^2 - 46449*cc^2*w^4 + 90909*cc*w^6 - 51496*w^8)*e2 +
    (-841*cc^3*w - 1242*cc^2*w^3 + 987*cc*w^5 - 328*w^7)*e3

theorem compressed [CharZero F] (nm : minor cc w≠0) (lz : L=0)
    (e0 : line0 cc w A Bv C L p0 p1 p2=0)
    (e1 : line1 cc w A Bv C L u0 u1 u2 v0 v1 v2 p0 p1 p2=0)
    (e2 : line2 cc w A Bv C L u0 u1 u2 v0 v1 v2 p0 p1 p2=0) :
    A=0 ∧ Bv=0 ∧ C=0 := by
  subst L
  unfold line0 at e0
  unfold line1 at e1
  unfold line2 at e2
  simp only [mul_zero,add_zero] at e0 e1 e2
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (show (8100:F) ≠ 0 by norm_num) nm)
    unfold minor
    linear_combination (118800*cc^3 - 585630*cc^2*w^2 - 1182030*cc*w^4 - 682440*w^6)*e0 +     (63150*cc^2*w + 51453*cc*w^3 - 102499*w^5)*e1 +     (330*cc^2 + 1419*cc*w^2 - 1297*w^4)*e2
  · apply mul_left_cancel₀ (mul_ne_zero (show (16200:F) ≠ 0 by norm_num) nm)
    unfold minor
    linear_combination (91800*cc^3 + 2964060*cc^2*w^2 + 4931880*cc*w^4 - 243840*w^6)*e0 +     (28155*cc^2*w + 150309*cc*w^3 + 127696*w^5)*e1 +     (255*cc^2 + 237*cc*w^2 + 1888*w^4)*e2
  · apply mul_left_cancel₀ (mul_ne_zero (show (900:F) ≠ 0 by norm_num) nm)
    unfold minor
    linear_combination (362250*cc^2*w + 646170*cc*w^3 + 7080*w^5)*e0 +     (14325*cc*w^2 + 20563*w^4)*e1 +     (-45*cc*w + 289*w^3)*e2

end LastAF
end QSR.Integration.Ord.AxisField.Lower
