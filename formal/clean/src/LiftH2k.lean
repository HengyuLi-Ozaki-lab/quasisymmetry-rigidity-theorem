import ProjectH2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def quadH2k {F : Type} [CommRing F] (p r X Y B dx dy : F) : F :=
  8*B*X + 32*Y^3*r + 128*Y^2*p + 256*Y^2 + 96*Y*dy

noncomputable def shiftH2k {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J : F) : F :=
  s*t^2*(8*coefficientH2k a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))-(-6*a^2*t)*z*(-32*A*p^4 + 384*A*p^2 + 512*A*p + 240*p^2*w - 16*p*t - 64*t))

theorem splitH2k (E a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J : K) :
    s*t^2*stepH2k a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy =
      s*t^2*((-6*a^2*t)*z)*(rowH2k p t w A J X Y B E dx dy ddy+r*quadH2k p r X Y B dx dy)+
      E*shiftH2k a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J := by
  unfold stepH2k leadingH2k rowH2k quadH2k shiftH2k
  ring

theorem vanShiftH2k {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z X Y B dx dy ddy A J : F)
    (sq : s^2+4*a^2=0) (eq : s*t-4*(p+2)*z=0) (hA : A*t^2-s=0) (hJ : J*s-a*(3*lam-r5)=0) :
    shiftH2k a b lam w t r5 r6 r7 r8 p s z 0 X Y B dx dy ddy A J=0 := by
  unfold shiftH2k coefficientH2k
  simp only [f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k]
  linear_combination (-192*a^2*p^4*s*t*z + 2304*a^2*p^2*s*t*z + 3072*a^2*p*s*t*z)*hA + (0)*hJ + (-48*a^2*p^3*s*t^2 + 96*a^2*p^2*s*t^2 + 384*a^2*p*s*t^2 - 48*p^4*s^2*t*z + 12*p^3*s^3*t^2 - 24*p^2*s^3*t^2 + 576*p^2*s^2*t*z + 240*p^2*s*t^3*w*z - 96*p*s^3*t^2 - 60*p*s^2*t^4*w + 768*p*s^2*t*z + 1152*p*s*t^3*w*z - 168*s^2*t^4*w + 1344*s*t^3*w*z)*sq + (-12*p^3*s^4*t + 24*p^2*s^4*t + 96*p*s^4*t + 60*p*s^3*t^3*w + 168*s^3*t^3*w)*eq

theorem mapShiftH2k {F G : Type} [CommRing F] [CommRing G] (f : F →+* G) (a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J : F) :
    f (shiftH2k a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J)=shiftH2k (f a) (f b) (f lam) (f w) (f t) (f r5) (f r6) (f r7) (f r8) (f p) (f s) (f z) (f r) (f X) (f Y) (f B) (f dx) (f dy) (f ddy) (f A) (f J) := by
  simp only [shiftH2k,coefficientH2k,f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one]

theorem divShiftH2k {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J : F)
    (sq : s^2+4*a^2=0) (eq : s*t-(4*(p+2)+r*B)*z=0) (hA : A*t^2-s=0) (hJ : J*s-a*(3*lam-r5)=0) :
    r ∣ shiftH2k a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J := by
  let f := Ideal.Quotient.mk (Ideal.span ({r} : Set F))
  have z0 : f r=0 := Ideal.Quotient.mk_singleton_self r
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f _=0
  rw [mapShiftH2k,z0]
  apply vanShiftH2k
  · simpa only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one] using congrArg f sq
  · simpa only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one,z0,zero_mul,add_zero] using congrArg f eq
  · simpa only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one] using congrArg f hA
  · simpa only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one] using congrArg f hJ

end QSR.Integration.Ord.AxisField.Lower
