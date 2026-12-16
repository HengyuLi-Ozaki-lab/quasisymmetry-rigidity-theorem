import ProjectG2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def quadG2k {F : Type} [CommRing F] (p r X Y B dx dy : F) : F :=
  4*B*X - 48*X*Y^2*r - 192*X*Y*p - 448*X*Y - 48*X*dy - 24*Y^3*p*r - 208*Y^3*r - 120*Y^2*p^2 - 984*Y^2*p - 760*Y^2 - 24*Y*dx - 72*Y*dy*p - 624*Y*dy

noncomputable def shiftG2k {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J : F) : F :=
  s*t^2*(8*coefficientG2k a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))-(-16*a^2*s*t)*z*(488*A*p^4 + 456*A*p^3 - 9504*A*p^2 - 11488*A*p + 10880*A + 48*J*p^3 - 96*J*p^2 - 384*J*p + 60*p^3*w + 18*p^2*t - 740*p^2*w - 8*p*t + 1020*p*w - 236*t))

theorem splitG2k (E a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J : K) :
    s*t^2*stepG2k a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy =
      s*t^2*((-16*a^2*s*t)*z)*(rowG2k p t w A J X Y B E dx dy ddy+r*quadG2k p r X Y B dx dy)+
      E*shiftG2k a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J := by
  unfold stepG2k leadingG2k rowG2k quadG2k shiftG2k
  ring

theorem vanShiftG2k {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z X Y B dx dy ddy A J : F)
    (sq : s^2+4*a^2=0) (eq : s*t-4*(p+2)*z=0) (hA : A*t^2-s=0) (hJ : J*s-a*(3*lam-r5)=0) :
    shiftG2k a b lam w t r5 r6 r7 r8 p s z 0 X Y B dx dy ddy A J=0 := by
  unfold shiftG2k coefficientG2k
  simp only [f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k]
  linear_combination (7808*a^2*p^4*s^2*t*z + 7296*a^2*p^3*s^2*t*z - 152064*a^2*p^2*s^2*t*z - 183808*a^2*p*s^2*t*z + 174080*a^2*s^2*t*z)*hA + (768*a^2*p^3*s*t^3*z - 1536*a^2*p^2*s*t^3*z - 6144*a^2*p*s*t^3*z)*hJ + (1952*a^2*p^3*s^2*t^2 - 2080*a^2*p^2*s^2*t^2 + 480*a^2*p^2*s*t^4*w - 240*a^2*p*r6*s*t^5 - 33856*a^2*p*s^2*t^2 + 576*a^2*p*s*t^5 - 6560*a^2*p*s*t^4*w + 21760*a^2*s^2*t^2 + 288*a^2*s*t^5 + 4128*a^2*s*t^4*w + 144*a*b*p*r8*s*t^5 + 672*a*lam*p^3*s*t^3*z - 168*a*lam*p^2*s^2*t^4 - 384*a*lam*p^2*s*t^3*z + 432*a*lam*p*s^2*t^4 + 96*a*lam*p*s*t^5*w^2 - 3456*a*lam*p*s*t^3*z - 192*a*p^3*r5*s*t^3*z + 48*a*p^2*r5*s^2*t^4 + 384*a*p^2*r5*s*t^3*z - 192*a*p*r5*s^2*t^4 + 1536*a*p*r5*s*t^3*z + 264*a*p*r7*s*t^5*w + 1952*p^4*s^3*t*z - 488*p^3*s^4*t^2 + 1824*p^3*s^3*t*z + 480*p^3*s^2*t^3*w*z - 384*p^3*s*t^3*z^2 - 240*p^2*r6*s^2*t^4*z + 520*p^2*s^4*t^2 - 120*p^2*s^3*t^4*w - 38016*p^2*s^3*t*z + 672*p^2*s^2*t^4*z - 5600*p^2*s^2*t^3*w*z + 1856*p^2*s*t^3*z^2 + 60*p*r6*s^3*t^5 - 480*p*r6*s^2*t^4*z + 8464*p*s^4*t^2 - 144*p*s^3*t^5 + 1640*p*s^3*t^4*w - 45952*p*s^3*t*z + 784*p*s^2*t^4*z - 8992*p*s^2*t^3*w*z + 8256*p*s*t^3*z^2 - 5440*s^4*t^2 - 72*s^3*t^5 - 1032*s^3*t^4*w + 43520*s^3*t*z - 176*s^2*t^4*z + 8256*s^2*t^3*w*z + 6016*s*t^3*z^2)*sq + (-144*a*b*p*r8*s^2*t^4 + 168*a*lam*p^2*s^3*t^3 - 432*a*lam*p*s^3*t^3 - 96*a*lam*p*s^2*t^4*w^2 - 48*a*p^2*r5*s^3*t^3 + 192*a*p*r5*s^3*t^3 - 264*a*p*r7*s^2*t^4*w + 488*p^3*s^5*t - 520*p^2*s^5*t + 120*p^2*s^4*t^3*w - 96*p^2*s^3*t^3*z - 60*p*r6*s^4*t^4 - 8464*p*s^5*t + 144*p*s^4*t^4 - 1640*p*s^4*t^3*w + 656*p*s^3*t^3*z + 5440*s^5*t + 72*s^4*t^4 + 1032*s^4*t^3*w + 752*s^3*t^3*z)*eq

theorem mapShiftG2k {F G : Type} [CommRing F] [CommRing G] (f : F →+* G) (a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J : F) :
    f (shiftG2k a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J)=shiftG2k (f a) (f b) (f lam) (f w) (f t) (f r5) (f r6) (f r7) (f r8) (f p) (f s) (f z) (f r) (f X) (f Y) (f B) (f dx) (f dy) (f ddy) (f A) (f J) := by
  simp only [shiftG2k,coefficientG2k,f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one]

theorem divShiftG2k {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J : F)
    (sq : s^2+4*a^2=0) (eq : s*t-(4*(p+2)+r*B)*z=0) (hA : A*t^2-s=0) (hJ : J*s-a*(3*lam-r5)=0) :
    r ∣ shiftG2k a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J := by
  let f := Ideal.Quotient.mk (Ideal.span ({r} : Set F))
  have z0 : f r=0 := Ideal.Quotient.mk_singleton_self r
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f _=0
  rw [mapShiftG2k,z0]
  apply vanShiftG2k
  · simpa only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one] using congrArg f sq
  · simpa only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one,z0,zero_mul,add_zero] using congrArg f eq
  · simpa only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one] using congrArg f hA
  · simpa only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one] using congrArg f hJ

end QSR.Integration.Ord.AxisField.Lower
