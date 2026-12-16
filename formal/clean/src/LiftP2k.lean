import ProjectP2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def quadP2k {F : Type} [CommRing F] (p r X Y B dx dy : F) : F :=
  32*Y^2

noncomputable def shiftP2k {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J : F) : F :=
  s*t^2*(8*coefficientP2k a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))-(s*t)*z*(32*A*p^3 - 256*A*p^2 - 384*A*p + 512*A - 80*p*w + 16*t))

theorem splitP2k (E a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J : K) :
    s*t^2*stepP2k a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy =
      s*t^2*((s*t)*z)*(rowP2k p t w A J X Y B E dx dy ddy+r*quadP2k p r X Y B dx dy)+
      E*shiftP2k a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J := by
  unfold stepP2k leadingP2k rowP2k quadP2k shiftP2k
  ring

theorem vanShiftP2k {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z X Y B dx dy ddy A J : F)
    (sq : s^2+4*a^2=0) (eq : s*t-4*(p+2)*z=0) (hA : A*t^2-s=0) (hJ : J*s-a*(3*lam-r5)=0) :
    shiftP2k a b lam w t r5 r6 r7 r8 p s z 0 X Y B dx dy ddy A J=0 := by
  unfold shiftP2k coefficientP2k
  simp only [f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k]
  linear_combination (-32*p^3*s^2*t*z + 256*p^2*s^2*t*z + 384*p*s^2*t*z - 512*s^2*t*z)*hA + (0)*hJ + (-8*p^2*s^2*t^2 + 80*p*s^2*t^2 - 64*s^2*t^2 + 24*s*t^4*w)*sq + (8*p^2*s^3*t - 80*p*s^3*t + 64*s^3*t - 24*s^2*t^3*w - 16*s*t^3*z)*eq

theorem mapShiftP2k {F G : Type} [CommRing F] [CommRing G] (f : F →+* G) (a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J : F) :
    f (shiftP2k a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J)=shiftP2k (f a) (f b) (f lam) (f w) (f t) (f r5) (f r6) (f r7) (f r8) (f p) (f s) (f z) (f r) (f X) (f Y) (f B) (f dx) (f dy) (f ddy) (f A) (f J) := by
  simp only [shiftP2k,coefficientP2k,f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one]

theorem divShiftP2k {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J : F)
    (sq : s^2+4*a^2=0) (eq : s*t-(4*(p+2)+r*B)*z=0) (hA : A*t^2-s=0) (hJ : J*s-a*(3*lam-r5)=0) :
    r ∣ shiftP2k a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J := by
  let f := Ideal.Quotient.mk (Ideal.span ({r} : Set F))
  have z0 : f r=0 := Ideal.Quotient.mk_singleton_self r
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f _=0
  rw [mapShiftP2k,z0]
  apply vanShiftP2k
  · simpa only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one] using congrArg f sq
  · simpa only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one,z0,zero_mul,add_zero] using congrArg f eq
  · simpa only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one] using congrArg f hA
  · simpa only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one] using congrArg f hJ

end QSR.Integration.Ord.AxisField.Lower
