import JointCases148
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option maxHeartbeats 180000000
set_option maxRecDepth 160000
variable {F : Type} [Field F] [CharZero F]
variable {R y b : F}

theorem nonzeroPW0j (pr : PosIW1i R) (py : PosIW1i y)
    (face : let z := b+y
            let a := R+y+2*1
            z^2*(3*b*z-2*b^2+10*b*a+2*b*1+4*(a+R)*a+4*a^2-8*a*1)=0) : b≠0 := by
  rintro rfl
  obtain ⟨u,hu,rfl⟩ := pr
  obtain ⟨v,hv,rfl⟩ := py
  have p : (v^2*4*(u+v+2)*(3*u+2*v+2):ℚ)≠0 := by positivity
  have eq : ((v^2*4*(u+v+2)*(3*u+2*v+2):ℚ): F)≠0 := Rat.cast_ne_zero.mpr p
  push_cast at eq
  apply eq
  dsimp only at face
  linear_combination face

theorem residueHW0j (pr : PosIW1i R) (nb : b≠0) (h : 6*b*(b+R)^3*(13*R+18*R+26*1)=0) :
    b= -R := by
  obtain ⟨u,hu,rfl⟩ := pr
  have p : (13*u+18*u+26*1:ℚ)≠0 := by positivity
  have eq : ((13*u+18*u+26*1:ℚ): F)≠0 := Rat.cast_ne_zero.mpr p
  push_cast at eq
  by_contra bad
  have nz : b+(u:F)≠0 := by intro z;exact bad (eq_neg_of_add_eq_zero_left z)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nb) (pow_ne_zero _ nz)) eq h

end QSR.Integration.Ord.AxisField.Lower
