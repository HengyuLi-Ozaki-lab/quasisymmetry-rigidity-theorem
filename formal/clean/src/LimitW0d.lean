import AssemblyW0c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

variable {O : ValuationSubring K} {w u v z k : K} {l k₀ : ResidueField O}

theorem tailSmall0d {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : K}
    (m0 : c0 ∈ O) (m1 : c1 ∈ O) (m2 : c2 ∈ O) (m3 : c3 ∈ O) (m4 : c4 ∈ O) (m5 : c5 ∈ O) (m6 : c6 ∈ O) (m7 : c7 ∈ O) (m8 : c8 ∈ O) (m9 : c9 ∈ O)
    (nw : w ≠ 0) (nu : u ≠ 0) (sw : Reduces O w⁻¹ 0) (su : Reduces O u⁻¹ 0)
    (q : Reduces O (u/w^2) 0) (rv : Reduces O (v/(w*u)) (-l))
    (rz : Reduces O (z/(w^2*u)) (l*(l+1))) :
    Reduces O ((c0*w^2*u + c1*w^2 + c2*w*u + c3*w*v + c4*w + c5*u^3 + c6*u^2 + c7*u + c8*z + c9)/(w^2*u^2)) 0 := by
  have mul {a b : K} (ma : a ∈ O) (rb : Reduces O b 0) : Reduces O (a*b) 0 := by
    simpa only [mul_zero] using (Reduces.self (⟨_,ma⟩ : O)).mul rb
  have t0 : Reduces O ((c0*w^2*u)/(w^2*u^2)) 0 := by
    have p := su
    convert mul m0 p using 1
    field_simp [nw,nu] <;> ring <;> exact Or.inl trivial
  have t1 : Reduces O ((c1*w^2)/(w^2*u^2)) 0 := by
    have p := (su.pow 2)
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul] at p
    convert mul m1 p using 1
    field_simp [nw,nu] <;> ring <;> exact Or.inl trivial
  have t2 : Reduces O ((c2*w*u)/(w^2*u^2)) 0 := by
    have p := (sw.mul su)
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul] at p
    convert mul m2 p using 1
    field_simp [nw,nu] <;> ring <;> exact Or.inl trivial
  have t3 : Reduces O ((c3*w*v)/(w^2*u^2)) 0 := by
    have p := (rv.mul su)
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul] at p
    convert mul m3 p using 1
    field_simp [nw,nu] <;> ring <;> exact Or.inl trivial
  have t4 : Reduces O ((c4*w)/(w^2*u^2)) 0 := by
    have p := (sw.mul (su.pow 2))
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul] at p
    convert mul m4 p using 1
    field_simp [nw,nu] <;> ring <;> exact Or.inl trivial
  have t5 : Reduces O ((c5*u^3)/(w^2*u^2)) 0 := by
    have p := q
    convert mul m5 p using 1
    field_simp [nw,nu] <;> ring <;> exact Or.inl trivial
  have t6 : Reduces O ((c6*u^2)/(w^2*u^2)) 0 := by
    have p := (sw.pow 2)
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul] at p
    convert mul m6 p using 1
    field_simp [nw,nu] <;> ring <;> exact Or.inl trivial
  have t7 : Reduces O ((c7*u)/(w^2*u^2)) 0 := by
    have p := ((sw.pow 2).mul su)
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul] at p
    convert mul m7 p using 1
    field_simp [nw,nu] <;> ring <;> exact Or.inl trivial
  have t8 : Reduces O ((c8*z)/(w^2*u^2)) 0 := by
    have p := (rz.mul su)
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul] at p
    convert mul m8 p using 1
    field_simp [nw,nu] <;> ring <;> exact Or.inl trivial
  have t9 : Reduces O ((c9)/(w^2*u^2)) 0 := by
    have p := ((sw.pow 2).mul (su.pow 2))
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul] at p
    convert mul m9 p using 1
    field_simp [nw,nu] <;> ring <;> exact Or.inl trivial
  simp only [add_div]
  simpa only [zero_add] using (((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9)

theorem lead0d (co : ConstantsIn O) (rk : Reduces O k k₀) (nk : k₀ ≠ 0)
    (nw : w ≠ 0) (nu : u ≠ 0)
    (rv : Reduces O (v/(w*u)) (-l)) (rz : Reduces O (z/(w^2*u)) (l*(l+1)))
    (small : Reduces O (8*k^12*(-(w^2*u^2)+5*w*u*v+2*u*z+2*v^2)/(w^2*u^2)) 0) :
    (l-1)*(4*l+1)=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have r2 : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize 2
  have r5 : Reduces O (5:K) 5 := by simpa only [map_ofNat] using co.specialize 5
  have r8 : Reduces O (8:K) 8 := by simpa only [map_ofNat] using co.specialize 8
  have p := (r8.mul (rk.pow 12)).mul (((((Reduces.one O).neg).add (r5.mul rv)).add
    (r2.mul rz)).add (r2.mul (rv.pow 2)))
  have eq : 8*k^12*(-(w^2*u^2)+5*w*u*v+2*u*z+2*v^2)/(w^2*u^2) =
      8*k^12*(-1+5*(v/(w*u))+2*(z/(w^2*u))+2*(v/(w*u))^2) := by
    rw [mul_div_assoc,add_div,add_div,add_div,neg_div,div_self (mul_ne_zero (pow_ne_zero 2 nw)
      (pow_ne_zero 2 nu))]
    congr 1
    repeat' apply congrArg₂ (· + ·)
    all_goals field_simp [nw,nu] <;> ring <;> exact Or.inl trivial
  rw [eq] at small
  have e := (mul_eq_zero.mp (p.unique small)).resolve_left
    (mul_ne_zero (by norm_num : (8:ResidueField O) ≠ 0) (pow_ne_zero 12 nk))
  linear_combination e

end QSR.Integration.Ord.AxisField.Lower
