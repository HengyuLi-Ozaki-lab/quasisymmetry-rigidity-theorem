import FinalW0g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} {t d : K} {g : Gauge0g O t d}
variable {k₀ β D : ℂ} {l : ResidueField O}

theorem Jet0g.fzero {n : ℕ} {x : K} {a b c : ℂ} {X : ResidueField O}
    (p : Jet0g g n x a b c X) (hx : x = 0) (rd : Reduces O (d/t) 0) (zc : c=0) : X=0 := by
  subst x c
  have ea := p.lead
  rw [zero_mul] at ea
  have za := (map_eq_zero (putConstant g.co)).mp (ea.unique (Reduces.zero O))
  unfold Jet0g at p
  rw [za,map_zero,zero_mul,zero_mul,zero_add,add_zero,zero_sub] at p
  have eb := p.mul rd
  rw [mul_zero] at eb
  have zb : b = 0 := by
    have ez : Reduces O (-algebraMap ℂ K b) 0 := by
      convert eb using 1
      field_simp [g.nt,g.nd];ring
    exact (map_eq_zero (putConstant g.co)).mp (neg_eq_zero.mp ((g.co.specialize b).neg.unique ez))
  rw [zb,map_zero,zero_mul,neg_zero,zero_div] at p
  exact p.unique (Reduces.zero O)

theorem finiteRow0g (rows : FieldRows h r) (hk : algebraMap ℂ K k₀ = k h)
    (nk : k₀ ≠ 0) (wt : W h*t=1) (rd : Reduces O (d/t) 0)
    (ju : Jet0g g 1 (U h) 0 β 0 1)
    (jv : Jet0g g 2 (δ (U h)) 0 0 0 l)
    (jz : Jet0g g 3 (δ (δ (U h))) 0 0 0 ((l-1)*l))
    (jj : Jet0g g 4 (δ (δ (δ (U h)))) 0 0 0 ((l-2)*((l-1)*l)))
    (pr : r.p₂ 1 = 0) :
    (2*l-7)*(l^2-5*l-4)=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have dk : δ (k h) = 0 := by rw [← hk,Derivation.map_algebraMap]
  have jw := jetW0g h g wt
  obtain ⟨ew,eu⟩ := defs0e h r
  rw [←ew] at jw
  rw [←eu] at ju jv jz jj
  have c0 : Jet0g g 0 (read55 h r cH0e_0) ((672*((m.a:ℂ)^2))*(k₀^12)) 0 0 0 := by
    have ce : algebraMap ℂ K ((672*((m.a:ℂ)^2))*(k₀^12)) = read55 h r cH0e_0 := by
      change _ = ((((672:ℕ):K)*((realInclusion m.a)^2))*((k h)^12))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  obtain ⟨_,c1⟩ := jetClean0g h r g hk cH0e_1 (by decide +kernel)
  have c2 : Jet0g g 0 (read55 h r cH0e_2) ((288*((m.a:ℂ)^2))*(k₀^12)) 0 0 0 := by
    have ce : algebraMap ℂ K ((288*((m.a:ℂ)^2))*(k₀^12)) = read55 h r cH0e_2 := by
      change _ = ((((288:ℕ):K)*((realInclusion m.a)^2))*((k h)^12))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c3 : Jet0g g 0 (read55 h r cH0e_3) ((((-216)*((r.p₂ 1):ℂ))*((m.a:ℂ)^3))*(k₀^10)) 0 0 0 := by
    have ce : algebraMap ℂ K ((((-216)*((r.p₂ 1):ℂ))*((m.a:ℂ)^3))*(k₀^10)) = read55 h r cH0e_3 := by
      change _ = ((((-((216:ℕ):K))*(realInclusion (r.p₂ 1)))*((realInclusion m.a)^3))*((k h)^10))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  obtain ⟨_,c4⟩ := jetClean0g h r g hk cH0e_4 (by decide +kernel)
  obtain ⟨_,c5⟩ := jetClean0g h r g hk cH0e_5 (by decide +kernel)
  obtain ⟨_,c6⟩ := jetClean0g h r g hk cH0e_6 (by decide +kernel)
  have c7 : Jet0g g 0 (read55 h r cH0e_7) (((-264)*((m.a:ℂ)^2))*(k₀^12)) 0 0 0 := by
    have ce : algebraMap ℂ K (((-264)*((m.a:ℂ)^2))*(k₀^12)) = read55 h r cH0e_7 := by
      change _ = (((-((264:ℕ):K))*((realInclusion m.a)^2))*((k h)^12))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  obtain ⟨_,c8⟩ := jetClean0g h r g hk cH0e_8 (by decide +kernel)
  obtain ⟨_,c9⟩ := jetClean0g h r g hk cH0e_9 (by decide +kernel)
  obtain ⟨_,c10⟩ := jetClean0g h r g hk cH0e_10 (by decide +kernel)
  obtain ⟨_,c11⟩ := jetClean0g h r g hk cH0e_11 (by decide +kernel)
  obtain ⟨_,c12⟩ := jetClean0g h r g hk cH0e_12 (by decide +kernel)
  obtain ⟨_,c13⟩ := jetClean0g h r g hk cH0e_13 (by decide +kernel)
  have c14 : Jet0g g 0 (read55 h r cH0e_14) ((48*((m.a:ℂ)^2))*(k₀^12)) 0 0 0 := by
    have ce : algebraMap ℂ K ((48*((m.a:ℂ)^2))*(k₀^12)) = read55 h r cH0e_14 := by
      change _ = ((((48:ℕ):K)*((realInclusion m.a)^2))*((k h)^12))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  obtain ⟨_,c15⟩ := jetClean0g h r g hk cH0e_15 (by decide +kernel)
  obtain ⟨_,c16⟩ := jetClean0g h r g hk cH0e_16 (by decide +kernel)
  obtain ⟨_,c17⟩ := jetClean0g h r g hk cH0e_17 (by decide +kernel)
  obtain ⟨_,c18⟩ := jetClean0g h r g hk cH0e_18 (by decide +kernel)
  obtain ⟨_,c19⟩ := jetClean0g h r g hk cH0e_19 (by decide +kernel)
  obtain ⟨_,c20⟩ := jetClean0g h r g hk cH0e_20 (by decide +kernel)
  obtain ⟨_,c21⟩ := jetClean0g h r g hk cH0e_21 (by decide +kernel)
  obtain ⟨_,c22⟩ := jetClean0g h r g hk cH0e_22 (by decide +kernel)
  obtain ⟨_,c23⟩ := jetClean0g h r g hk cH0e_23 (by decide +kernel)
  obtain ⟨_,c24⟩ := jetClean0g h r g hk cH0e_24 (by decide +kernel)
  obtain ⟨_,c25⟩ := jetClean0g h r g hk cH0e_25 (by decide +kernel)
  obtain ⟨_,c26⟩ := jetClean0g h r g hk cH0e_26 (by decide +kernel)
  obtain ⟨_,c27⟩ := jetClean0g h r g hk cH0e_27 (by decide +kernel)
  have t0 := ((c0.mul jw.four).mul ju)
  have t1 := (c1.mul jw.four).raise
  have t2 := ((c2.mul jw.cube).mul jv)
  have t3 := (c3.mul jw.cube).raise.raise
  have t4 := ((c4.mul jw.sq).mul ju.cube)
  have t5 := ((c5.mul jw.sq).mul ju.sq).raise
  have t6 := ((c6.mul jw.sq).mul ju).raise.raise
  have t7 := ((c7.mul jw.sq).mul jz)
  have t8 := (c8.mul jw.sq).raise.raise.raise
  have t9 := (((c9.mul jw).mul ju.sq).mul jv)
  have t10 := ((c10.mul jw).mul ju.sq).raise.raise
  have t11 := (((c11.mul jw).mul ju).mul jv).raise
  have t12 := ((c12.mul jw).mul ju).raise.raise.raise
  have t13 := ((c13.mul jw).mul jv).raise.raise
  have t14 := ((c14.mul jw).mul jj)
  have t15 := (c15.mul jw).raise.raise.raise.raise
  have t16 := (c16.mul ju.four).raise
  have t17 := (c17.mul ju.cube).raise.raise
  have t18 := ((c18.mul ju.sq).mul jz)
  have t19 := (c19.mul ju.sq).raise.raise.raise
  have t20 := ((c20.mul ju).mul jv.sq)
  have t21 := ((c21.mul ju).mul jv).raise.raise
  have t22 := ((c22.mul ju).mul jz).raise
  have t23 := (c23.mul ju).raise.raise.raise.raise
  have t24 := (c24.mul jv.sq).raise
  have t25 := (c25.mul jv).raise.raise.raise
  have t26 := (c26.mul jz).raise.raise
  have t27 := c27.raise.raise.raise.raise.raise
  have calc0 := ((((t0.add (t1.add t2)).add ((t3.add t4).add (t5.add t6))).add ((t7.add (t8.add t9)).add ((t10.add t11).add (t12.add t13)))).add (((t14.add (t15.add t16)).add ((t17.add t18).add (t19.add t20))).add ((t21.add (t22.add t23)).add ((t24.add t25).add (t26.add t27)))))
  have out := calc0.fzero (rowH0e_zero h r rows dk) rd (by
    simp only [pr,Complex.ofReal_zero,zero_mul,mul_zero,add_zero,zero_add,neg_zero,mul_one,
      one_mul,one_pow,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 4 ≠ 0)])
  simp only [zero_mul,mul_zero,add_zero,zero_add,neg_zero,mul_one,one_mul,one_pow,
    map_mul,map_pow,map_neg,map_ofNat,map_one,map_zero,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0)] at out
  have na : putConstant g.co (m.a:ℂ) ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nk' : putConstant g.co k₀ ≠ 0 := (map_ne_zero _).mpr nk
  apply (mul_eq_zero.mp (show 24*(putConstant g.co (m.a:ℂ))^2*(putConstant g.co k₀)^12 *
    ((2*l-7)*(l^2-5*l-4))=0 by linear_combination out)).resolve_left
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ na)) (pow_ne_zero _ nk')

end QSR.Integration.Ord.AxisField.Lower
