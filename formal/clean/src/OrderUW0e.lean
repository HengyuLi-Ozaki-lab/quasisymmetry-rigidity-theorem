import AssemblyW0e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000


variable {O : ValuationSubring K} {a₀ l : ResidueField O} {w u v z κ : K}

theorem orderU0e (co : ConstantsIn O)
    (mw : w ∈ O) (nu : u ≠ 0) (nv : v ≠ 0)
    (small : Reduces O (u/v*u) 0) (su : Reduces O u⁻¹ 0)
    (rk : Reduces O κ a₀) (nk : a₀ ≠ 0)
    (dz : Reduces O (u*z/v^2) (1-l))
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : K}
    (m0 : c0 ∈ O) (m1 : c1 ∈ O) (m2 : c2 ∈ O) (m3 : c3 ∈ O) (m4 : c4 ∈ O) (m5 : c5 ∈ O) (m6 : c6 ∈ O) (m7 : c7 ∈ O) (m8 : c8 ∈ O) (m9 : c9 ∈ O)
    (eq : 8*κ^12*(-(w^2*u^2)+5*w*u*v+2*u*z+2*v^2) + (c0*w^2*u + c1*w^2 + c2*w*u + c3*w*v + c4*w + c5*u^3 + c6*u^2 + c7*u + c8*z + c9) = 0) :
    l = 2 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have rw' : Reduces O w _ := Reduces.self (⟨_,mw⟩ : O)
  have uv : Reduces O (u/v) 0 := by
    simpa only [mul_assoc,mul_inv_cancel₀ nu,mul_one,zero_mul] using small.mul su
  have iv : Reduces O v⁻¹ 0 := by
    have q := su.mul uv
    rwa [← mul_div_assoc,inv_mul_cancel₀ nu,one_div,zero_mul] at q
  have r2 : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize 2
  have r5 : Reduces O (5:K) 5 := by simpa only [map_ofNat] using co.specialize 5
  have r8 : Reduces O (8:K) 8 := by simpa only [map_ofNat] using co.specialize 8
  have rest {x y : K} (m : x ∈ O) (p : Reduces O y 0) : Reduces O (x*y) 0 := by
    simpa only [mul_zero] using (Reduces.self (⟨_,m⟩ : O)).mul p
  have sq : Reduces O (v⁻¹^2) 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using iv.pow 2
  have uq : Reduces O ((u/v)^2) 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using uv.pow 2
  have dual : Reduces O (u/v*v⁻¹) 0 := by simpa only [zero_mul] using uv.mul iv
  have cub : Reduces O ((u/v*u)*(u/v)) 0 := by simpa only [zero_mul] using small.mul uv
  have last : Reduces O (u⁻¹*(u*z/v^2)) 0 := by simpa only [zero_mul] using su.mul dz
  have a0 := rest (O.toSubring.mul_mem m0 (O.pow_mem mw 2)) dual
  have a1 := rest (O.toSubring.mul_mem m1 (O.pow_mem mw 2)) sq
  have a2 := rest (O.toSubring.mul_mem m2 mw) dual
  have a3 := rest (O.toSubring.mul_mem m3 mw) iv
  have a4 := rest (O.toSubring.mul_mem m4 mw) sq
  have a5 := rest m5 cub
  have a6 := rest m6 uq
  have a7 := rest m7 dual
  have a8 := rest m8 last
  have a9 := rest m9 sq
  have low := (((((((((a0.add a1).add a2).add a3).add a4).add a5).add a6).add a7).add a8).add a9)
  have top := (r8.mul (rk.pow 12)).mul ((((((rw'.pow 2).mul (uv.pow 2)).neg).add
    ((r5.mul rw').mul uv)).add (r2.mul dz)).add r2)
  have full := top.add low
  have uniq {x : K} {y : ResidueField O} (p : Reduces O x y) (e : x=0) : y=0 := by
    rw [e] at p
    exact p.unique (Reduces.zero O)
  have out := uniq full (by
    rw [← show (8*κ^12*(-(w^2*u^2)+5*w*u*v+2*u*z+2*v^2) + (c0*w^2*u + c1*w^2 + c2*w*u + c3*w*v + c4*w + c5*u^3 + c6*u^2 + c7*u + c8*z + c9))/v^2=0 by rw [eq,zero_div]]
    simp only [div_eq_mul_inv,← inv_pow]
    have vsq : v^2*v⁻¹^2 = 1 := by rw [← mul_pow,mul_inv_cancel₀ nv,one_pow]
    linear_combination
      -(8*κ^12*5*w*u*v⁻¹+c3*w*v⁻¹)*(mul_inv_cancel₀ nv)
      - 8*κ^12*2*vsq + c8*z*v⁻¹^2*(inv_mul_cancel₀ nu))
  simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_add,add_zero,neg_zero] at out
  have e := (mul_eq_zero.mp out).resolve_left
    (mul_ne_zero (by norm_num : (8:ResidueField O)≠0) (pow_ne_zero _ nk))
  linear_combination -e/2

end QSR.Integration.Ord.AxisField.Lower
