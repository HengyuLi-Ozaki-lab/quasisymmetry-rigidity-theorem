import DataHW0e
import BaseW0e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}
variable (r : Remaining)


variable {μ : K} {s k₀ : ResidueField O}

theorem rowH0e_zero (rows : FieldRows h r) (dk : δ (k h)=0) : read55 h r rowH0e = 0 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have p := zero_spec (code_specW0d h r dk (.sub sourceH0e rowH0e)) (basis_ne h r) checkH0e
  change read55 h r sourceH0e - read55 h r rowH0e=0 at p
  rw [← sub_eq_zero.mp p]
  change read55 h r (.mul (.mul (.lit 2) (.pow (.atom 2) 3)) (.pow (.atom 0) 10)) *
    (read55 h r (.lit 6) * read55 h r originalH59 +
      read55 h r (.mul (.mul (.lit 5) (.pow (.atom 0) 2)) (.pow w0d 2)) * read55 h r originalP59) = 0
  have z : read55 h r originalH59 = 0 := hstar_read h r rows
  have v : read55 h r originalP59 = 0 := rowP_zero h r rows
  rw [z,v,mul_zero,mul_zero,zero_add,mul_zero]

theorem liveH0e (co : ConstantsIn O) (rows : FieldRows h r) (dk : δ (k h)=0)
    (c : Clock0b h O μ (-1)) (mw : Reduces O (μ*W h) (-1))
    (sw : Reduces O (W h)⁻¹ 0) (rk : Reduces O (k h) k₀) (nk : k₀ ≠ 0)
    (start : Level0e O (W h) 1 (U h) s) (ns : s ≠ 0) :
    let a := putConstant co (m.a:ℂ)
    let l := putConstant co (m.lam:ℂ)
    a^2+k₀^4*s^2=0 := by
  intro a l
  letI : CharZero (ResidueField O) := co.characteristic
  have nw := right_ne_zero_of_mul (mw.nonzero (neg_ne_zero.mpr one_ne_zero))
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun n _ => seeds δ _ _ n)
  have mu : U h ∈ intrinsic h := lo (first_coords h).2.2.1
  have mv := intrinsic_stable h _ mu
  have mz := intrinsic_stable h _ mv
  have ru := start
  have rv := next0e h c mw mu ru
  have rz := next0e h c mw mv rv
  have rd := next0e h c mw mz rz
  obtain ⟨eqw,equ⟩ := defs0e h r
  have rw' : Level0e O (W h) 1 (read55 h r w0d) 1 := by rw [eqw]; exact head0e O nw
  rw [← equ] at ru rv rz rd
  have ra : Reduces O (realInclusion m.a) a := co.specialize _
  have rl : Reduces O (realInclusion m.lam) l := co.specialize _
  have nat (i : ℕ) : Reduces O (i:K) i := ⟨(i:O),map_natCast O.subtype _,map_natCast _ _⟩
  have mk := as_member rk
  have t0 := (((base0e (W h) (((nat 672).mul (ra.pow 2)).mul (rk.pow 12))).mul (rw'.pow 4)).mul ru)
  obtain ⟨_,b1⟩ := tiny_coef0e h r co mk cH0e_1 (by decide +kernel)
  have t1 := ((b1.mul (rw'.pow 4)).raise sw 5 (by decide))
  have t2 := (((base0e (W h) (((nat 288).mul (ra.pow 2)).mul (rk.pow 12))).mul (rw'.pow 3)).mul rv)
  obtain ⟨_,b3⟩ := tiny_coef0e h r co mk cH0e_3 (by decide +kernel)
  have t3 := ((b3.mul (rw'.pow 3)).raise sw 5 (by decide))
  have t4 := (((base0e (W h) (((nat 216).neg).mul (rk.pow 16))).mul (rw'.pow 2)).mul (ru.pow 3))
  obtain ⟨_,b5⟩ := tiny_coef0e h r co mk cH0e_5 (by decide +kernel)
  have t5 := (((b5.mul (rw'.pow 2)).mul (ru.pow 2)).raise sw 5 (by decide))
  obtain ⟨_,b6⟩ := tiny_coef0e h r co mk cH0e_6 (by decide +kernel)
  have t6 := (((b6.mul (rw'.pow 2)).mul ru).raise sw 5 (by decide))
  have t7 := (((base0e (W h) ((((nat 264).neg).mul (ra.pow 2)).mul (rk.pow 12))).mul (rw'.pow 2)).mul rz)
  obtain ⟨_,b8⟩ := tiny_coef0e h r co mk cH0e_8 (by decide +kernel)
  have t8 := ((b8.mul (rw'.pow 2)).raise sw 5 (by decide))
  have t9 := ((((base0e (W h) ((nat 792).mul (rk.pow 16))).mul rw').mul (ru.pow 2)).mul rv)
  obtain ⟨_,b10⟩ := tiny_coef0e h r co mk cH0e_10 (by decide +kernel)
  have t10 := (((b10.mul rw').mul (ru.pow 2)).raise sw 5 (by decide))
  obtain ⟨_,b11⟩ := tiny_coef0e h r co mk cH0e_11 (by decide +kernel)
  have t11 := ((((b11.mul rw').mul ru).mul rv).raise sw 5 (by decide))
  obtain ⟨_,b12⟩ := tiny_coef0e h r co mk cH0e_12 (by decide +kernel)
  have t12 := (((b12.mul rw').mul ru).raise sw 5 (by decide))
  obtain ⟨_,b13⟩ := tiny_coef0e h r co mk cH0e_13 (by decide +kernel)
  have t13 := (((b13.mul rw').mul rv).raise sw 5 (by decide))
  have t14 := (((base0e (W h) (((nat 48).mul (ra.pow 2)).mul (rk.pow 12))).mul rw').mul rd)
  obtain ⟨_,b15⟩ := tiny_coef0e h r co mk cH0e_15 (by decide +kernel)
  have t15 := ((b15.mul rw').raise sw 5 (by decide))
  obtain ⟨_,b16⟩ := tiny_coef0e h r co mk cH0e_16 (by decide +kernel)
  have t16 := ((b16.mul (ru.pow 4)).raise sw 5 (by decide))
  obtain ⟨_,b17⟩ := tiny_coef0e h r co mk cH0e_17 (by decide +kernel)
  have t17 := ((b17.mul (ru.pow 3)).raise sw 5 (by decide))
  have t18 := (((base0e (W h) ((nat 192).mul (rk.pow 16))).mul (ru.pow 2)).mul rz)
  obtain ⟨_,b19⟩ := tiny_coef0e h r co mk cH0e_19 (by decide +kernel)
  have t19 := ((b19.mul (ru.pow 2)).raise sw 5 (by decide))
  have t20 := (((base0e (W h) ((nat 192).mul (rk.pow 16))).mul ru).mul (rv.pow 2))
  obtain ⟨_,b21⟩ := tiny_coef0e h r co mk cH0e_21 (by decide +kernel)
  have t21 := (((b21.mul ru).mul rv).raise sw 5 (by decide))
  obtain ⟨_,b22⟩ := tiny_coef0e h r co mk cH0e_22 (by decide +kernel)
  have t22 := (((b22.mul ru).mul rz).raise sw 5 (by decide))
  obtain ⟨_,b23⟩ := tiny_coef0e h r co mk cH0e_23 (by decide +kernel)
  have t23 := ((b23.mul ru).raise sw 5 (by decide))
  obtain ⟨_,b24⟩ := tiny_coef0e h r co mk cH0e_24 (by decide +kernel)
  have t24 := ((b24.mul (rv.pow 2)).raise sw 5 (by decide))
  obtain ⟨_,b25⟩ := tiny_coef0e h r co mk cH0e_25 (by decide +kernel)
  have t25 := ((b25.mul rv).raise sw 5 (by decide))
  obtain ⟨_,b26⟩ := tiny_coef0e h r co mk cH0e_26 (by decide +kernel)
  have t26 := ((b26.mul rz).raise sw 5 (by decide))
  obtain ⟨_,b27⟩ := tiny_coef0e h r co mk cH0e_27 (by decide +kernel)
  have t27 := (b27.raise sw 5 (by decide))
  have calc0 := ((((t0.add (t1.add t2)).add ((t3.add t4).add (t5.add t6))).add ((t7.add (t8.add t9)).add ((t10.add t11).add (t12.add t13)))).add (((t14.add (t15.add t16)).add ((t17.add t18).add (t19.add t20))).add ((t21.add (t22.add t23)).add ((t24.add t25).add (t26.add t27)))))
  have z0 := rowH0e_zero h r rows dk
  have vanish : ∀ {a₀ : ResidueField O}, Level0e O (W h) 5 (read55 h r rowH0e) a₀ → a₀ = 0 := by
    intro a₀ r₀
    unfold Level0e at r₀
    rw [z0,zero_div] at r₀
    exact r₀.unique (Reduces.zero O)
  have q := vanish calc0
  push_cast at q
  apply (mul_eq_zero.mp (show ((-432)*k₀^12*s)*(a^2+k₀^4*s^2)=0 from by linear_combination q)).resolve_left
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nk)) ns

theorem finiteH0e (co : ConstantsIn O) (rows : FieldRows h r) (dk : δ (k h)=0)
    (c : Clock0b h O μ (-1)) (mw : Reduces O (μ*W h) (-1))
    (sw : Reduces O (W h)⁻¹ 0) (rk : Reduces O (k h) k₀) (nk : k₀ ≠ 0)
    (start : Level0e O (W h) 0 (U h) s)  :
    let a := putConstant co (m.a:ℂ)
    let l := putConstant co (m.lam:ℂ)
    28*k₀^4*s+102*a^2-27*a*l*k₀^2=0 := by
  intro a l
  letI : CharZero (ResidueField O) := co.characteristic
  have nw := right_ne_zero_of_mul (mw.nonzero (neg_ne_zero.mpr one_ne_zero))
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun n _ => seeds δ _ _ n)
  have mu : U h ∈ intrinsic h := lo (first_coords h).2.2.1
  have mv := intrinsic_stable h _ mu
  have mz := intrinsic_stable h _ mv
  have ru := start
  have rv := next0e h c mw mu ru
  have rz := next0e h c mw mv rv
  have rd := next0e h c mw mz rz
  obtain ⟨eqw,equ⟩ := defs0e h r
  have rw' : Level0e O (W h) 1 (read55 h r w0d) 1 := by rw [eqw]; exact head0e O nw
  rw [← equ] at ru rv rz rd
  have ra : Reduces O (realInclusion m.a) a := co.specialize _
  have rl : Reduces O (realInclusion m.lam) l := co.specialize _
  have nat (i : ℕ) : Reduces O (i:K) i := ⟨(i:O),map_natCast O.subtype _,map_natCast _ _⟩
  have mk := as_member rk
  have t0 := (((base0e (W h) (((nat 672).mul (ra.pow 2)).mul (rk.pow 12))).mul (rw'.pow 4)).mul ru)
  have t1 := ((base0e (W h) ((((nat 72).mul (ra.pow 3)).mul (rk.pow 8)).mul (((nat 34).mul ra).add ((((nat 9).neg).mul rl).mul (rk.pow 2))))).mul (rw'.pow 4))
  have t2 := (((base0e (W h) (((nat 288).mul (ra.pow 2)).mul (rk.pow 12))).mul (rw'.pow 3)).mul rv)
  obtain ⟨_,b3⟩ := tiny_coef0e h r co mk cH0e_3 (by decide +kernel)
  have t3 := ((b3.mul (rw'.pow 3)).raise sw 4 (by decide))
  obtain ⟨_,b4⟩ := tiny_coef0e h r co mk cH0e_4 (by decide +kernel)
  have t4 := (((b4.mul (rw'.pow 2)).mul (ru.pow 3)).raise sw 4 (by decide))
  obtain ⟨_,b5⟩ := tiny_coef0e h r co mk cH0e_5 (by decide +kernel)
  have t5 := (((b5.mul (rw'.pow 2)).mul (ru.pow 2)).raise sw 4 (by decide))
  obtain ⟨_,b6⟩ := tiny_coef0e h r co mk cH0e_6 (by decide +kernel)
  have t6 := (((b6.mul (rw'.pow 2)).mul ru).raise sw 4 (by decide))
  have t7 := (((base0e (W h) ((((nat 264).neg).mul (ra.pow 2)).mul (rk.pow 12))).mul (rw'.pow 2)).mul rz)
  obtain ⟨_,b8⟩ := tiny_coef0e h r co mk cH0e_8 (by decide +kernel)
  have t8 := ((b8.mul (rw'.pow 2)).raise sw 4 (by decide))
  obtain ⟨_,b9⟩ := tiny_coef0e h r co mk cH0e_9 (by decide +kernel)
  have t9 := ((((b9.mul rw').mul (ru.pow 2)).mul rv).raise sw 4 (by decide))
  obtain ⟨_,b10⟩ := tiny_coef0e h r co mk cH0e_10 (by decide +kernel)
  have t10 := (((b10.mul rw').mul (ru.pow 2)).raise sw 4 (by decide))
  obtain ⟨_,b11⟩ := tiny_coef0e h r co mk cH0e_11 (by decide +kernel)
  have t11 := ((((b11.mul rw').mul ru).mul rv).raise sw 4 (by decide))
  obtain ⟨_,b12⟩ := tiny_coef0e h r co mk cH0e_12 (by decide +kernel)
  have t12 := (((b12.mul rw').mul ru).raise sw 4 (by decide))
  obtain ⟨_,b13⟩ := tiny_coef0e h r co mk cH0e_13 (by decide +kernel)
  have t13 := (((b13.mul rw').mul rv).raise sw 4 (by decide))
  have t14 := (((base0e (W h) (((nat 48).mul (ra.pow 2)).mul (rk.pow 12))).mul rw').mul rd)
  obtain ⟨_,b15⟩ := tiny_coef0e h r co mk cH0e_15 (by decide +kernel)
  have t15 := ((b15.mul rw').raise sw 4 (by decide))
  obtain ⟨_,b16⟩ := tiny_coef0e h r co mk cH0e_16 (by decide +kernel)
  have t16 := ((b16.mul (ru.pow 4)).raise sw 4 (by decide))
  obtain ⟨_,b17⟩ := tiny_coef0e h r co mk cH0e_17 (by decide +kernel)
  have t17 := ((b17.mul (ru.pow 3)).raise sw 4 (by decide))
  obtain ⟨_,b18⟩ := tiny_coef0e h r co mk cH0e_18 (by decide +kernel)
  have t18 := (((b18.mul (ru.pow 2)).mul rz).raise sw 4 (by decide))
  obtain ⟨_,b19⟩ := tiny_coef0e h r co mk cH0e_19 (by decide +kernel)
  have t19 := ((b19.mul (ru.pow 2)).raise sw 4 (by decide))
  obtain ⟨_,b20⟩ := tiny_coef0e h r co mk cH0e_20 (by decide +kernel)
  have t20 := (((b20.mul ru).mul (rv.pow 2)).raise sw 4 (by decide))
  obtain ⟨_,b21⟩ := tiny_coef0e h r co mk cH0e_21 (by decide +kernel)
  have t21 := (((b21.mul ru).mul rv).raise sw 4 (by decide))
  obtain ⟨_,b22⟩ := tiny_coef0e h r co mk cH0e_22 (by decide +kernel)
  have t22 := (((b22.mul ru).mul rz).raise sw 4 (by decide))
  obtain ⟨_,b23⟩ := tiny_coef0e h r co mk cH0e_23 (by decide +kernel)
  have t23 := ((b23.mul ru).raise sw 4 (by decide))
  obtain ⟨_,b24⟩ := tiny_coef0e h r co mk cH0e_24 (by decide +kernel)
  have t24 := ((b24.mul (rv.pow 2)).raise sw 4 (by decide))
  obtain ⟨_,b25⟩ := tiny_coef0e h r co mk cH0e_25 (by decide +kernel)
  have t25 := ((b25.mul rv).raise sw 4 (by decide))
  obtain ⟨_,b26⟩ := tiny_coef0e h r co mk cH0e_26 (by decide +kernel)
  have t26 := ((b26.mul rz).raise sw 4 (by decide))
  obtain ⟨_,b27⟩ := tiny_coef0e h r co mk cH0e_27 (by decide +kernel)
  have t27 := (b27.raise sw 4 (by decide))
  have calc0 := ((((t0.add (t1.add t2)).add ((t3.add t4).add (t5.add t6))).add ((t7.add (t8.add t9)).add ((t10.add t11).add (t12.add t13)))).add (((t14.add (t15.add t16)).add ((t17.add t18).add (t19.add t20))).add ((t21.add (t22.add t23)).add ((t24.add t25).add (t26.add t27)))))
  have z0 := rowH0e_zero h r rows dk
  have vanish : ∀ {a₀ : ResidueField O}, Level0e O (W h) 4 (read55 h r rowH0e) a₀ → a₀ = 0 := by
    intro a₀ r₀
    unfold Level0e at r₀
    rw [z0,zero_div] at r₀
    exact r₀.unique (Reduces.zero O)
  have q := vanish calc0
  push_cast at q
  have na : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  apply (mul_eq_zero.mp (show (24*a^2*k₀^8)*(28*k₀^4*s+102*a^2-27*a*l*k₀^2)=0 from by linear_combination q)).resolve_left
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ na)) (pow_ne_zero _ nk)

end QSR.Integration.Ord.AxisField.Lower
