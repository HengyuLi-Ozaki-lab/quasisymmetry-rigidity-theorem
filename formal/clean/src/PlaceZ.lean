import UnitZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace FaceZ


variable {F : Type} [Field F] [CharZero F] {P : ValuationSubring F}
  [CharZero (ResidueField P)]
  {c x y w : F} {C : ResidueField P}

theorem atZero (eq : Formula c w x y) (rc : Reduces P c C) (nc : C≠0)
    (st : Reduces P w 0) :
    Reduces P (w*x) (15*C/26) ∧ Reduces P (w*y) (C/13) := by
  have q (n : ℕ) : Reduces P (n:F) n := ⟨(n:P),map_natCast P.subtype _,map_natCast _ _⟩
  have u := (q 26).mul (((q 7).mul (st.pow 2)).add ((q 4).mul rc))
  have v := (((q 252).mul (st.pow 4)).add (((q 171).mul rc).mul (st.pow 2))).add
    ((q 60).mul (rc.pow 2))
  have f := rc.add ((q 5).mul (st.pow 2))
  simp only [Nat.cast_ofNat,zero_pow (by decide : 2≠0),zero_pow (by decide : 4≠0),mul_zero,
    zero_add,add_zero] at u v f
  have nu : 26*(4*C)≠0 := mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) nc)
  have h := v.div u nu
  have h13 : Reduces P 13 13 := by simpa only [Nat.cast_ofNat] using q 13
  constructor
  · convert h using 1
    · apply (eq_div_iff (u.nonzero nu)).mpr
      linear_combination eq.2
    · field_simp
      ring
  · convert f.div h13 (by norm_num) using 1
    apply (eq_div_iff (by norm_num : (13:F)≠0)).mpr
    linear_combination eq.1

def Balanced (n j : ℕ) : Prop := ∃ i l : ℕ, 15*j+26*l=2*n+26*i

theorem obstruction {n j i l : ℕ} {e f : F}
    (rx : Reduces P (w*x) (15*C/26)) (ry : Reduces P (w*y) (C/13))
    (nc : C≠0) (st : Reduces P w 0) (rc : Reduces P c C)
    (re : Reduces P e 0) (rf : Reduces P f 0)
    (eq : w*((n:F)*y-(j:F)*x)=i*(-c-w^2)+e-(l*(-c-w^2)+f)) : Balanced n j := by
  have q (a : ℕ) : Reduces P (a:F) a := ⟨(a:P),map_natCast P.subtype _,map_natCast _ _⟩
  have rd := rc.neg.sub (st.pow 2)
  rw [zero_pow (by decide : 2≠0),sub_zero] at rd
  have a := ((q n).mul ry).sub ((q j).mul rx)
  have b := (((q i).mul rd).add re).sub (((q l).mul rd).add rf)
  rw [←eq,mul_sub,mul_left_comm w (n:F),mul_left_comm w (j:F)] at b
  have z := a.unique b
  have r : (15:ResidueField P)*j+26*l=2*n+26*i := by
    apply mul_left_cancel₀ nc
    linear_combination -26*z
  exact ⟨i,l,by exact_mod_cast r⟩

theorem noNext (n : ℕ) : ¬Balanced n (n+1) := by
  rintro ⟨i,l,eq⟩
  omega


end FaceZ
end QSR.Integration.Ord.AxisField.Lower
