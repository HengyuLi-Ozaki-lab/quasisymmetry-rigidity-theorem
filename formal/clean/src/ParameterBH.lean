import StartBK
import AnchorBF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}


noncomputable def along (r A : K) :=
  (r+4*A+2*A^2)/((1+A)*(2+A))

variable {A x y H a b z : K}
theorem red_mul (p : Reduces O x 0) (h : y ∈ O) : Reduces O (x*y) 0 := by
  simpa only [zero_mul] using p.mul (Reduces.self (⟨_,h⟩ : O))

theorem red_add (p : Reduces O x 0) (h : Reduces O y 0) : Reduces O (x+y) 0 := by
  simpa only [add_zero] using p.add h

theorem zero_pow_q (p : Reduces O x 0) : Reduces O (x^2) 0 := by
  simpa using p.pow 2

theorem pull_param (co : ConstantsIn O) (nr : ρ≠0) (sr : Reduces O ρ 0)
    (ma : A/ρ^2∈O) :
    Reduces O (along ρ A/ρ) (1/2) ∧
    Reduces O (along ρ A) 0 ∧ along ρ A≠0 ∧ Reduces O A 0 ∧
    ρ=(1+A)*(along ρ A*(2+A))-4*A-2*A^2 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have u := red_mul sr ma
  rw [sq,←div_div,mul_div_cancel₀ _ nr] at u
  have sa := red_mul u (as_member sr)
  rw [div_mul_cancel₀ _ nr] at sa
  have d := ((Reduces.one O).add sa).mul ((CubicI.num O 2).add sa)
  norm_num at d
  have p := red_add (red_mul u (ofNat_mem _ 4)) (red_mul (red_mul u (as_member sa)) (ofNat_mem _ 2))
  have p' := (Reduces.one O).add p
  rw [add_zero] at p'
  have l := p'.div d (by norm_num)
  have a : Reduces O (along ρ A/ρ) (1/2) := by
    convert l using 1
    rw [along,div_right_comm,add_div,add_div ρ,div_self nr]
    ring
  have b' := red_mul sr (as_member a)
  rw [mul_div_cancel₀ _ nr] at b'
  refine ⟨a,b',?_,sa,?_⟩
  · exact left_ne_zero_of_mul (by
      rw [←div_eq_mul_inv];exact a.nonzero (by norm_num) : along ρ A*ρ⁻¹≠0)
  · have f := div_mul_cancel₀ (ρ+4*A+2*A^2) (d.nonzero (by norm_num))
    unfold along
    linear_combination -f

theorem parameterFactor
    (u : ρ=(1+A)*(x*(2+A))-4*A-2*A^2)
    (v : y=(1+H)*(x*(2+H))-4*H-2*H^2) :
    ρ-y=(A-H)*((x-2)*(A+H)+3*x-4) := by rw [u,v]; ring

theorem radius_rel {r t q : K} (co : ConstantsIn O)
    (nr : r≠0) (nt : t≠0) (sr : Reduces O r 0) (st : Reduces O t 0)
    (hq : q∈O) (ha : a/r^2∈O) (hb : b/t^2∈O)
    (e : r-t=(a-b)*q)
    (d : (a/r^2-b/t^2)/θ∈O) : Tiny134 O θ ((r-t)/r) := by
  have l := red_mul (red_add sr st) (O.toSubring.mul_mem hb hq)
  have f := (Reduces.one O).sub l
  rw [sub_zero] at f
  have c := red_mul sr (O.toSubring.mul_mem hq d)
  have z := c.div f one_ne_zero
  rw [zero_div] at z
  unfold Tiny134
  convert z using 1
  have k := f.nonzero one_ne_zero
  rw [eq_div_iff k]
  have e1 := mul_div_cancel₀ a (pow_ne_zero 2 nr)
  have e2 := mul_div_cancel₀ b (pow_ne_zero 2 nt)
  have m : (r-t)/r*(1-(r+t)*(b/t^2*q))=r*(q*(a/r^2-b/t^2)) := by
    apply mul_left_cancel₀ nr
    rw [←mul_assoc,mul_div_cancel₀ _ nr]
    linear_combination e - q*e1 + q*e2
  rw [div_mul_eq_mul_div,m,mul_div_assoc,mul_div_assoc]

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
