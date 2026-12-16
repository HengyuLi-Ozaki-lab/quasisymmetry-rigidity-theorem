import PairGw
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGw
set_option maxHeartbeats 150000000
set_option maxRecDepth 160000

theorem double_quadratic (p q r s t u l : ℝ)
    (h : p*l^2+q*l+r=0) (k : s*l^2+t*l+u=0) :
    (p*u-r*s)^2-(p*t-q*s)*(q*u-r*t)=0 := by
  have r0 : r= -p*l^2-q*l := by linear_combination h
  have u0 : u= -s*l^2-t*l := by linear_combination k
  rw [r0,u0]
  ring

theorem special (T J L : ℝ) (tp : 1<T) (jp : 0<1+2*J) (jn : J≠0)
    (ha : fastA (-1/2) T J L=0) (hb : fastB (-1/2) T J L=0) : False := by
  let p := -2*(T-1)
  let q := -4*J*(4*T-3)
  let r := 8*(8*J^2*T^2-10*J^2*T+2*J^2+8*J*T^3-3*J*T^2-4*J*T+4*T^3-4*T^2)
  let s := 2*T-1
  let t := -8*T
  let u := -8*T*(8*J*T^2-11*J*T+2*J+4*T^2-6*T)
  have h : p*L^2+q*L+r=0 := by
    unfold p q r
    unfold fastA at ha
    linear_combination ha
  have k : s*L^2+t*L+u=0 := by
    unfold s t u
    unfold fastB at hb
    linear_combination hb
  have res := double_quadratic p q r s t u L h k
  let d := (2*T-1)*(4*T-1)
  let f := d*(1+2*J)-(T-1)
  let g := 4*T^2-7*T+2
  have sos : ((T-1)*f)^2 + ((2*T-1)*(1+2*J))*g^2=0 := by
    apply mul_left_cancel₀ (show 64*J^2≠0 from mul_ne_zero (by norm_num) (pow_ne_zero _ jn))
    unfold p q r s t u at res
    unfold f g d
    linear_combination res
  have pos : 0<(2*T-1)*(1+2*J) := mul_pos (by linarith) jp
  have a : f=0 := by
    have x : ((T-1)*f)^2=0 := by
      linarith [sq_nonneg ((T-1)*f),mul_nonneg pos.le (sq_nonneg g)]
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp x)).resolve_left (sub_ne_zero.mpr tp.ne')
  have b : g=0 := by
    rw [a,mul_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add] at sos
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp sos).resolve_left pos.ne')
  have disc : d*(4*s*u-t^2) = 97*T/2-15 := by
    simp only [f,g,d] at a b
    unfold d s t u
    linear_combination (-256*T^4+480*T^3-240*T^2+32*T)*a+(104*T^2-30*T+15/2)*b
  have nc : 0<d := mul_pos (by linarith) (by linarith)
  have zero : d*(2*s*L+t)^2+(97*T/2-15)=0 := by linear_combination 4*d*s*k-disc
  exact (add_pos_of_nonneg_of_pos (mul_nonneg nc.le (sq_nonneg (2*s*L+t)))
    (show (0:ℝ)<97*T/2-15 by linarith only [tp])).ne' zero

end QSR.Integration.Ord.AxisField.Lower.HarmonicGw
