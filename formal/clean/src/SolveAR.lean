import SplitAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.JointAR
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL RawAP


variable {F : Type} [_root_.Field F] [CharZero F]

theorem cramer (z x y : F) (nz : z≠0) :
    let b := Bx z*x+By z*y
    let c := Cx z*x+Cy z*y
    (b*Cy z-c*By z)/(-12288*z^4)=x ∧ (c*Bx z-b*Cx z)/(-12288*z^4)=y := by
  have d : -12288*z^4≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nz)
  dsimp only [Bx,By,Cx,Cy]
  constructor <;> rw [div_eq_iff d] <;> ring

theorem solveBC {z T W L J H ξ x y e u₀ v₀ : K}
    {l j i a c d r : ResidueField O}
    (co : ConstantsIn O) (hn : n≠0) (nt : t≠0)
    (re : Reduces O e 0) (rz : Reduces O z n) (rt : Reduces O T t)
    (rw : Reduces O W w) (rl : Reduces O L l) (rj : Reduces O J j)
    (rh : Reduces O H i) (rr : Reduces O ξ r)
    (rx : Reduces O x (leadX n t w r l j)) (ry : Reduces O y (leadY n t w r l j))
    (ob : Reduces O (Bx z*u₀+By z*v₀+BR e z ξ x y) (obsB n t w r l j i a c d))
    (oc : Reduces O (Cx z*u₀+Cy z*v₀+CR e z ξ x y T W L J H) (FourthAQ.f n t w l j i a c d)) :
    Reduces O u₀ (alpha n t w r l j i a c d) ∧
    Reduces O v₀ (beta n t w r l j i a c d+4*alpha n t w r l j i a c d) := by
  letI : CharZero (ResidueField O) := co.characteristic
  rw [← modelB n t w r l j i a c d hn nt] at ob
  rw [← modelC n t w r l j i a c d hn nt] at oc
  have hb := ob.sub (BR_read re rz rr rx ry)
  have hc := oc.sub (CR_read re rz rr rx ry rt rw rl rj rh)
  rw [add_sub_cancel_right,add_sub_cancel_right] at hb hc
  have pivot : Reduces O (-12288*z^4) (-12288*n^4) := by
    simpa only [Nat.cast_ofNat] using (num O 12288).neg.mul (rz.pow 4)
  have nd : -12288*n^4≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  have l₁ := ((hb.mul (Cy_read rz)).sub (hc.mul (By_read rz))).div pivot nd
  have l₂ := ((hc.mul (Bx_read rz)).sub (hb.mul (Cx_read rz))).div pivot nd
  have a₁ := cramer z u₀ v₀ (rz.nonzero hn)
  have a₂ := cramer n (alpha n t w r l j i a c d)
    (beta n t w r l j i a c d+4*alpha n t w r l j i a c d) hn
  rw [a₁.1,a₂.1] at l₁
  rw [a₁.2,a₂.2] at l₂
  exact ⟨l₁,l₂⟩

theorem conclude (n t w r l j i a c d : F) (hn : n≠0) (nt : t≠0) (nw : w≠0)
    (hq :
    4*(dotBeta n t w r l j i a c d+4*beta n t w r l j i a c d
      + dGap n t w (4*n^2*r) l (leadX n t w r l j) (corrZ n t w r l)
        (corrW t w l a) (resP n t w r l j i a c d)
      - leadX n t w r l j*(leadY n t w r l j-4*leadX n t w r l j))
      + 16*(beta n t w r l j i a c d+4*alpha n t w r l j i a c d) +
    Qx n * alpha n t w r l j i a c d + Qy n * (beta n t w r l j i a c d+4*alpha n t w r l j i a c d)
      + QR 0 n r (leadX n t w r l j) (leadY n t w r l j) = obsQ n t w r l j i a c d) :
    (41-16*n)*(19*SingleAN.invariant (4*n^2*r) n t w l-16)=9*(n+1) := by
  rw [modelQ n t w r l j i a c d hn nt,sub_eq_self] at hq
  have x := (div_eq_zero_iff.mp hq).resolve_right (by norm_num)
  have y := (mul_eq_zero.mp x).resolve_right (pow_ne_zero _ (inv_ne_zero hn))
  have z := (mul_eq_zero.mp y).resolve_left (mul_ne_zero (by norm_num) nt)
  unfold SingleAN.invariant
  apply mul_right_cancel₀ (mul_ne_zero hn nw)
  rw [mul_assoc (41-16*n) _ (n*w),sub_mul (19*_) _ (n*w),mul_assoc 19 _ (n*w),div_mul_cancel₀ _ (mul_ne_zero hn nw)]
  linear_combination z

end QSR.Integration.Ord.AxisField.Lower.JointAR
