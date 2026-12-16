import PlaceAC
import LiftAC
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace SmallAC
open FaceZ




variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F] {V : ValuationSubring F}
    {D : Derivation ℂ F F} {w y q : F} {n j : ℕ} {A C H : ℂ}

theorem riccati (na : A≠0) (eq : A^2= -C) (eh : 3*H-2=0) (r : ℝ) :
    gradY C H A ((r:ℂ)*A)≠0 := by
  have ev : 9*(r:ℂ)^2-3*(r:ℂ)+4≠0 := by
    intro e
    have p : 9*r^2-3*r+4=0 := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_pow,
        Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_zero] using e
    nlinarith [sq_nonneg (6*r-1)]
  have th : H=2/3 := by linear_combination eh/3
  have sc : C= -A^2 := by linear_combination eq
  intro e
  rw [sc,th] at e
  unfold gradY at e
  apply (mul_ne_zero ev (pow_ne_zero 2 na))
  linear_combination -9*e

theorem root (con : ConstantsIn V) (na : A≠0) (eq : A^2= -C) (eh : 3*H-2=0)
    (nq : q≠0) (nn : n≠0) (rw : Reduces V w (putConstant con A))
    (dy : D y=gradY (algebraMap ℂ F C) (algebraMap ℂ F H) w y)
    (dq : D q=q*((n:F)*y-(j:F)*(algebraMap ℂ F H*w)))
    (van : ∀ x : F, x∈V → Reduces V (algebraMap ℂ F ((2*A)⁻¹)*D x) 0)
    (real : ∃ r : ℝ, Reduces V (algebraMap ℂ F ((2*A)⁻¹)*D q/q) (putConstant con (r:ℂ))) :
    False := by
  letI : CharZero (ResidueField V) := con.characteristic
  obtain ⟨r,t⟩ := real
  let v : ℝ := (2*r+(j:ℝ)*(2/3))/n
  let f := algebraMap ℂ F
  have nA : 2*A≠0 := mul_ne_zero (by norm_num) na
  have nf := (map_ne_zero f).mpr nA
  have nv : (n:F)≠0 := Nat.cast_ne_zero.mpr nn
  have v1 : f (2*A)*(f ((2*A)⁻¹)*D q/q)=(n:F)*y-(j:F)*(f H*w) := by
    rw [dq,map_inv₀,←mul_div_assoc,←mul_assoc,mul_inv_cancel₀ nf,one_mul,mul_div_cancel_left₀ _ nq]
  have v2 : (2*A*(r:ℂ)+(j:ℂ)*(H*A))/(n:ℂ)=(v:ℂ)*A := by
    have th : H=2/3 := by linear_combination eh/3
    rw [th]
    simp only [v,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast,
      Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  have rn (i : ℕ) : Reduces V (i:F) i := ⟨(i:V),map_natCast V.subtype _,map_natCast _ _⟩
  have ry : Reduces V y (putConstant con ((v:ℂ)*A)) := by
    rw [←v2,map_div₀,map_add,map_mul,map_mul,map_mul,map_natCast,map_natCast]
    have u := (((con.specialize (2*A)).mul t).add
      ((rn j).mul ((con.specialize H).mul rw))).div (rn n) (Nat.cast_ne_zero.mpr nn)
    rw [v1,sub_add_cancel,mul_div_cancel_left₀ _ nv] at u
    simpa only [map_mul] using u
  have z := (con.specialize (2*A)).mul (van y (Fast.as_member ry))
  rw [map_inv₀,←mul_assoc,mul_inv_cancel₀ nf,one_mul,mul_zero,dy] at z
  have rc := con.specialize C
  have rh := con.specialize H
  have u := (((((rn 2).mul rh).sub (rn 1)).mul rw).mul ry).add
    (((rn 2).mul (rh.sub (rn 1))).mul (((((rn 4).mul rh).sub (rn 3)).mul (rw.pow 2)).sub rc))
  have p := u.sub (ry.pow 2)
  simp only [Nat.cast_ofNat,Nat.cast_one] at p
  apply riccati na eq eh v
  apply (putConstant con).injective
  simp only [gradY,map_sub,map_mul,map_add,map_pow,map_ofNat,map_one,map_zero]
  simpa only [map_mul] using p.unique z

end SmallAC
end QSR.Integration.Ord.AxisField.Lower
