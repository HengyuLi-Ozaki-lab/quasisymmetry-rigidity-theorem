import TorsionW0e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

theorem indicial0f {μ x a b d e : K} {A B' D E : ResidueField O}
    (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O) (pole : j h ∉ O)
    (c : Clock0b h O μ (-1)) (w : Reduces O (μ*W h) (-1)) (mx : x ∈ intrinsic h)
    (sx : Reduces O (x/W h) 0)
    (ra : Reduces O a A) (rb : Reduces O b B') (rd : Reduces O d D) (re : Reduces O e E)
    (eq : a*x + b*(δ x/W h) + d*(δ (δ x)/W h^2) + e = 0)
    (exclude : ∀ l : ResidueField O, Positive0c l → Positive0c (1-l) →
      A+B'*(-l)+D*(l*(l+1)) ≠ 0) :
    ∃ s, Reduces O x s ∧ A*s+E=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have nw := right_ne_zero_of_mul (w.nonzero (neg_ne_zero.mpr one_ne_zero))
  have reg : x ∈ O := by
    by_contra out
    have nx : x ≠ 0 := fun e => out (e.symm ▸ O.zero_mem)
    obtain ⟨l,rl⟩ := (show ∃ l, Reduces O (μ*δ x/x) l from
      ⟨_,Reduces.self (⟨_,c.log _ mx⟩ : O)⟩)
    have low := positive0c h l2 f rank co pole c mx out rl
    have up : Positive0c (1-l) := by
      have n : W h / x ∉ O := by
        intro mem
        have p := sx.mul (Reduces.self (⟨_,mem⟩ : O))
        change Reduces O (x/W h * (W h/x)) (0*_) at p
        rw [div_mul_div_cancel₀ nw,div_self nx,zero_mul] at p
        exact zero_ne_one (p.unique (Reduces.one O))
      have ml : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun n _ => seeds δ _ _ n)
      have dn : μ*δ (W h)/W h=1 := by
        rw [shear h,Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,
          smul_zero,add_zero,mul_left_comm,mul_div_mul_left _ _ ((map_ne_zero _).mpr
            (Complex.ofReal_ne_zero.mpr m.a_ne)),c.norm]
      apply positive0c h l2 f rank co pole c (div_mem (ml (first_coords h).2.1) mx) n
      convert (Reduces.one O).sub rl using 1
      rw [deriv_div δ _ _ nx,←dn]
      field_simp
      ring
    obtain ⟨v,z⟩ := physical_rate0c h c w mx nx rl
    obtain ⟨u',one,_,tiny⟩ := pole_inverse out
    have su : Reduces O x⁻¹ 0 := ⟨u',eq_inv_of_mul_eq_one_left one,tiny⟩
    have chk := ((ra.add (rb.mul v)).add (rd.mul z)).add (re.mul su)
    rw [mul_zero,add_zero] at chk
    have val := congrArg (fun q : K => q/x) eq
    dsimp only at val
    rw [zero_div,add_div,add_div,add_div,mul_div_cancel_right₀ _ nx,
      mul_div_assoc,← div_mul_eq_div_div,mul_div_assoc,← div_mul_eq_div_div,div_eq_mul_inv e] at val
    rw [val] at chk
    exact exclude l low up (chk.unique (Reduces.zero O))
  have val := Reduces.self (⟨x,reg⟩ : O)
  have y := next0e h c w mx (base0e (W h) val)
  have z := next0e h c w (intrinsic_stable h _ mx) y
  simp only [Level0e,zero_add,pow_one,Nat.cast_zero,neg_zero,zero_mul] at y z
  have r := (((ra.mul val).add (rb.mul y)).add (rd.mul z)).add re
  change Reduces O (a*x + b*(δ x/W h) + d*(δ (δ x)/W h^2) + e) _ at r
  simp only [eq,mul_zero,add_zero] at r
  exact ⟨_,val,r.unique (Reduces.zero O)⟩


theorem expand0f {w u v z s C κ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : K}
    (nw : w ≠ 0)
    (eq : κ*(-(w^2*u^2)+5*w*u*v+2*u*z+2*v^2) +
      (c0*w^2*u + c1*w^2 + c2*w*u + c3*w*v + c4*w + c5*u^3 + c6*u^2 + c7*u + c8*z + c9) = 0) :
    let t := w⁻¹
    let x := u/w
    let y := v/w^2
    let r := z/w^3
    let q := C*t-2*x
    let A := κ*(-x-s+5*y+2*r)
    let B := κ*(5*s+2*(y-s))
    let D := κ*(2*s)
    let e := B*s*q+D*s*(-2*q-2*y)+(c0*x+c1*t+c2*x*t+c3*y+c4*t^2+c5*x^3+c6*x^2*t+c7*x*t^2+c8*r+c9*t^3)
    A*(u-s*w)+B*((v-s*(C-w^2-2*u))/w)+
      D*((z-s*(-2*w*(C-w^2-2*u)-2*v))/w^2)+e=0 := by
  dsimp only
  have p : (κ*(-(w^2*u^2)+5*w*u*v+2*u*z+2*v^2) +
      (c0*w^2*u + c1*w^2 + c2*w*u + c3*w*v + c4*w + c5*u^3 + c6*u^2 + c7*u + c8*z + c9))/w^3 = 0 := by rw [eq,zero_div]
  refine Eq.trans ?_ p
  simp only [div_eq_mul_inv,← inv_pow]
  have rel := mul_inv_cancel₀ nw
  generalize w⁻¹ = t at rel ⊢
  linear_combination (4*C*s^2*t*κ - c0*t^2*u*w - c0*t*u - c1*t^2*w - c1*t - c2*t^2*u - c3*t^2*v - c4*t^2 - 8*s^2*t*u*κ - 4*s^2*t*w^2*κ - s^2*w*κ + 2*s*t^2*v*w*κ - 2*s*t^2*z*κ - 3*s*t*v*κ + s*u*κ + t^2*u^2*w*κ - 5*t^2*u*v*κ + t*u^2*κ)*rel

end QSR.Integration.Ord.AxisField.Lower

