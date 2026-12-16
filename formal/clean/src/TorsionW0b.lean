import ClockW0b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}
variable {μ : K} {k₀ : ResidueField O}

theorem factorial0b (c : Clock0b h O μ (-1)) (n : ℕ) :
    Reduces O (μ^n*δ^[n] (j h)/j h) (n.factorial:ResidueField O) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,Function.iterate_zero_apply,div_self c.nj,Nat.factorial_zero,Nat.cast_one]
    exact Reduces.one O
  | succ n ih =>
    have q := next0b h c n ih
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    rwa [mul_neg_one,sub_neg_eq_add,add_comm (1:ResidueField O)] at q

theorem torsion0b (co : ConstantsIn O)
    (rk : Reduces O (k h) k₀) (nk : k₀ ≠ 0)
    (nj : j h ≠ 0) (sj : Reduces O (j h)⁻¹ 0)
    (rd : Reduces O (δ (j h)/j h^2) (-putConstant co (m.a:ℂ))) :
    Reduces O (U h / j h^2) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let a := algebraMap ℂ K (m.a:ℂ)
  let b := algebraMap ℂ K (m.b:ℂ)
  let lam := algebraMap ℂ K (m.lam:ℂ)
  have ra := co.specialize (m.a:ℂ)
  have rb := co.specialize (m.b:ℂ)
  have rl := co.specialize (m.lam:ℂ)
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize 2
  have z := ((((ra.mul rl).div (rk.pow 2) (pow_ne_zero _ nk)).sub
    ((ra.pow 2).div (rk.pow 4) (pow_ne_zero _ nk))).sub (ra.mul rb)).mul (sj.pow 2)
  have v := ((z.sub (ra.mul rd)).sub (ra.pow 2)).div two two_ne_zero
  rw [zero_pow (by decide : 2≠0),mul_zero,mul_neg,← sq,zero_sub,neg_neg,
    sub_self,zero_div] at v
  have law := shear_law h
  dsimp only at law
  rw [shear,Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_zero,add_zero] at law
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have eq : ((a*lam/k h^2-a^2/k h^4-a*b)*(j h)⁻¹^2-a*(δ (j h)/j h^2)-a^2)/2 =
      U h/j h^2 := by
    change a*δ (j h)+a*b+(a*j h)^2=a*lam/k h^2-a^2/k h^4-2*U h at law
    rw [inv_pow,← div_eq_mul_inv,← mul_div_assoc,← sub_div,div_sub' (pow_ne_zero 2 nj)]
    apply (div_eq_iff two_ne_zero).mpr
    rw [div_mul_eq_mul_div]
    apply congrArg (fun x : K => x / j h^2)
    linear_combination -law
  rw [← eq]
  exact v

end QSR.Integration.Ord.AxisField.Lower
