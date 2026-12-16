import Terms101

/-! Evaluate the vertical jets and twice each dot product in the
H correction on the same two isotropic factors, before taking ratios. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {co : ConstantsIn O}
    {η : K} {i : ℂ} {v b d u₁ z₂ u₂ γ : ResidueField O}

theorem hshift101 (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ) :
    let a := putConstant co (m.a:ℂ)
    Reduces O ((k h)⁻¹^2*η^2*read55 h r diffH101/disc94 h r)
      (-(2*(2*a/b))/(2*putConstant co i*a)*(4*z₂+d^2+5*d*u₁+2*u₂)) := by
  intro a
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨ii,_,_,_,_,_,_,_,_,fac,nZ,nJ,rZ,rJ,_,rate,_⟩ := chart
  obtain ⟨s₁,r₂,s₂,_⟩ := pt
  have ni : i ≠ 0 := by intro e; rw [e] at ii; norm_num at ii
  have na : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ra : Reduces O (realInclusion m.a) a := co.specialize _
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have ri := two.mul (co.specialize i)
  have nr : 2*putConstant co i ≠ 0 := mul_ne_zero two_ne_zero ((map_ne_zero _).mpr ni)
  have y (n : ℕ) {z u : ResidueField O}
      (rz : Reduces O (η^n*δ^[n] (big95 h i)/big95 h i) z)
      (rj : Reduces O (η^n*δ^[n] (little95 h i)/little95 h i) u) :
      Reduces O ((k h)⁻¹^2*η^n*read55 h r (vec97 n).2) (2*(2*a/b)*z/(2*putConstant co i)) := by
    have q := ((rZ.mul rz).sub (rJ.mul rj)).div ri nr
    rw [zero_mul,sub_zero,mul_assoc _ (big95 h i),mul_div_cancel₀ _ nZ,
      mul_assoc _ (little95 h i),mul_div_cancel₀ _ nJ,← mul_sub,← mul_sub,
      (split_vec97 h r i n).1,(split_vec97 h r i n).2] at q
    have rel : read55 h r (vec97 n).1 + algebraMap ℂ K i * read55 h r (vec97 n).2 -
        (read55 h r (vec97 n).1 - algebraMap ℂ K i * read55 h r (vec97 n).2) =
        read55 h r (vec97 n).2 * (2*algebraMap ℂ K i) := by ring
    rw [rel,← mul_assoc,← mul_assoc,mul_div_cancel_right₀ _ (ri.nonzero nr)] at q
    exact q
  have dot (n l : ℕ) {z u p q : ResidueField O}
      (rz : Reduces O (η^n*δ^[n] (big95 h i)/big95 h i) z)
      (rj : Reduces O (η^n*δ^[n] (little95 h i)/little95 h i) u)
      (rp : Reduces O (η^l*δ^[l] (big95 h i)/big95 h i) p)
      (rq : Reduces O (η^l*δ^[l] (little95 h i)/little95 h i) q) :
      Reduces O (2*(η^(n+l)*read55 h r (pair97 false n l)/disc94 h r)) (z*q+p*u) := by
    have w := (rz.mul rq).add (rp.mul rj)
    rw [div_mul_div_comm,div_mul_div_comm,fac] at w
    rw [← mul_div_assoc,mul_left_comm (2:K),(split_pair97 h r ii n l).1,pow_add]
    convert w using 1
    ring
  have z₀ : Reduces O (η^0*δ^[0] (big95 h i)/big95 h i) 1 := by
    rw [pow_zero,Function.iterate_zero_apply,one_mul,div_self nZ]
    exact Reduces.one O
  have j₀ : Reduces O (η^0*δ^[0] (little95 h i)/little95 h i) 1 := by
    rw [pow_zero,Function.iterate_zero_apply,one_mul,div_self nJ]
    exact Reduces.one O
  have rz : Reduces O (η^1*δ^[1] (big95 h i)/big95 h i) d := by rw [pow_one]; exact rate
  have rj : Reduces O (η^1*δ^[1] (little95 h i)/little95 h i) u₁ := by rw [pow_one]; exact s₁
  have first := (y 2 r₂ s₂).mul (dot 0 0 z₀ j₀ z₀ j₀)
  have next := (y 1 rz rj).mul (dot 0 1 z₀ j₀ rz rj)
  have last := (two.mul (y 0 z₀ j₀)).mul ((dot 0 2 z₀ j₀ r₂ s₂).add (dot 1 1 rz rj rz rj))
  have out := ((first.add next).add last).neg.div ra na
  change Reduces O ((k h)⁻¹^2*η^2*(((-(2*read55 h r (vec97 2).2)*read55 h r (pair97 false 0 0) +
    -(2*read55 h r (vec97 1).2)*read55 h r (pair97 false 0 1)) +
    -(4*read55 h r (vec97 0).2)*(read55 h r (pair97 false 0 2)+read55 h r (pair97 false 1 1))) /
    realInclusion m.a)/disc94 h r) _
  convert out using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
