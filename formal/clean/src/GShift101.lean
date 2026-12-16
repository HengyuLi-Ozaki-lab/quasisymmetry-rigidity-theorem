import Terms101
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000

/-- Keep both isotropic products in the exact correction. Only the
second vanishes on reduction, by the smallness of A J. -/
private theorem gform101 {F : Type} [Field F] [CharZero F]
    (A η : F) {a I Z J Z₁ J₁ Z₂ J₂ X Y₁ Y₂ P Q R : F}
    (na : a ≠ 0) (nz : Z ≠ 0) (nj : J ≠ 0) (ii : I^2 = -1)
    (x : 2*X = Z+J) (y₁ : 2*I*Y₁ = Z₁-J₁) (y₂ : 2*I*Y₂ = Z₂-J₂)
    (p : 2*P = Z₁*J₂+Z₂*J₁) (q : 2*I*Q = Z₁*J-Z*J₁) (r : 2*I*R = Z₂*J-Z*J₂) :
    A*η^3*((-(7*X)*P+Y₂*Q+7*Y₁*R)/a)/(Z*J) =
      -(A*Z)/(2*a)*((4*(η*Z₁/Z)+3*(η*J₁/J))*(η^2*Z₂/Z)) +
      -(A*J)/(2*a)*((4*(η*J₁/J)+3*(η*Z₁/Z))*(η^2*J₂/J)) := by
  have reduce : -(7*X)*P+Y₂*Q+7*Y₁*R =
      -((4*Z₁*J+3*Z*J₁)*Z₂+(4*J₁*Z+3*J*Z₁)*J₂)/2 := by
    apply mul_left_injective₀ (show (4:F) ≠ 0 by norm_num)
    calc
      _ = -(7*(2*X)*(2*P)+(2*I*Y₂)*(2*I*Q)+7*(2*I*Y₁)*(2*I*R)) := by
        linear_combination (4*Y₂*Q+28*Y₁*R)*ii
      _ = _ := by
        rw [x,y₁,y₂,p,q,r]
        ring
  rw [reduce]
  field_simp
  ring_nf
  field_simp [na,nz,nj]
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem gshift101 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {η : K} {i : ℂ} {v b d u₁ z₂ u₂ γ : ResidueField O}
    (chart : Chart95 h r O co v η i b d) (pt : Points96 h O η i u₁ z₂ u₂ γ) :
    let a := putConstant co (m.a:ℂ)
    Reduces O ((k h)⁻¹^2*η^3*read55 h r diffG101/disc94 h r)
      (-(2*(2*a/b))/(2*a)*((4*d+3*u₁)*z₂)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro a
  obtain ⟨ii,_,_,_,_,_,_,_,_,fac,nZ,nJ,rZ,rJ,_,rate,_⟩ := chart
  obtain ⟨s₁,r₂,s₂,_⟩ := pt
  have na : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ra : Reduces O (realInclusion m.a) a := co.specialize _
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have vx : 2*read55 h r (vec97 0).1 = big95 h i + little95 h i := by
    have t := split_vec97 h r i 0
    rw [Function.iterate_zero_apply,Function.iterate_zero_apply] at t
    rw [t.1,t.2]
    ring
  have vy (n : ℕ) : 2*algebraMap ℂ K i*read55 h r (vec97 n).2 =
      δ^[n] (big95 h i)-δ^[n] (little95 h i) := by
    rw [(split_vec97 h r i n).1,(split_vec97 h r i n).2]
    ring
  have hp := (split_pair97 h r ii 1 2).1
  have hq := (split_pair97 h r ii 0 1).2
  have hr := (split_pair97 h r ii 0 2).2
  rw [Function.iterate_zero_apply,Function.iterate_zero_apply] at hq hr
  have sq : (algebraMap ℂ K i)^2 = -1 := by rw [← map_pow,ii,map_neg,map_one]
  change Reduces O ((k h)⁻¹^2*η^3*((-(7*read55 h r (vec97 0).1)*read55 h r (pair97 false 1 2)
    +read55 h r (vec97 2).2*read55 h r (pair97 true 0 1)
    +7*read55 h r (vec97 1).2*read55 h r (pair97 true 0 2))/realInclusion m.a)/disc94 h r) _
  rw [← fac,gform101 _ _ (ra.nonzero na) nZ nJ sq vx (vy 1) (vy 2) hp hq hr]
  have nz := mul_ne_zero (two_ne_zero : (2:ResidueField O) ≠ 0) na
  have large := (rZ.neg.div (two.mul ra) nz).mul (((four.mul rate).add (three.mul s₁)).mul r₂)
  have small := (rJ.neg.div (two.mul ra) nz).mul (((four.mul s₁).add (three.mul rate)).mul s₂)
  rw [neg_zero,zero_div,zero_mul] at small
  have out := large.add small
  rw [add_zero] at out
  exact out

end QSR.Integration.Ord.AxisField.Lower

