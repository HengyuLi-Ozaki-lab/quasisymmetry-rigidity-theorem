import Lift133
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

private theorem combine133 {ρ a Z J I X Y s t : K} (n : ℕ) (le : n ≤ 3)
    (eq : a*Z=1) (sq : I^2= -1) (hz : ρ^n*(X+I*Y)=s*Z)
    (hj : ρ^n*(X-I*Y)=t*J) :
    ρ^(3-n)*(s+a*J*t)=2*a*ρ^3*X ∧
    -I*(ρ^(3-n)*(s-a*J*t))=2*a*ρ^3*Y := by
  have p : a*ρ^n*(X+I*Y)=s := by rw [mul_assoc,hz,mul_left_comm,eq,mul_one]
  have q : a*ρ^n*(X-I*Y)=a*J*t := by rw [mul_assoc,hj,mul_comm t J,mul_assoc]
  have hp : ρ^3=ρ^(3-n)*ρ^n := by rw [← pow_add,Nat.sub_add_cancel le]
  rw [hp,← p,← q]
  constructor
  · ring
  · linear_combination -2*a*ρ^(3-n)*ρ^n*Y*sq

theorem jets133 {i : ℂ} {σ : ℕ → K} (n : ℕ) (le : n ≤ 3) (s t : Form65)
    (sq : σ 0 ^ 2 = -1) (si : σ 0 = algebraMap ℂ K i)
    (eq : ad133.eval σ * big95 h i = 1) (jj : j133.eval σ = little95 h i)
    (hz : (rho133.eval σ)^n * δ^[n] (big95 h i) = s.eval σ * big95 h i)
    (hj : (rho133.eval σ)^n * δ^[n] (little95 h i) = t.eval σ * little95 h i) :
    (jet133 n false s t).eval σ=t133.eval σ*read55 h r (vec97 n).1 ∧
    (jet133 n true s t).eval σ=t133.eval σ*read55 h r (vec97 n).2 := by
  obtain ⟨a,b⟩ := split_vec97 h r i n
  rw [a,← si] at hz
  rw [b,← si] at hj
  have e := combine133 n le eq sq hz hj
  change (fp133 rho133 (3-n)).eval σ * (s.eval σ + ad133.eval σ*j133.eval σ*t.eval σ) =
    (((2:ℤ):K)*ad133.eval σ*(fp133 rho133 3).eval σ)*_ ∧
    (((-1:ℤ):K)*σ 0)*((fp133 rho133 (3-n)).eval σ *
      (s.eval σ+((-1:ℤ):K)*(ad133.eval σ*j133.eval σ*t.eval σ))) =
    (((2:ℤ):K)*ad133.eval σ*(fp133 rho133 3).eval σ)*_
  rw [jj, valuePow133,valuePow133,Int.cast_ofNat,Int.cast_neg,Int.cast_one,neg_one_mul,
    neg_one_mul,← sub_eq_add_neg]
  exact e

theorem nzMultiplier133 {σ : ℕ → K} (sq : σ 0 ^ 2 = -1)
    (ng : σ 1 ≠ 0) (na : σ 2 ≠ 0) (nA : σ 9 ≠ 0) (nd : σ 10 ≠ 0) (nz : σ 13 ≠ 0)
    (c b am n : ℕ) (imag : Bool) (nc : c ≠ 0) :
    (multiplier133 c b am n imag).eval σ ≠ 0 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ni : σ 0 ≠ 0 := fun e => by rw [e] at sq; norm_num at sq
  have q : ((c:ℤ):K) ≠ 0 := by exact_mod_cast nc
  have ad : ad133.eval σ ≠ 0 := mul_ne_zero nA nd
  have t : ((2:ℤ):K) ≠ 0 := by norm_num
  have nr : rho133.eval σ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero t na) ad) nz) (mul_ne_zero ng ng)
  have pc (f : Form65) (i : ℕ) (ne : f.eval σ ≠ 0) : (fp133 f i).eval σ ≠ 0 := by
    rw [valuePow133]; exact pow_ne_zero _ ne
  let k : Form65 := .mul (.mul (.mul (.lit (c:ℤ)) (fp133 (.atom 2) b)) (fp133 (.atom 9) am))
    (.mul (.mul (.atom 13) (.mul (.atom 1) (.atom 1)))
      (.mul (fp133 (.mul (.lit 2) ad133) n) (fp133 rho133 (if n=6 then 14 else 2*n+1))))
  have nk : k.eval σ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero q (pc (.atom 2) b na)) (pc (.atom 9) am nA))
      (mul_ne_zero (mul_ne_zero nz (mul_ne_zero ng ng))
        (mul_ne_zero (pc (.mul (.lit 2) ad133) n (mul_ne_zero t ad))
          (pc rho133 (if n=6 then 14 else 2*n+1) nr)))
  cases imag
  · exact nk
  · exact mul_ne_zero ni nk

end QSR.Integration.Ord.AxisField.Lower

