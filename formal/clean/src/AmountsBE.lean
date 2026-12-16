import EdgeProofBE
import BodyGBE
import BodyBBE
import BodyCBE
import BodyKBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE

open CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R S T : K} {σ : ℕ → K}

variable {r X D : K}

structure Ratios (O : ValuationSubring K) (ρ R S r X : K) : Prop where
  np : ρ≠0
  nr : R≠0
  ns : S≠0
  nt : r≠0
  nx : X≠0
  rm : R∈O
  sm : S∈O
  tm : r∈O
  pr : ρ/r∈O
  rx : R/X∈O
  sx : S/X∈O

theorem shrinkFurther {u z f y : K} (e : Tiny134 O u y) (eq : y=z*f)
    (nu : u≠0) (nz : z≠0) (w : u/(z*D)∈O) : Tiny134 O D f := by
  have h := weaken e nu w
  unfold Tiny134 at h
  rwa [eq,mul_div_mul_left _ _ nz] at h

theorem Ratios.partG (v : Ratios O ρ R S r X) (nD : D≠0) (d : r^2/D∈O) :
    ρ^9*(R^2*S)/(r^2*X^1*D)∈O := by
  have ht := v.nt
  have nx := v.nx
  convert (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.pow_mem v.pr 9) (O.pow_mem v.tm 5)) d) v.rx) v.rm) v.sm) using 1
  simp only [div_pow,div_mul_div_comm,div_mul_eq_mul_div,←mul_div_assoc,div_div]
  apply (div_eq_div_iff (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)
    (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)).mpr
  ring

theorem Ratios.partB (v : Ratios O ρ R S r X) (nD : D≠0) (d : r^2/D∈O) :
    ρ^9*(R^2*S)/(r^4*X^1*D)∈O := by
  have ht := v.nt
  have nx := v.nx
  convert (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.pow_mem v.pr 9) (O.pow_mem v.tm 3)) d) v.rx) v.rm) v.sm) using 1
  simp only [div_pow,div_mul_div_comm,div_mul_eq_mul_div,←mul_div_assoc,div_div]
  apply (div_eq_div_iff (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)
    (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)).mpr
  ring

theorem Ratios.partC (v : Ratios O ρ R S r X) (nD : D≠0) (d : r^2/D∈O) :
    ρ^10*(R^2*S)/(r^8*X^2*D)∈O := by
  have ht := v.nt
  have nx := v.nx
  convert (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.pow_mem v.pr 10) d) (O.pow_mem v.rx 2)) v.sm) using 1
  simp only [div_pow,div_mul_div_comm,div_mul_eq_mul_div,←mul_div_assoc,div_div]
  apply (div_eq_div_iff (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)
    (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)).mpr
  ring

theorem Ratios.partK (v : Ratios O ρ R S r X) (nD : D≠0) (d : r^2/D∈O) :
    ρ^10*(R^2*S)/(r^8*X^3*D)∈O := by
  have ht := v.nt
  have nx := v.nx
  convert (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.pow_mem v.pr 10) d) (O.pow_mem v.rx 2)) v.sx) using 1
  simp only [div_pow,div_mul_div_comm,div_mul_eq_mul_div,←mul_div_assoc,div_div]
  apply (div_eq_div_iff (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)
    (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)).mpr
  ring

theorem Ratios.values {τ : ℕ → K} (v : Ratios O ρ R S (τ 13) (τ 10))
    (e : σ=place replace τ) (q : τ 0^2= -1) (u : Reduced O σ ρ R S)
    (nD : D≠0) (d : τ 13^2/D∈O) :
    Tiny134 O D (bodyG.eval τ) ∧ Tiny134 O D (bodyB.eval τ) ∧
    Tiny134 O D (bodyC.eval τ) ∧ Tiny134 O D (bodyK.eval τ) := by
  subst σ
  have np := v.np
  have nr := v.nr
  have ns := v.ns
  have nt := v.nt
  have nx := v.nx
  refine ⟨shrinkFurther u.rg (normG q) ?_ ?_ (v.partG nD d),
    shrinkFurther u.rb (normB q) ?_ ?_ (v.partB nD d),
    shrinkFurther u.rc (normC q) ?_ ?_ (v.partC nD d),
    shrinkFurther u.rk (normK q) ?_ ?_ (v.partK nD d)⟩
  all_goals repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
