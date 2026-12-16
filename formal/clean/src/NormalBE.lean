import NormBE
import ProfileBE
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

noncomputable def normal (σ : ℕ → K) (ρ : K) (j : ℕ) :=
  if j=9 then 4*(σ 9*σ 14)/(ρ^2*(σ 10/ρ)) else
  if j=10 then σ 10/ρ else
  if j=11 then σ 11/(ρ^2*(σ 10/ρ)) else
  if j=12 then 4*σ 12/(ρ^2*(σ 10/ρ)) else
  if j=13 then σ 13/2 else
  σ j

theorem replace_right (sq : σ 0^2= -1) (e : ρ=coreBB σ)
    (np : ρ≠0) (nt : σ 14≠0) (nx : σ 10/ρ≠0) :
    σ=place replace (normal σ ρ) := by
  have key := core_square sq e
  let X := σ 10/ρ
  have n := mul_ne_zero (pow_ne_zero 2 np) nx
  let V := 4*(σ 9*σ 14)/(ρ^2*X)
  let Y := σ 11/(ρ^2*X)
  let Z := 4*σ 12/(ρ^2*X)
  funext j
  symm
  change (replace j).eval (normal σ ρ)=_
  by_cases h : j=9
  · subst j
    have t : V*(ρ^2*X)=4*(σ 9*σ 14) := div_mul_cancel₀ _ n
    rw [key] at t
    simp only [replace,if_true,if_pos rfl,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
      Int.cast_neg,Int.cast_one]
    change -1*(σ 2^2*V)*(X*((σ 13/2)^2*σ 14))=σ 9
    apply mul_right_cancel₀ nt
    linear_combination t/4
  by_cases i : j=10
  · subst j
    have t : X*ρ=σ 10 := div_mul_cancel₀ _ np
    rw [e] at t
    change X*(σ 2*σ 0*σ 14*σ 13)=σ 10 at t
    simp only [replace,if_true,if_neg (by decide : ¬(10:ℕ)=9),if_pos rfl,
      mul_evalHW1j,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
    change 2*(σ 0*σ 2)*(X*(σ 13/2*σ 14))=σ 10
    linear_combination t
  by_cases k : j=11
  · subst j
    have t : Y*(ρ^2*X)=σ 11 := div_mul_cancel₀ _ n
    rw [key] at t
    simp only [replace,if_true,if_neg (by decide : ¬(11:ℕ)=9),if_neg (by decide : ¬(11:ℕ)=10),
      if_pos rfl,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_neg,Int.cast_ofNat]
    change -4*(σ 2^2*X)*(Y*((σ 13/2)^2*σ 14^2))=σ 11
    linear_combination t
  by_cases l : j=12
  · subst j
    have t : Z*(ρ^2*X)=4*σ 12 := div_mul_cancel₀ _ n
    rw [key] at t
    simp only [replace,if_true,if_neg (by decide : ¬(12:ℕ)=9),if_neg (by decide : ¬(12:ℕ)=10),
      if_neg (by decide : ¬(12:ℕ)=11),if_pos rfl,mul_evalHW1j,powHW1j_eval,
      lit_evalHW1j,atom_evalHW1j,Int.cast_neg,Int.cast_one]
    change -1*(σ 2^2*X)*(Z*((σ 13/2)^2*σ 14^2))=σ 12
    linear_combination t/4
  by_cases d : j=13
  · subst j
    simp [replace,normal,mul_evalHW1j,atom_evalHW1j,lit_evalHW1j]
    <;> ring
  simp only [replace,normal,if_neg h,if_neg i,if_neg k,if_neg l,if_neg d,atom_evalHW1j]

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
