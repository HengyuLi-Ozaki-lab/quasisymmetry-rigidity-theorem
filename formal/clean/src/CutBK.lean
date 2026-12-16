import StartBK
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

namespace ExactBH
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}


variable {h : Ready u m} {O : ValuationSubring K} {η ρ θ : K} {σ : ℕ → K}
variable {s : ℂ} {r : Remaining} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O}

theorem cutBK {ν E : K} (iv : ν/ρ^2∈O) (nv : ν≠0)
    (we : E/ρ∈O) (se : Reduces O ρ 0) (nr : ρ≠0)
    (link : ν*E=η) (small : (E/ρ)/θ∈O) : Tiny134 O (ν*(θ*ρ^9)) (η^4) := by
  have ty := smulW1f se small
  rw [mul_comm ρ,div_mul_eq_mul_div,div_mul_cancel₀ _ nr] at ty
  have t := smulW1f ty (O.toSubring.mul_mem (O.pow_mem iv 3) (O.pow_mem we 3))
  unfold Tiny134
  rw [←link,mul_pow,pow_succ' ν,mul_assoc,mul_div_mul_left _ _ nv]
  rw [div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,←pow_mul,←pow_add] at t
  convert t using 1
  ring

theorem transferBK {E P : K} (a : P∈O)
    (e : E=P*σ 13) (small : (σ 13/ρ)/θ∈O) : (E/ρ)/θ∈O := by
  rw [e,mul_div_assoc,mul_div_assoc]
  exact O.mul_mem _ _ a small

theorem normBK (co : ConstantsIn O) {x : K} (n : ℕ) (nn : n≠0)
    (f : x∈O) : x/(n:K)∈O := by
  letI : CharZero (ResidueField O) := co.characteristic
  rw [div_eq_mul_inv]
  exact O.mul_mem _ _ f (as_member ((CubicI.num O n).inv (Nat.cast_ne_zero.mpr nn)))

theorem epsBK (co : ConstantsIn O) {A E V : K}
    (e : E=8*V) (i : (E/ρ-4+16*A-32*ρ*A)/ρ^2∈O) :
    (V/ρ-(1-4*A)/2-4*ρ*A)/ρ^2∈O := by
  rw [e] at i
  convert normBK co 8 (by decide) i using 1
  ring

theorem etaBK (co : ConstantsIn O) {A H V W T : K}
    (e : V=H/4)
    (i : (H/ρ^2-8*A+ρ*(16*A^2+40*A*(1-4*A)*W/T))/ρ^2∈O) :
    (V/ρ^2-2*A+4*ρ*A^2+10*ρ*A*(1-4*A)*W/T)/ρ^2∈O := by
  rw [e]
  convert normBK co 4 (by decide) i using 1
  ring

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
