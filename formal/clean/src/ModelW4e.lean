import SecondW4e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {σ : ℕ → K} {A t X V B r w Ω s x b : K}

noncomputable def model (A t X V B r w Ω : K) :=
  A*(A*Ω + X*(-(r*r+6*(r*w))) + V*(-(3*(r*w))) + t*(r*(r+w)) + B*(2*(r*w))) +
  X*(3*B-4*t) + V*(3*B-3*t) + B*t

theorem readModel (σ : ℕ → K) :
    valueE.eval σ = model (σ 9) (σ 13) (coreX140.eval σ) (coreV140.eval σ)
      (coreB140.eval σ) (rhoW4a σ) (σ 11) (omegaE.eval σ) := by
  let r := rhoW4a σ
  let w := σ 11
  let X := coreX140.eval σ
  let V := coreV140.eval σ
  let B := coreB140.eval σ
  let A := σ 9
  let t := σ 13
  let Ω := omegaE.eval σ
  change A*((A*Ω+(X*(((-1:ℤ):K)*(r*r+((6:ℤ):K)*(r*w)))+
      (V*(((-1:ℤ):K)*(((3:ℤ):K)*(r*w)))+B*(((2:ℤ):K)*(r*w)))))+t*(r*(r+w)))+
    (X*(((3:ℤ):K)*B+((-1:ℤ):K)*(((4:ℤ):K)*t))+
      (V*(((3:ℤ):K)*B+((-1:ℤ):K)*(((3:ℤ):K)*t))+B*t)) =
      model A t X V B r w Ω
  unfold model
  push_cast
  ring

theorem readDrift (σ : ℕ → K) :
    driftE.eval σ = corrP.eval σ - σ 9*(rhoW4a σ*σ 11)*(σ 1*(1+pc.eval σ))^2 +
      (coreX140.eval σ+coreV140.eval σ) := by
  change corrP.eval σ+((-1:ℤ):K)*(σ 9*(rhoW4a σ*σ 11)*
    ((σ 1*(((1:ℤ):K)+pc.eval σ))*(σ 1*(((1:ℤ):K)+pc.eval σ))))+
    (coreX140.eval σ+coreV140.eval σ)=_
  rw [Int.cast_neg,Int.cast_one,neg_one_mul,←sub_eq_add_neg,pow_two]

noncomputable def faceModel (A t x b r w Ω : K) :=
  A^2*(Ω-(r*r+3*(r*w))*x+2*(r*w)*b)+A*t*(r*(r+w)-x+b)

theorem subValues (na : A ≠ 0) (mt : t/s ∈ O) (ma : A/s ∈ O)
    (mr : r ∈ O) (mw : w ∈ O) (mb : B/A ∈ O)
    (ax : Tiny134 O A (X-A*x)) (ab : Tiny134 O A (B-A*b)) (sv : Tiny134 O A (X+V)) :
    Tiny134 O (A*s) (model A t X V B r w Ω - faceModel A t x b r w Ω) := by
  have t3 : (3:K) ∈ O := natCast_mem O.toSubring 3
  have t2 : (2:K) ∈ O := natCast_mem O.toSubring 2
  have rw₀ := O.mul_mem _ _ mr mw
  have mt₁ := O.mul_mem _ _ t3 rw₀
  have u : (-(A*(r*r+3*(r*w)))-t)/s ∈ O := by
    rw [sub_div,neg_div,mul_div_right_comm]
    exact O.sub_mem (O.neg_mem _ (O.mul_mem _ _ ma (O.add_mem _ _ (O.mul_mem _ _ mr mr) mt₁))) mt
  have v : (A*(2*(r*w))+t)/s ∈ O := by
    rw [add_div,mul_div_right_comm]
    exact O.add_mem _ _ (O.mul_mem _ _ ma (O.mul_mem _ _ t2 rw₀)) mt
  have z : (-(A*(3*(r*w)))+3*B-3*t)/s ∈ O := by
    rw [sub_div,add_div,neg_div,mul_div_right_comm,mul_div_assoc,mul_div_assoc 3 t]
    exact O.sub_mem (O.add_mem _ _ (O.neg_mem _ (O.mul_mem _ _ ma mt₁))
      (O.mul_mem _ _ t3 (moveRatioW4a na mb ma))) (O.mul_mem _ _ t3 mt)
  convert ((tinyProductW4a ax u).add (tinyProductW4a ab v)).add (tinyProductW4a sv z) using 1
  unfold model faceModel
  ring

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

