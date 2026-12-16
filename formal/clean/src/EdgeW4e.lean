import BoundW4e
import JetW4e
import ModelW4e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {σ : ℕ → K} {A t X V B r w Ω μ ν s x b lin quad : K}

noncomputable def gapE (σ : ℕ → K) (μ ν L N : K) :=
  corrP.eval σ - σ 9*(rhoW4a σ*σ 11)*(σ 1*(1+pc.eval σ))^2 -
    (μ+ν) - σ 9*(σ 9*L+σ 13*N)

theorem cross (co : ConstantsIn O) (c : Base139 O σ) (h : Bound140 O σ (σ 9))
    (j : SpanW4a O σ s) (lim : Limits140 O σ)
    (j0 : Jets O (σ 9) (σ 13) (coreX140.eval σ) (coreV140.eval σ) (coreB140.eval σ)
      μ ν s x b lin quad) :
    let r := rhoW4a σ
    let w := σ 11
    Tiny134 O (σ 9*s) (gapE σ μ ν
      (omegaE.eval σ-(r*r+3*(r*w))*x+2*(r*w)*b-quad)
      (r*(r+w)-x+b-lin)) := by
  intro r w
  have e := estimate co c h j
  rw [readModel,readDrift] at e
  have mr : r ∈ O := O.mul_mem _ _ (c.mem 2) (c.mem 10)
  have k := subValues (Ω:=omegaE.eval σ) c.ng j.mz j.mt mr (c.mem 11) h.hb
    j0.ax j0.ab lim.2.2.2.2.1
  convert ((e.add k).sub j0.sv).sub j0.mh using 1
  unfold r w gapE faceModel
  ring

noncomputable def coeffL (σ : ℕ → K) (φ : K) :=
  omegaE.eval σ - φ*(7*force140 σ*(rhoW4a σ*σ 11)/2)

noncomputable def coeffN (σ : ℕ → K) (φ : K) :=
  (rhoW4a σ)^2 + 3*(rhoW4a σ*σ 11) - φ*force140 σ

theorem cross₀ (co : ConstantsIn O) (c : Base139 O σ) (h : Bound140 O σ (σ 9))
    (j : SpanW4a O σ s) (lim : Limits140 O σ)
    (j0 : Jets O (σ 9) (σ 13) (coreX140.eval σ) (coreV140.eval σ) (coreB140.eval σ) μ ν s
      (force140 σ) (force140 σ) (-(2*(rhoW4a σ*σ 11))) (-(jetPW4a σ*force140 σ))) :
    Tiny134 O (σ 9*s) (gapE σ μ ν (coeffL σ 0) (coeffN σ 0)) := by
  convert cross co c h j lim j0 using 2
  all_goals simp only [coeffL,coeffN,jetPW4a] <;> ring

theorem cross₁ (co : ConstantsIn O) (c : Base139 O σ) (h : Bound140 O σ (σ 9))
    (j : SpanW4a O σ s) (lim : Limits140 O σ)
    (j1 : Jets O (σ 9) (σ 13) (coreX140.eval σ) (coreV140.eval σ) (coreB140.eval σ) μ ν s
      0 (-(force140 σ/2)) (force140 σ/2-2*(rhoW4a σ*σ 11))
      (5*force140 σ*(rhoW4a σ*σ 11)/2)) :
    Tiny134 O (σ 9*s) (gapE σ μ ν (coeffL σ 1) (coeffN σ 1)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  convert cross co c h j lim j1 using 2
  all_goals simp only [coeffL,coeffN] <;> ring

theorem coeffMem (co : ConstantsIn O) (c : Base139 O σ) {φ : K} (mf : φ ∈ O) :
    coeffL σ φ ∈ O ∧ coeffN σ φ ∈ O := by
  letI : CharZero (ResidueField O) := co.characteristic
  have mr : rhoW4a σ ∈ O := O.mul_mem _ _ (c.mem 2) (c.mem 10)
  have mw := O.mul_mem _ _ mr (c.mem 11)
  have h2 : Reduces O 2 2 := by simpa using coef136 co 2
  have iv := as_member (h2.inv (by norm_num))
  have m7 : (7:K) ∈ O := natCast_mem O.toSubring 7
  have m3 : (3:K) ∈ O := natCast_mem O.toSubring 3
  unfold coeffL coeffN
  rw [div_eq_mul_inv]
  exact ⟨O.sub_mem (member131 c.mem _)
    (O.mul_mem _ _ mf (O.mul_mem _ _
      (O.mul_mem _ _ (O.mul_mem _ _ m7 (force_mem140 c)) mw) iv)),
    O.sub_mem (O.add_mem _ _ (O.pow_mem mr 2) (O.mul_mem _ _ m3 mw))
      (O.mul_mem _ _ mf (force_mem140 c))⟩

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

