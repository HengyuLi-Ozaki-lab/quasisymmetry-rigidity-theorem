import FinalW4d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {σ : ℕ → K} {A t X V B μ ν s x b r w G : K}
variable {γ m n : ResidueField O}

structure Jets (O : ValuationSubring K) (A t X V B μ ν s x b lin quad : K) : Prop where
  ax : Tiny134 O A (X-A*x)
  ab : Tiny134 O A (B-A*b)
  sv : Tiny134 O (A*s) (X+V-A*t*lin)
  mh : Tiny134 O (A*s) (μ+ν-A^2*quad)

theorem subtractLeading (na : A ≠ 0) (rv : Reduces O (X/A) γ) (rx : Reduces O x γ) :
    Tiny134 O A (X-A*x) := by
  unfold Tiny134
  rw [sub_div,mul_div_cancel_left₀ _ na]
  simpa only [sub_self] using rv.sub rx

theorem pairLeading (na : A ≠ 0) (ma : A/s ∈ O)
    (rm : Reduces O (μ/A^2) m) (rn : Reduces O (ν/A^2) n) (rq : Reduces O x (m+n)) :
    Tiny134 O (A*s) (μ+ν-A^2*x) := by
  have d := rm.add rn
  rw [← add_div] at d
  exact shift141 (pow_ne_zero 2 na) (by rw [pow_two,mul_div_mul_left _ _ na]; exact ma)
    (subtractLeading (pow_ne_zero 2 na) d rq)

theorem jets₀ (c : Base139 O σ) (j : SpanW4a O σ s)
    (rg : Reduces O (force140 σ) γ) (f : FirstW4a O σ γ) (gr : GraphZeroW4a O σ)
    (rp : Reduces O (jetPW4a σ) m)
    (rm : Reduces O (μ/(σ 9)^2) 0) (rn : Reduces O (ν/(σ 9)^2) (-(m*γ))) :
    Jets O (σ 9) (σ 13) (coreX140.eval σ) (coreV140.eval σ) (coreB140.eval σ) μ ν s
      (force140 σ) (force140 σ) (-(2*(rhoW4a σ*σ 11))) (-(jetPW4a σ*force140 σ)) := by
  refine ⟨subtractLeading c.ng f.1 rg,subtractLeading c.ng f.2.2.1 rg,?_,
    pairLeading c.ng j.mt rm rn (by simpa only [zero_add] using (rp.mul rg).neg)⟩
  obtain ⟨x,v,_⟩ := gr.2 s j
  convert x.add v using 1
  unfold trialX0W4a trialV0W4a
  ring

theorem jets₁ (co : ConstantsIn O) (c : Base139 O σ) (j : SpanW4a O σ s)
    (rg : Reduces O (force140 σ) γ) (f : SecondW4a O σ γ) (gr : GraphOneW4a O σ)
    (rx : Reduces O (jetXW4a σ) m) (rv : Reduces O (jetVW4a σ) n)
    (rm : Reduces O (μ/(σ 9)^2) (-(γ/2*(m/2+n)))) (rn : Reduces O (ν/(σ 9)^2) (-(γ/2*(m/2)))) :
    Jets O (σ 9) (σ 13) (coreX140.eval σ) (coreV140.eval σ) (coreB140.eval σ) μ ν s
      0 (-(force140 σ/2)) (force140 σ/2-2*(rhoW4a σ*σ 11))
      (5*force140 σ*(rhoW4a σ*σ 11)/2) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa using coef136 co 2
  have half := rg.div two (by norm_num)
  refine ⟨subtractLeading c.ng f.1 (Reduces.zero O),subtractLeading c.ng f.2.2.1 half.neg,?_,?_⟩
  · apply shift141 (mul_ne_zero c.ng c.nz) (by rw [mul_div_mul_left _ _ c.ng];exact j.mz)
    apply Tiny134.unit138 co 2 (by decide)
    convert gr.1.1.add (gr.1.2.num 2) using 1
    push_cast
    unfold jetXW4a jetVW4a
    ring
  · apply pairLeading c.ng j.mt rm rn
    convert (half.mul (rx.add rv)).neg using 1
    · unfold jetXW4a jetVW4a
      ring
    · ring

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

