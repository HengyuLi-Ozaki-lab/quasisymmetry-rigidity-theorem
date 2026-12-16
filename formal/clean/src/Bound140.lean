import Forms140
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {s t x y : K}

theorem scaleX140 (σ : ℕ → K) :
    varX139.eval σ = 4*σ 13*coreX140.eval σ := by
  simp only [varX139,coreX140,Form65.eval]
  push_cast
  ring

theorem scaleV140 (σ : ℕ → K) :
    varV139.eval σ = 4*σ 13*coreV140.eval σ := by
  simp only [varV139,coreV140,Form65.eval]
  push_cast
  ring

theorem scaleB140 (σ : ℕ → K) :
    varB139.eval σ = 4*σ 13*coreB140.eval σ := by
  simp only [varB139,coreB140,Form65.eval]
  push_cast
  ring

theorem scaleA140 (σ : ℕ → K) : varA139.eval σ = 4*σ 13*σ 9 := by
  simp only [varA139,Form65.eval]
  push_cast
  ring

theorem scaleP140 (σ : ℕ → K) :
    coreP140.eval σ = σ 1 * coreV140.eval σ - coreB140.eval σ := by
  simp only [coreP140,coreV140,coreB140,Form65.eval]
  push_cast
  ring

theorem scaleM140 (σ : ℕ → K) :
    varM139.eval σ = 4 * (coreP140.eval σ * coreX140.eval σ) := by
  simp only [varM139,coreP140,coreX140,Form65.eval]
  push_cast
  ring

theorem scaleN140 (σ : ℕ → K) :
    varN139.eval σ = 4 * (coreP140.eval σ * coreV140.eval σ) := by
  simp only [varN139,coreP140,coreV140,Form65.eval]
  push_cast
  ring

structure Bound140 (O : ValuationSubring K) (σ : ℕ → K) (s : K)  : Prop extends Bound139 O σ (4*σ 13*s) where
  hx : coreX140.eval σ / s ∈ O
  hv : coreV140.eval σ / s ∈ O
  hb : coreB140.eval σ / s ∈ O
  hp : coreP140.eval σ / s ∈ O
  ha : σ 9 / s ∈ O
  hu : varU139.eval σ / s ∈ O
  hm : varM139.eval σ / s^2 ∈ O
  hn : varN139.eval σ / s^2 ∈ O

theorem bound140 (c : Base139 O σ)
    (b : Bound139 O σ (4*σ 13*s)) : Bound140 O σ s := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have nz : (4:K)*σ 13 ≠ 0 := mul_ne_zero (by norm_num) c.nz
  have hx := b.bX
  rw [scaleX140, mul_div_mul_left _ _ nz] at hx
  have hv := b.bV
  rw [scaleV140, mul_div_mul_left _ _ nz] at hv
  have hb := b.bB
  rw [scaleB140, mul_div_mul_left _ _ nz] at hb
  have ha := b.bA
  rw [scaleA140, mul_div_mul_left _ _ nz] at ha
  have hp : coreP140.eval σ/s ∈ O := by
    rw [scaleP140,sub_div,mul_div_assoc]
    exact O.sub_mem (O.mul_mem _ _ (c.mem 1) hv) hb
  have hz : (4:K)*σ 13 ∈ O := O.mul_mem _ _ (show (4:K) ∈ O from natCast_mem O.toSubring 4) (c.mem 13)
  have hu := O.mul_mem _ _ hz b.bU
  rw [← mul_div_assoc,mul_div_mul_left _ _ nz] at hu
  refine ⟨b,hx,hv,hb,hp,ha,hu,?_,?_⟩
  · rw [scaleM140,pow_two,mul_div_assoc,← div_mul_div_comm]
    exact O.mul_mem _ _ (show (4:K) ∈ O from natCast_mem O.toSubring 4) (O.mul_mem _ _ hp hx)
  · rw [scaleN140,pow_two,mul_div_assoc,← div_mul_div_comm]
    exact O.mul_mem _ _ (show (4:K) ∈ O from natCast_mem O.toSubring 4) (O.mul_mem _ _ hp hv)

end QSR.Integration.Ord.AxisField.Lower
