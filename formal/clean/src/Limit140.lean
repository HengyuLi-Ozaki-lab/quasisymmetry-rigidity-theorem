import Bound140
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {s t x y : K}

def force140 (σ : ℕ → K) : K :=
  σ 2 * σ 10 * (2*σ 11 + σ 0 * (6*σ 4 - 2*σ 5))

def Limits140 (O : ValuationSubring K) (σ : ℕ → K) : Prop :=
    coreX140.eval σ / σ 9 ∈ O ∧ coreV140.eval σ / σ 9 ∈ O ∧
    coreB140.eval σ / σ 9 ∈ O ∧ coreP140.eval σ / σ 9 ∈ O ∧
    Tiny134 O (σ 9) (coreX140.eval σ+coreV140.eval σ) ∧
    Tiny134 O (σ 9) (3*coreX140.eval σ-2*coreB140.eval σ-σ 9*force140 σ) ∧
    Tiny134 O ((σ 9)^2) (coreP140.eval σ*coreX140.eval σ) ∧
    (Tiny134 O (σ 9) (coreP140.eval σ) ∨ Tiny134 O (σ 9) (coreX140.eval σ))

theorem force_mem140 (c : Base139 O σ) : force140 σ ∈ O := by
  have two : (2:K) ∈ O := natCast_mem O.toSubring 2
  have six : (6:K) ∈ O := natCast_mem O.toSubring 6
  exact O.mul_mem _ _ (O.mul_mem _ _ (c.mem 2) (c.mem 10))
    (O.add_mem _ _ (O.mul_mem _ _ two (c.mem 11)) (O.mul_mem _ _ (c.mem 0)
      (O.sub_mem (O.mul_mem _ _ six (c.mem 4)) (O.mul_mem _ _ two (c.mem 5)))))

theorem force_eq140 (σ : ℕ → K) :
    3*varX139.eval σ-2*varB139.eval σ-2*varR139.eval σ-varJ139.eval σ =
    4*σ 13*(3*coreX140.eval σ-2*coreB140.eval σ-σ 9*force140 σ) := by
  rw [scaleX140,scaleB140]
  simp only [varR139,varJ139,force140,Form65.eval]
  push_cast
  ring

theorem product_eq140 (σ : ℕ → K) :
    lead140.eval σ =
     64*(coreP140.eval σ * coreX140.eval σ) + 48*(coreP140.eval σ * coreV140.eval σ) := by
  change ((16:ℤ):K)*varM139.eval σ+((12:ℤ):K)*varN139.eval σ = _
  rw [scaleM140,scaleN140]
  push_cast
  ring

theorem unit_case140 {F : Type} [Field F] [CharZero F] {x v b p a r : F}
    (hp : p = -1*v-b) (hx : x+v=0) (hl : 3*x-2*b-a*r=0)
    (hq : 64*(p*x)+48*(p*v)=0)
    (live : x≠0 ∨ v≠0 ∨ b≠0 ∨ a≠0) :
    a≠0 ∧ p*x=0 := by
  have e : p*x=0 := by linear_combination 1/16 * hq - 3*p * hx
  refine ⟨?_,e⟩
  intro ha
  have hx0 : x=0 := by
    rcases mul_eq_zero.mp e with hp0|hx0
    · rw [ha] at hl
      linear_combination hl - 2*hx + 2*hp - 2*hp0
    · exact hx0
  have hv0 : v=0 := by linear_combination hx - hx0
  have hb0 : b=0 := by rw [ha,hx0] at hl; linear_combination -1/2*hl
  exact live.elim (· hx0) (fun l => l.elim (· hv0) (fun m => m.elim (· hb0) (· ha)))

end QSR.Integration.Ord.AxisField.Lower
