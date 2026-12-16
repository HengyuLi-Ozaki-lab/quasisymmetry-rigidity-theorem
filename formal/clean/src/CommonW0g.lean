import JetW0g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} {t d : K} (g : Gauge0g O t d)

theorem jetClean0g {b : ℂ} (hb : algebraMap ℂ K b = k h)
    (z : Term55) (c : clean0e z = true) :
    ∃ a : ℂ, Jet0g g 0 (read55 h r z) a 0 0 0 := by
  suffices ∃ a : ℂ, algebraMap ℂ K a = read55 h r z by
    obtain ⟨a,v⟩ := this
    exact ⟨a,v ▸ Jet0g.cst g a⟩
  induction z with
  | atom n =>
    change decide (n=0 ∨ (2 ≤ n ∧ n ≤ 16)) = true at c
    rcases of_decide_eq_true c with rfl|⟨lo,hi⟩
    · exact ⟨b,hb⟩
    interval_cases n <;> exact ⟨_,rfl⟩
  | lit n => exact ⟨n,map_natCast _ _⟩
  | add _ _ a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp c
    obtain ⟨x,e⟩ := a u
    obtain ⟨y,f⟩ := b v
    exact ⟨x+y,by rw [map_add,e,f];rfl⟩
  | mul _ _ a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp c
    obtain ⟨x,e⟩ := a u
    obtain ⟨y,f⟩ := b v
    exact ⟨x*y,by rw [map_mul,e,f];rfl⟩
  | neg _ a =>
    obtain ⟨x,e⟩ := a c
    exact ⟨-x,by rw [map_neg,e];rfl⟩
  | pow _ n a =>
    obtain ⟨x,e⟩ := a c
    exact ⟨x^n,by rw [map_pow,e];rfl⟩
  | _ => exact False.elim (Bool.false_ne_true c)

theorem jetW0g (wt : W h*t=1) : Jet0g g 1 (W h) 1 0 0 0 := by
  unfold Jet0g
  rw [pow_one,wt,map_one,map_zero,zero_mul,zero_mul,add_zero,add_zero,sub_self,zero_div]
  exact Reduces.zero O

end QSR.Integration.Ord.AxisField.Lower
