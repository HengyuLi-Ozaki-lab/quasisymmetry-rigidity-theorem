import BaseGr
noncomputable section
namespace QSR.Integration.LiveSx.StepGp.UpperGr
open QSR.Target QSR.LocalJet QSR.Physical QSR.Projection QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor
open Ord.Lead.Perm.Body (Jets)
open Ord.Lead.Perm.Body.Step (Tape)
open Ord.AxisField.Lower.PackT Rings
set_option maxHeartbeats 20000000
set_option maxRecDepth 25000
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {r : Remaining} {l : Fin 5 → ℝ} {t : Tape (m.params r) l}
  {α : ℝ} {F V Z : m.interval → Jets} {C : ℝ}
namespace Seeds

theorem mass10 (t : Tape (m.params r) l) : t.U 1 0= -1 := by
  simp [t.lowM 1 (by decide),mass,density,form,term]
theorem mass11 (t : Tape (m.params r) l) : t.U 1 1=0 := by
  simp [t.lowM 1 (by decide),mass,density,form,term]
theorem flux10 (t : Tape (m.params r) l) : t.W 1 0=1 := by
  norm_num [t.lowI 1 (by decide),fluxI,current,density,form,term,ψ]
theorem flux11 (t : Tape (m.params r) l) : t.W 1 1=0 := by
  simp [t.lowI 1 (by decide),fluxI,current,density,form,term,ψ]

theorem lon2 (t : Tape (m.params r) l) (j : Fin 3) :
    t.W 2 j=lon t 2 j+r.p₂ j := by
  have u (n : ℕ) (hn : n≤4) := t.lowM n hn
  have e : ∀ j, (m.params r).p₂ j=r.p₂ j := fun _ => rfl
  fin_cases j <;>
    norm_num [t.lowI 2 (by decide),u 2 (by decide),u 1 (by decide),u 0 (by decide),
      fluxI,current,mass,density,form,term,ψ,lon,conv,strengthPair,Finset.sum_range_succ,e] <;>
    ring

theorem rot21 (t : Tape (m.params r) l) (α : ℝ) : target t α 2 1=0 := by
  norm_num [target,curlTarget,current,density,form,term,ψ,conv,Finset.sum_range_succ]

theorem radial2 (rec : Record m r t α F V Z) (j : ℕ) : rad t 2 j=0 := by
  unfold rad conv
  apply Finset.sum_eq_zero
  intro h _
  apply Finset.sum_eq_zero
  intro i _
  rw [rec.lowR (2-h) (by omega),radialTarget,if_neg (by omega),if_neg (by omega)]
  exact mul_zero _

theorem fl20 (t : Tape (m.params r) l) (d : r.p₂ 0 - m.b*r.p₂ 2/m.a=1) :
    t.W 2 0=lon t 2 0+(1+m.b*r.p₂ 2*m.a⁻¹) := by
  rw [show t.W 2 0=lon t 2 0+r.p₂ 0 from lon2 t 0,sub_eq_iff_eq_add.mp d,div_eq_mul_inv]
theorem fl21 (t : Tape (m.params r) l) (q : r.p₂ 1=0) :
    t.W 2 1=lon t 2 1 := by
  rw [show t.W 2 1=lon t 2 1+r.p₂ 1 from lon2 t 1,q,add_zero]
theorem fl22 (t : Tape (m.params r) l) : t.W 2 2=lon t 2 2+r.p₂ 2 :=
  lon2 t 2

end Seeds
end QSR.Integration.LiveSx.StepGp.UpperGr
