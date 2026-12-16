import Read0al
noncomputable section
namespace QSR.Integration.LiveSx.StepGp.Build
open QSR.Target QSR.LocalJet QSR.Physical QSR.Projection QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor
open Ord.Lead.Perm.Body (Jets)
open Ord.Lead.Perm.Body.Step (Tape)
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
variable {Ω : Set V} {B₀ : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable {r : Remaining} {l : Fin 5 → ℝ} {t : Tape (m.params r) l}
  {α : ℝ} {F V Z : m.interval → Jets}
variable (rec : Record m r t α F V Z)


theorem outConv {A B C : Type} [Zero A] [Zero B] [AddCommMonoid C]
    {u : Series A} {v : Series B} (pair : A → B → C)
    (hl : ∀ b, pair 0 b=0) (hr : ∀ a, pair a 0=0)
    {n j : ℕ} (hj : n<j)
    (left : ∀ h i, h≤n → h < i → u h i=0)
    (right : ∀ h i, h≤n → h < i → v h i=0) :
    conv pair u v n j=0 := by
  unfold conv
  apply Finset.sum_eq_zero
  intro h hh
  apply Finset.sum_eq_zero
  intro i hi
  have eh := Finset.mem_range.mp hh
  by_cases l : h < i
  · rw [left _ _ (by omega) l,hl]
  rw [right _ _ (by omega) (by omega),hr]

theorem outM (t : Tape (m.params r) l) {n j : ℕ} (hn : n≤4) (hj : n<j) :
    t.U n j=0 := by
  rw [t.lowM n hn]
  have empty (a : ℕ) (c : Fin (a+1) → ℝ) : form a c n j = 0 := by
    by_cases h : n=a
    · subst a;simp [form,not_le.mpr hj]
    simp [form,h]
  have mono (a b : ℕ) (c : ℝ) (le : b≤a) : term a b c n j=0 := by
    rw [term,if_neg (by omega)]
  simp only [mass,density,Pi.add_apply,Pi.sub_apply,empty,mono 0 0 _ (by decide),
    mono 1 0 _ (by decide),add_zero,sub_zero]
theorem outI (t : Tape (m.params r) l) {n j : ℕ} (hn : n≤4) (hj : n<j) :
    t.W n j=0 := by
  rw [t.lowI n hn]
  have empty (a : ℕ) (c : Fin (a+1) → ℝ) : form a c n j = 0 := by
    by_cases h : n=a
    · subst a;simp [form,not_le.mpr hj]
    simp [form,h]
  have mono (a b : ℕ) (c : ℝ) (le : b≤a) : term a b c n j=0 := by
    rw [term,if_neg (by omega)]
  simp only [fluxI,QSR.Projection.Gauged.current,density,ψ,Pi.add_apply,Pi.sub_apply,
    empty,mono 0 0 _ (by decide),mono 1 0 _ (by decide),mono 2 0 _ (by decide),
    mono 2 2 _ (by decide),add_zero,sub_zero,mul_zero]

include rec

theorem dx_gap (s : m.interval) {n j : ℕ} (hj : n<j) :
    dX (F s) n j=0 := by
  by_cases h : j=n+1
  · subst j;simp [dX,scale]
  simp [dX,rec.outF s (n+1) j (by omega),scale]

theorem dy_gap (s : m.interval) {n j : ℕ} (hj : n<j) :
    dY (F s) n j=0 := by
  simp [dY,rec.outF s (n+1) (j+1) (by omega),scale]

theorem quad_gap (s : m.interval) {n j : ℕ} (hj : n<j) :
    quad F s n j=0 :=
  outConv QSR.Projection.Gauged.cross cross_l cross_r hj
    (fun _ _ _ hj => dx_gap rec s hj) (fun _ _ _ hj => dy_gap rec s hj)

theorem src_gap (s : m.interval) {n j : ℕ} (hn : n≤4) (hj : n<j) :
    StepGp.src t F V s n j=0 := by
  unfold StepGp.src
  rw [← (rec.raw s).field]
  apply outConv scale (fun _ => by simp [scale]) (fun _ => by simp [scale]) hj
  · exact fun _ _ le h => outM t (le.trans hn) h
  exact fun h i _ hi => rec.outZ s h i hi

end QSR.Integration.LiveSx.StepGp.Build
