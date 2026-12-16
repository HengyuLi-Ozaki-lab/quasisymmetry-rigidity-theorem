import LiveSx

noncomputable section
namespace QSR.Integration.LiveSx.StepGp
open QSR.Target QSR.LocalJet QSR.Physical QSR.Projection QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor 
open Ord.Lead.Perm.Body (Jets)
open Ord.Lead.Perm.Body.Step (Tape)
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

variable {A B C : Type*} [Zero A] [Zero B] [AddCommGroup C]
noncomputable def crop (p : Series A) (n h j : ℕ) : A := if h<n then p h j else 0
noncomputable def middle (pair : A → B → C) (p : Series A) (q : Series B) (n j : ℕ) : C :=
  conv pair (crop p n) (crop q n) n j
theorem crossbar (pair : A → B → C) (hl : ∀ b, pair 0 b = 0) (hr : ∀ a, pair a 0 = 0)
    {p : Series A} {q : Series B} {n : ℕ} (hn : 0<n)
    (hp : ∀ j, j≠0 → p 0 j=0) (hq : ∀ j, j≠0 → q 0 j=0) (j : ℕ) :
    conv pair p q n j = middle pair p q n j + pair (p n j) (q 0 0) + pair (p 0 0) (q n j) := by
  have t := conv_split pair hl hr hn
    (u:=crop p n) (v:=crop q n) (p:=p) (q:=q)
    ⟨fun i h j => by rw [crop,if_pos h],hp⟩ ⟨fun i h j => by rw [crop,if_pos h],hq⟩ j
  simp only [show crop p n n j=0 by simp [crop],show crop q n n j=0 by simp [crop],hl,hr,sub_zero] at t
  unfold middle
  exact (sub_eq_iff_eq_add.mp t).trans (by abel)

variable {Ω : Set V} {B₀ : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable {r : Remaining} {l : Fin 5 → ℝ} {t : Tape (m.params r) l}
  {α : ℝ} {F V Z : m.interval → Jets}
variable (rec : Record m r t α F V Z)
noncomputable def src (t : Tape (m.params r) l) (F V : m.interval → Jets) (s : m.interval) : Jets :=
  conv scale t.W (V s) + jterm (m.params r) (F s)
noncomputable def base (t : Tape (m.params r) l) (V : m.interval → Jets) (s : m.interval) (n j : ℕ) : Vec ℝ :=
  middle scale t.W (V s) n j + scale (t.W n j) eT
noncomputable def quad (F : m.interval → Jets) (s : m.interval) : Jets :=
  conv cross (dX (F s)) (dY (F s))
noncomputable def target (t : Tape (m.params r) l) (α : ℝ) (d j : ℕ) : ℝ :=
  if d = 5 then target4 (m.params r) l α j else curlTarget (m.params r) (d-1) j

theorem unitM : t.U 0 0=1 := by simp [t.lowM 0 (by decide),mass,density,form,term]
theorem unitW : t.W 0 0=1 := by simp [t.lowI 0 (by decide),fluxI,current,density,form,term,ψ]
theorem zeroM (j : ℕ) (hj : j≠0) : t.U 0 j=0 := by
  simp [t.lowM 0 (by decide),mass,density,form,term,hj]
theorem zeroW (j : ℕ) (hj : j≠0) : t.W 0 j=0 := by
  simp [t.lowI 0 (by decide),fluxI,current,density,form,term,ψ,hj]

include rec
theorem vel0 (s : m.interval) : V s 0 0=eT := by rw [rec.vel]; rfl

theorem src0 (s : m.interval) : src t F V s 0 0=eT := by
  simp [src,conv,jterm,rec.zero,unitW,scale,vel0 rec,eT]

theorem src_out (s : m.interval) (j : ℕ) (hj : j≠0) : src t F V s 0 j=0 := by
  change (conv scale t.W (V s)+jterm (m.params r) (F s)) 0 j=0
  rw [← (rec.raw s).field]
  simp only [conv,Nat.zero_add,Finset.range_one,Finset.sum_singleton,Nat.sub_zero]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i=0
  · subst i
    simp [rec.outZ s 0 j (Nat.pos_of_ne_zero hj),scale]
  simp [zeroM _ hi,scale]

theorem mag0 (s : m.interval) : Z s 0 0=eT := by
  have f : conv scale t.U (Z s) 0 0=src t F V s 0 0 :=
    congrFun (congrFun (rec.raw s).field 0) 0
  simpa [conv,unitM,scale,src0 rec] using f

theorem num (s : m.interval) (n j : ℕ) (hn : 0<n) :
    src t F V s n j = base t V s n j + V s n j + jterm (m.params r) (F s) n j := by
  change conv scale t.W (V s) n j + jterm (m.params r) (F s) n j = _
  rw [crossbar scale (fun _ => by simp [scale])
    (fun _ => by simp [scale]) hn zeroW (fun d hd => rec.outV s 0 d (Nat.pos_of_ne_zero hd)),
    vel0 rec,unitW]
  simp [base,scale]

theorem mag (s : m.interval) (n j : ℕ) (hn : 0<n) :
    Z s n j = src t F V s n j - (middle scale t.U (Z s) n j + scale (t.U n j) eT) := by
  have f : conv scale t.U (Z s) n j=src t F V s n j :=
    congrFun (congrFun (rec.raw s).field n) j
  rw [crossbar scale (fun _ => by simp [scale]) (fun _ => by simp [scale])
    hn zeroM (fun d hd => rec.outZ s 0 d (Nat.pos_of_ne_zero hd)),mag0 rec,
    unitM, show scale 1 (Z s n j)=Z s n j by simp [scale]] at f
  rw [← f,add_comm,add_sub_cancel_right]

end QSR.Integration.LiveSx.StepGp
